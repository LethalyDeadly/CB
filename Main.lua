local Players = game:GetService("Players")
local HttpService = game:GetService("HttpService")
local RunService = game:GetService("RunService")
local UserInputService = game:GetService("UserInputService")

local player = Players.LocalPlayer

-- ==========================================
-- SETTINGS
-- ==========================================
local API_URL = "https://rochess-gateway.vercel.app/api/analyze"
local API_KEY = "97ec8bdc25860afd5cde33a55b20cbf3" -- from RoChessM for 2nd move support
local MY_COLOR = "auto" -- "auto", "w", or "b"
local ENABLE_RECAPTURE_PREMOVE = true
local ENABLE_EVAL_BAR = true
local BLUNDER_THRESHOLD_CP = 150 -- hide Alt moves worse than best move by > 1.50 pawns
local EVAL_IS_WHITE_PERSPECTIVE = false -- set true if your API returns eval from White's POV instead of side-to-move POV
local ANALYSIS_TIME = 0.15
local POLL_INTERVAL = 0.15
local MAX_ALT_ARROWS = 3

local DEBUG = true
local DEBUG_RAW_ONCE = true
-- ==========================================

local ROCHESS_SESSION = tostring(tick()) .. ":" .. tostring(math.random(1, 1000000000))
local DEVICE_ID = "anonymous"
pcall(function() DEVICE_ID = tostring(gethwid()) end)
if DEVICE_ID == "" or DEVICE_ID == "nil" then DEVICE_ID = "anonymous" end

local running = true
local rawPrinted = false
local lastMoveText = nil
local lastPositionKey = nil
local pendingMoveText = nil
local pendingMoveReads = 0
local parseFailKey = nil
local parseFailReads = 0

local worldArrow, worldHead = nil, nil
local altDrawings = {}
local evalBg, evalWhiteFill, evalText = nil, nil, nil

local bestUci = nil
local isPremoveArrow = false
local altMoves = {} -- { {uci=..., cp=..., mate=...}, ... }
local evalCp, evalMate = nil, nil

local files = "abcdefgh"
local cachedBoardPart = nil
local cachedBoardAt = 0
local cachedTableFolder = nil
local fileAxisSign, rankAxisSign = 1, 1

local BOARD_ARROW_HEIGHT = 0.02
local BOARD_SQUARE_STEP = 0.375

local function debug(message)
    if DEBUG then print("[New Chess] " .. tostring(message)) end
end

local function activeTable()
    if cachedTableFolder then return cachedTableFolder end
    return nil
end

local function activeBoard(tableFolder)
    local tables = workspace:FindFirstChild("ChessTables")
    local reference
    if tableFolder then
        for _, x in ipairs(tableFolder:GetDescendants()) do
            if x.ClassName == "MeshPart" and x.Name == "Body" then
                reference = x.Position
                break
            end
        end
    end
    if not tables or not reference then return nil end
    local best, distance = nil, math.huge
    for _, entry in ipairs(tables:GetChildren()) do
        local boardPart = entry:FindFirstChild("Board")
        if boardPart then
            local d = (boardPart.Position - reference).Magnitude
            if d < distance then best, distance = boardPart, d end
        end
    end
    return best
end

local function isWhiteColor(color)
    if not color then return false end
    local r = color.R > 1 and (color.R / 255) or color.R
    return r > 0.5
end

local function detectMyColor(tableFolder)
    if MY_COLOR == "w" or MY_COLOR == "b" then return MY_COLOR end
    if not tableFolder then return nil end
    local opponent = tableFolder:FindFirstChild("OpponentPieces")
    if not opponent then return nil end

    local function avgLuminance(models)
        local sum, count = 0, 0
        for _, m in ipairs(models) do
            if m.ClassName == "Model" and m.Name ~= "ChessClock" and m.Name ~= "OpponentPieces" then
                local body = m:FindFirstChild("Body")
                if body and body.Color then
                    local c = body.Color
                    local r = c.R > 1 and (c.R / 255) or c.R
                    local g = c.G > 1 and (c.G / 255) or c.G
                    local b = c.B > 1 and (c.B / 255) or c.B
                    sum = sum + (r + g + b)
                    count = count + 1
                end
            end
        end
        return count > 0 and (sum / count) or nil
    end

    local myLum = avgLuminance(tableFolder:GetChildren())
    local oppLum = avgLuminance(opponent:GetChildren())
    if myLum and oppLum and math.abs(myLum - oppLum) > 0.05 then
        return myLum > oppLum and "w" or "b"
    end
    return nil
end

local back = {R="Rook", N="Knight", B="Bishop", Q="Queen", K="King"}

local function sq(file, rank)
    return string.sub(files, file, file) .. tostring(rank)
end

local function fileOf(s) return string.find(files, s:sub(1, 1), 1, true) end
local function rankOf(s) return tonumber(s:sub(2, 2)) end

local function copyBoard(board)
    local copy = {}
    for k, v in pairs(board) do copy[k] = v end
    return copy
end

local function boardToFen(board, white, rights, ep, fullmove)
    local rows = {}
    for rank = 8, 1, -1 do
        local row, empty = "", 0
        for file = 1, 8 do
            local p = board[sq(file, rank)]
            if p then
                if empty > 0 then row, empty = row .. tostring(empty), 0 end
                row = row .. p
            else
                empty = empty + 1
            end
        end
        if empty > 0 then row = row .. tostring(empty) end
        rows[#rows + 1] = row
    end
    if not rights or rights == "" then rights = "-" end
    if not ep or ep == "" then ep = "-" end
    return table.concat(rows, "/") .. " " .. (white and "w" or "b") .. " " .. rights .. " " .. ep .. " 0 " .. tostring(fullmove or 1)
end

local function livePieceFen(moves)
    local tableFolder = activeTable()
    local boardPart = activeBoard(tableFolder)
    if not tableFolder or not boardPart then return nil end

    local board = {}
    local right, look = boardPart.CFrame.RightVector, boardPart.CFrame.LookVector
    local center = boardPart.Position

    local function put(model)
        local body = model:FindFirstChild("Body")
        if not body then return end
        local localPos = body.Position - center
        local fileCoord = localPos:Dot(right)
        local file = math.floor((fileAxisSign * fileCoord / BOARD_SQUARE_STEP) + 4.5 + 0.5)
        local rank = math.floor((rankAxisSign * localPos:Dot(look) / BOARD_SQUARE_STEP) + 4.5 + 0.5)
        if file < 1 or file > 8 or rank < 1 or rank > 8 then return end
        local code = ({Pawn="p", Knight="n", Bishop="b", Rook="r", Queen="q", King="k"})[model.Name]
        if not code then return end
        local white = isWhiteColor(body.Color)
        local whiteCode = ({p="P", n="N", b="B", r="R", q="Q", k="K"})[code]
        local squareName = string.sub(files, file, file) .. tostring(rank)
        board[squareName] = white and whiteCode or code
    end

    local opponent = tableFolder:FindFirstChild("OpponentPieces")
    for _, model in ipairs(tableFolder:GetChildren()) do
        if model.ClassName == "Model" and model.Name ~= "ChessClock" and model.Name ~= "OpponentPieces" then
            put(model)
        end
    end
    if opponent then
        for _, model in ipairs(opponent:GetChildren()) do
            if model.ClassName == "Model" then put(model) end
        end
    end

    local count = 0
    for _ in pairs(board) do count = count + 1 end
    if count < 4 then return nil end

    local whiteToMove = (#moves % 2) == 0
    local fullmove = math.floor(#moves / 2) + 1
    return boardToFen(board, whiteToMove, "-", "-", fullmove), nil, board, whiteToMove, "-", "-", fullmove
end

local function initialBoard()
    local b = {}
    for f = 1, 8 do
        b[sq(f, 2)] = "P"
        b[sq(f, 7)] = "p"
    end
    local order = {"R","N","B","Q","K","B","N","R"}
    for f = 1, 8 do
        b[sq(f, 1)] = order[f]
        b[sq(f, 8)] = order[f]:lower()
    end
    return b
end

local function clearPath(board, from, to)
    local f1, r1 = fileOf(from), rankOf(from)
    local f2, r2 = fileOf(to), rankOf(to)
    local df, dr = (f2 > f1 and 1 or f2 < f1 and -1 or 0), (r2 > r1 and 1 or r2 < r1 and -1 or 0)
    local f, r = f1 + df, r1 + dr
    while f ~= f2 or r ~= r2 do
        if board[sq(f, r)] then return false end
        f, r = f + df, r + dr
    end
    return true
end

local function canMove(board, piece, from, to, capture)
    local f1, r1, f2, r2 = fileOf(from), rankOf(from), fileOf(to), rankOf(to)
    local df, dr = f2 - f1, r2 - r1
    local p = piece:upper()
    if p == "P" then
        local step = piece == "P" and 1 or -1
        if capture then return math.abs(df) == 1 and dr == step end
        return df == 0 and dr == step and not board[to]
            or df == 0 and dr == step * 2 and not board[to]
                and not board[sq(f1, r1 + step)] and not board[sq(f1, r1 + step * 2)]
    elseif p == "N" then return (math.abs(df) == 1 and math.abs(dr) == 2) or (math.abs(df) == 2 and math.abs(dr) == 1)
    elseif p == "B" then return math.abs(df) == math.abs(dr) and clearPath(board, from, to)
    elseif p == "R" then return (df == 0 or dr == 0) and clearPath(board, from, to)
    elseif p == "Q" then return (df == 0 or dr == 0 or math.abs(df) == math.abs(dr)) and clearPath(board, from, to)
    elseif p == "K" then return math.max(math.abs(df), math.abs(dr)) == 1 end
    return false
end

local function parseMove(board, san, white)
    san = san:gsub("[+#?!]+$", "")
    if san == "O-O" or san == "0-0" then return white and "e1g1" or "e8g8" end
    if san == "O-O-O" or san == "0-0-0" then return white and "e1c1" or "e8c8" end
    local promotion = san:match("=([QRBNqrbn])")
    if promotion then promotion = promotion:upper() end
    san = san:gsub("=([QRBNqrbn])", "")
    local target = san:match("([a-h][1-8])$")
    if not target then return nil end
    local capture = san:find("x", 1, true) ~= nil
    local piece = san:sub(1, 1)
    if not back[piece] then piece = "P" else san = san:sub(2) end
    san = san:gsub("x", "")
    local hint = san:gsub(target .. "$", "")
    local candidates = {}
    for from, value in pairs(board) do
        if value and value:upper() == piece and ((value == value:upper()) == white)
            and (hint == "" or from:find(hint, 1, true))
            and canMove(board, value, from, target, capture) then
            candidates[#candidates + 1] = from
        end
    end
    if #candidates ~= 1 then return nil end
    return candidates[1] .. target .. (promotion and promotion:lower() or "")
end

local function applyUci(board, uci)
    local from, to = uci:sub(1, 2), uci:sub(3, 4)
    local piece = board[from]
    if not piece then return false end

    local destEmpty = (board[to] == nil)
    board[from], board[to] = nil, piece

    -- Fix: preserve piece color on promotion
    local promo = uci:sub(5, 5)
    if promo ~= "" then
        local isWhite = (piece == piece:upper())
        board[to] = isWhite and promo:upper() or promo:lower()
    end

    -- Fix: remove captured pawn on en passant
    if piece:upper() == "P" and fileOf(from) ~= fileOf(to) and destEmpty then
        board[to:sub(1, 1) .. from:sub(2, 2)] = nil
    end

    -- Castling rook move
    if piece:upper() == "K" and math.abs(fileOf(to) - fileOf(from)) == 2 then
        local home = piece == "K" and "1" or "8"
        local rookFrom, rookTo
        if to:sub(1, 1) == "g" then rookFrom, rookTo = "h" .. home, "f" .. home
        else rookFrom, rookTo = "a" .. home, "d" .. home end
        board[rookTo], board[rookFrom] = board[rookFrom], nil
    end
    return true
end

local function updateRights(rights, uci, captured)
    if not rights or rights == "-" then return "-" end
    local from, to = uci:sub(1, 2), uci:sub(3, 4)
    local function remove(ch)
        rights = rights:gsub(ch, "")
    end
    if from == "e1" then remove("K"); remove("Q") end
    if from == "e8" then remove("k"); remove("q") end
    if from == "h1" then remove("K") end
    if from == "a1" then remove("Q") end
    if from == "h8" then remove("k") end
    if from == "a8" then remove("q") end
    if captured == "R" and to == "h1" then remove("K") end
    if captured == "R" and to == "a1" then remove("Q") end
    if captured == "r" and to == "h8" then remove("k") end
    if captured == "r" and to == "a8" then remove("q") end
    return rights == "" and "-" or rights
end

local function nextEnPassant(piece, uci)
    if not piece or piece:upper() ~= "P" then return "-" end
    local from, to = uci:sub(1, 2), uci:sub(3, 4)
    local r1, r2 = rankOf(from), rankOf(to)
    if r1 and r2 and math.abs(r2 - r1) == 2 then
        return to:sub(1, 1) .. tostring((r1 + r2) / 2)
    end
    return "-"
end

local function readMoves()
    local labels = {}
    local moves = {}
    local ui = player and player:FindFirstChildOfClass("PlayerGui")
    local list = ui and ui:FindFirstChild("ChessUI") and ui.ChessUI:FindFirstChild("Moves")
    if not list then return moves end
    for _, item in ipairs(list:GetDescendants()) do
        if item.ClassName == "TextLabel" then
            local text = tostring(item.Text or ""):gsub("^%s+", ""):gsub("%s+$", "")
            if text ~= "" and text ~= "Moves" and text ~= "failed to fetch text" and not text:match("^%d+%.$") then
                local p = item.AbsolutePosition
                labels[#labels + 1] = {text = text, x = p and p.X or 0, y = p and p.Y or 0}
            end
        end
    end
    table.sort(labels, function(a, b)
        if math.abs(a.y - b.y) > 2 then return a.y < b.y end
        return a.x < b.x
    end)
    for _, entry in ipairs(labels) do moves[#moves + 1] = entry.text end
    return moves
end

local function buildFen(moves)
    local board, white, rights, ep = initialBoard(), true, "KQkq", "-"
    local i = 1
    while i <= #moves do
        local san = moves[i]
        local uci = parseMove(board, san, white)
        if not uci then return nil, "could not parse " .. san end
        local movedPiece = board[uci:sub(1, 2)]
        local captured = board[uci:sub(3, 4)]
        if not applyUci(board, uci) then return nil, "could not parse " .. san end
        rights = updateRights(rights, uci, captured)
        ep = nextEnPassant(movedPiece, uci)
        white = not white
        i = i + 1
    end
    local fullmove = math.floor(#moves / 2) + 1
    return boardToFen(board, white, rights, ep, fullmove), nil, board, white, rights, ep, fullmove
end

local function extractScore(tbl, sideIsWhite)
    if type(tbl) ~= "table" then return nil, nil end
    local cp, mate = nil, nil

    if type(tbl.score) == "table" then
        cp = tonumber(tbl.score.cp)
        mate = tonumber(tbl.score.mate)
    elseif type(tbl.eval) == "table" then
        cp = tonumber(tbl.eval.cp)
        mate = tonumber(tbl.eval.mate)
    end

    if mate == nil then
        mate = tonumber(tbl.mate or tbl.eval_mate or tbl.score_mate)
    end
    if cp == nil then
        cp = tonumber(tbl.cp or tbl.centipawns)
        if cp == nil then
            local ev = tonumber(tbl.eval or tbl.score)
            if ev ~= nil then
                -- If API gives eval in pawns (e.g. 1.6), convert to centipawns
                cp = (math.abs(ev) <= 30 and ev % 1 ~= 0) and math.floor(ev * 100 + 0.5) or ev
            end
        end
    end

    if not EVAL_IS_WHITE_PERSPECTIVE and not sideIsWhite then
        if cp ~= nil then cp = -cp end
        if mate ~= nil then mate = -mate end
    end
    return cp, mate
end

local function scoreToValue(cp, mate, forWhite)
    local sign = forWhite and 1 or -1
    if mate then
        return (mate * sign > 0) and (100000 - math.abs(mate)) or (-100000 + math.abs(mate))
    end
    return (cp or 0) * sign
end

local function formatEval(cp, mate)
    if mate then
        return (mate > 0 and "+M" or "-M") .. tostring(math.abs(mate))
    end
    if cp ~= nil then
        return string.format("%+.1f", cp / 100)
    end
    return ""
end

local function evalToRatio(cp, mate)
    if mate then return mate > 0 and 1.0 or 0.0 end
    local ratio = 1 / (1 + math.exp(-0.004 * (cp or 0)))
    return math.clamp(ratio, 0.05, 0.95)
end

local function queryEngine(fen, sideIsWhite)
    debug("Sending FEN: " .. tostring(fen))
    local body = HttpService:JSONEncode({
        fen = fen,
        depth = 21,
        analysis_time = ANALYSIS_TIME,
        engine = "stockfish",
        target_elo = 3000,
        include_alternative = true,
        multipv = MAX_ALT_ARROWS + 1,
    })
    local headers = {
        ["X-RoChess-Session"] = ROCHESS_SESSION,
        ["X-RoChess-Device"] = DEVICE_ID,
    }
    if API_KEY ~= "" then headers["X-API-Key"] = API_KEY end

    local ok, raw = pcall(function() return httppost(API_URL, body, "application/json", headers) end)
    if not ok then
        print("[New Chess] Error FEN: " .. tostring(fen) .. " | request failed: " .. tostring(raw))
        return nil
    end

    if DEBUG_RAW_ONCE and not rawPrinted then
        rawPrinted = true
        print("[New Chess] Raw API: " .. tostring(raw))
    end

    local decoded, result = pcall(function() return HttpService:JSONDecode(raw) end)
    if not decoded or type(result) ~= "table" then
        print("[New Chess] Error FEN: " .. tostring(fen) .. " | invalid API response")
        return nil
    end
    if not result.bestmove then
        print("[New Chess] Error FEN: " .. tostring(fen) .. " | " .. tostring(result.detail or result.error or "no best move"))
        return nil
    end

    local best = tostring(result.bestmove or "")
    if #best < 4 then return nil end

    local cp, mate = extractScore(result, sideIsWhite)
    local lines = {}
    local rawLines = result.lines or result.pvs or result.multipv or result.candidates
    if type(rawLines) == "table" then
        local bestScoreVal = nil
        for _, entry in ipairs(rawLines) do
            local moveUci = type(entry) == "table" and tostring(entry.uci or entry.move or entry.bestmove or "") or ""
            if #moveUci >= 4 then
                local lcp, lmate = extractScore(entry, sideIsWhite)
                local val = scoreToValue(lcp, lmate, sideIsWhite)
                if not bestScoreVal then bestScoreVal = val end
                if moveUci == best and cp == nil and mate == nil then
                    cp, mate = lcp, lmate
                end
                if moveUci ~= best and (lcp ~= nil or lmate ~= nil) then
                    if (bestScoreVal - val) <= BLUNDER_THRESHOLD_CP then
                        lines[#lines + 1] = { uci = moveUci, cp = lcp, mate = lmate }
                    end
                elseif moveUci ~= best then
                    lines[#lines + 1] = { uci = moveUci, cp = nil, mate = nil }
                end
            end
        end
    end

    if #lines == 0 and type(result.alternative) == "string" and #result.alternative >= 4 and result.alternative ~= best then
        lines[1] = { uci = result.alternative, cp = nil, mate = nil }
    end

    debug("Best move: " .. best)
    return {
        bestmove = best,
        cp = cp,
        mate = mate,
        lines = lines,
    }
end

local function hideAltArrows()
    for _, item in ipairs(altDrawings) do
        if item.line then item.line.Visible = false end
        if item.head then item.head.Visible = false end
        if item.label then item.label.Visible = false end
    end
end

local function hideEvalBar()
    if evalBg then evalBg.Visible = false end
    if evalWhiteFill then evalWhiteFill.Visible = false end
    if evalText then evalText.Visible = false end
end

local lastTableMatch = 0
RunService.RenderStepped:Connect(function()
    if tick() - lastTableMatch > 1 then
        lastTableMatch = tick()
        local pg = player and player:FindFirstChildOfClass("PlayerGui")
        local squares = pg and pg:FindFirstChild("Board2D") and pg.Board2D.Board:FindFirstChild("Squares")
        local points = {}
        if squares then
            for _, item in ipairs(squares:GetChildren()) do
                if #points >= 64 then break end
                if item.ClassName == "Frame" and item:FindFirstChild("Tint") then
                    local p, s = item.AbsolutePosition, item.AbsoluteSize
                    local index = #points + 1
                    points[index] = {x=p.X+s.X*.5, y=p.Y+s.Y*.5, file=9-((index-1)%8+1), rank=math.floor((index-1)/8)+1}
                end
            end
        end
        local winner, winnerScore = nil, -1
        local localFolder = workspace:FindFirstChild("ChessLocal")
        if localFolder and #points > 0 then
            for _, candidate in ipairs(localFolder:GetChildren()) do
                if candidate:FindFirstChild("OpponentPieces") then
                    local matched = 0
                    for _, x in ipairs(candidate:GetDescendants()) do
                        if x.ClassName == "MeshPart" and x.Name == "Body" then
                            local screen, visible = WorldToScreen(x.Position)
                            if visible then
                                local nearest = math.huge
                                for _, q in ipairs(points) do
                                    local dx, dy = screen.X-q.x, screen.Y-q.y
                                    local distance = math.sqrt(dx*dx+dy*dy)
                                    if distance < nearest then nearest = distance end
                                end
                                if nearest < 120 then matched = matched + 1 end
                            end
                        end
                    end
                    if matched > winnerScore then winner, winnerScore = candidate, matched end
                end
            end
        end
        if winner and winnerScore >= 4 then
            cachedTableFolder = winner
            cachedBoardPart = activeBoard(winner)
            cachedBoardAt = tick()
            if cachedBoardPart then
                local sumFX, sumLX, sumFR, sumLR = 0, 0, 0, 0
                for _, x in ipairs(winner:GetDescendants()) do
                    if x.ClassName == "MeshPart" and x.Name == "Body" then
                        local screen, visible = WorldToScreen(x.Position)
                        if visible then
                            local nearest, nearestPoint = math.huge, nil
                            for _, q in ipairs(points) do
                                local dx, dy = screen.X-q.x, screen.Y-q.y
                                local distance = math.sqrt(dx*dx+dy*dy)
                                if distance < nearest then nearest, nearestPoint = distance, q end
                            end
                            if nearestPoint and nearest < 120 then
                                local d = x.Position-cachedBoardPart.Position
                                sumFX = sumFX + (nearestPoint.file-4.5) * d:Dot(cachedBoardPart.CFrame.RightVector)
                                sumLX = sumLX + (nearestPoint.file-4.5)^2
                                sumFR = sumFR + (nearestPoint.rank-4.5) * d:Dot(cachedBoardPart.CFrame.LookVector)
                                sumLR = sumLR + (nearestPoint.rank-4.5)^2
                            end
                        end
                    end
                end
                if sumLX > 0 then fileAxisSign = sumFX >= 0 and 1 or -1 end
                if sumLR > 0 then rankAxisSign = sumFR >= 0 and 1 or -1 end
            end
        end
    end

    -- Render Evaluation Bar (if API returned eval/mate data)
    if ENABLE_EVAL_BAR and (evalCp ~= nil or evalMate ~= nil) then
        local viewport = workspace.CurrentCamera and workspace.CurrentCamera.ViewportSize or Vector2.new(1920, 1080)
        local barW, barH = 22, 320
        local barX = 24
        local barY = math.floor((viewport.Y - barH) * 0.5)
        local ratio = evalToRatio(evalCp, evalMate)
        local whiteH = math.floor(barH * ratio)

        if not evalBg then evalBg = Drawing.new("Square") end
        if not evalWhiteFill then evalWhiteFill = Drawing.new("Square") end
        if not evalText then evalText = Drawing.new("Text") end

        evalBg.Position = Vector2.new(barX, barY)
        evalBg.Size = Vector2.new(barW, barH)
        evalBg.Color = Color3.fromRGB(30, 30, 35)
        evalBg.Filled = true
        evalBg.ZIndex = 90
        evalBg.Visible = true

        evalWhiteFill.Position = Vector2.new(barX, barY + (barH - whiteH))
        evalWhiteFill.Size = Vector2.new(barW, whiteH)
        evalWhiteFill.Color = Color3.fromRGB(240, 240, 240)
        evalWhiteFill.Filled = true
        evalWhiteFill.ZIndex = 91
        evalWhiteFill.Visible = true

        evalText.Text = formatEval(evalCp, evalMate)
        evalText.Position = Vector2.new(barX + barW * 0.5, barY - 20)
        evalText.Size = 16
        evalText.Center = true
        evalText.Outline = true
        evalText.Color = Color3.fromRGB(245, 245, 245)
        evalText.ZIndex = 92
        evalText.Visible = true
    else
        hideEvalBar()
    end

    if not bestUci then
        if worldArrow then worldArrow.Visible = false end
        if worldHead then worldHead.Visible = false end
        hideAltArrows()
        return
    end

    local function worldSquare(square)
        local f = string.find(files, square:sub(1, 1), 1, true)
        local r = tonumber(square:sub(2, 2))
        if not f or not r then return nil end
        if not cachedBoardPart or tick() - cachedBoardAt > 1 then
            local tableFolder = activeTable()
            cachedBoardPart = activeBoard(tableFolder)
            cachedBoardAt = tick()
        end
        local boardPart = cachedBoardPart
        if not boardPart then return nil end
        local right, look = boardPart.CFrame.RightVector, boardPart.CFrame.LookVector
        local center = boardPart.Position - right * (BOARD_SQUARE_STEP * 3.5 * fileAxisSign) - look * (BOARD_SQUARE_STEP * 3.5 * rankAxisSign)
        return center + right * BOARD_SQUARE_STEP * fileAxisSign * (f - 1) + look * BOARD_SQUARE_STEP * rankAxisSign * (r - 1) + Vector3.new(0, BOARD_ARROW_HEIGHT, 0)
    end

    local function drawUciArrow(uci, color, lineObj, headObj)
        local a, b = worldSquare(uci:sub(1, 2)), worldSquare(uci:sub(3, 4))
        if not a or not b then return false end
        local from, vf = WorldToScreen(a)
        local to, vt = WorldToScreen(b)
        if not vf or not vt then return false end
        local dx, dy = to.X - from.X, to.Y - from.Y
        local length = math.sqrt(dx * dx + dy * dy)
        if length < 1 then return false end
        local ux, uy = dx / length, dy / length
        local px, py = -uy, ux
        local shaftEnd = Vector2.new(to.X - ux * 18, to.Y - uy * 18)

        lineObj.From, lineObj.To = from, shaftEnd
        lineObj.Color, lineObj.Thickness, lineObj.ZIndex, lineObj.Visible = color, 4, 100, true
        headObj.PointA = to
        headObj.PointB = Vector2.new(to.X - ux * 18 + px * 9, to.Y - uy * 18 + py * 9)
        headObj.PointC = Vector2.new(to.X - ux * 18 - px * 9, to.Y - uy * 18 - py * 9)
        headObj.Color, headObj.Filled, headObj.ZIndex, headObj.Visible = color, true, 100, true
        return true, from, to
    end

    if not worldArrow then worldArrow = Drawing.new("Line") end
    if not worldHead then worldHead = Drawing.new("Triangle") end

    local mainColor = isPremoveArrow and Color3.fromRGB(255, 215, 40) or Color3.fromRGB(40, 220, 80)
    if not drawUciArrow(bestUci, mainColor, worldArrow, worldHead) then
        worldArrow.Visible = false
        worldHead.Visible = false
        hideAltArrows()
        return
    end

    -- Render Alt-key candidate moves & scores
    local showAlt = UserInputService:IsKeyDown(Enum.KeyCode.LeftAlt) or UserInputService:IsKeyDown(Enum.KeyCode.RightAlt)
    if showAlt and #altMoves > 0 then
        local altColor = Color3.fromRGB(70, 140, 255)
        for idx = 1, math.min(#altMoves, MAX_ALT_ARROWS) do
            local candidate = altMoves[idx]
            if not altDrawings[idx] then
                altDrawings[idx] = {
                    line = Drawing.new("Line"),
                    head = Drawing.new("Triangle"),
                    label = Drawing.new("Text"),
                }
            end
            local slot = altDrawings[idx]
            local ok, from, to = drawUciArrow(candidate.uci, altColor, slot.line, slot.head)
            if ok then
                slot.line.ZIndex = 95
                slot.head.ZIndex = 95
                local scoreText = formatEval(candidate.cp, candidate.mate)
                if scoreText ~= "" then
                    slot.label.Text = scoreText
                    slot.label.Position = Vector2.new((from.X + to.X) * 0.5, (from.Y + to.Y) * 0.5 - 10)
                    slot.label.Size = 16
                    slot.label.Center = true
                    slot.label.Outline = true
                    slot.label.Color = Color3.fromRGB(255, 245, 80)
                    slot.label.ZIndex = 105
                    slot.label.Visible = true
                else
                    slot.label.Visible = false
                end
            else
                slot.line.Visible = false
                slot.head.Visible = false
                slot.label.Visible = false
            end
        end
        for idx = #altMoves + 1, #altDrawings do
            local slot = altDrawings[idx]
            slot.line.Visible = false
            slot.head.Visible = false
            slot.label.Visible = false
        end
    else
        hideAltArrows()
    end
end)

task.spawn(function()
    while running do
        local moves = readMoves()
        local key = table.concat(moves, " ")
        if cachedTableFolder then
            if key == pendingMoveText then
                pendingMoveReads = pendingMoveReads + 1
            else
                pendingMoveText = key
                pendingMoveReads = 1
            end

            if pendingMoveReads >= 2 and key ~= lastMoveText then
                local fen, err, board, white, rights, ep, fullmove = buildFen(moves)
                if not fen then
                    if key == parseFailKey then
                        parseFailReads = parseFailReads + 1
                    else
                        parseFailKey = key
                        parseFailReads = 1
                    end
                    if parseFailReads >= 3 then
                        fen, err, board, white, rights, ep, fullmove = livePieceFen(moves)
                        parseFailReads = 0
                    end
                else
                    parseFailKey = nil
                    parseFailReads = 0
                end

                if fen then
                    local positionKey = fen:match("^(%S+ %S+ %S+ %S+)")
                    if positionKey and positionKey ~= lastPositionKey then
                        local myColor = detectMyColor(cachedTableFolder)
                        local turnColor = white and "w" or "b"
                        local res = queryEngine(fen, white)

                        if res then
                            evalCp, evalMate = res.cp, res.mate
                            local handledAsPremove = false

                            -- If it's the opponent's turn, simulate their predicted trade/capture for a yellow recapture premove
                            if ENABLE_RECAPTURE_PREMOVE and myColor and turnColor ~= myColor and board then
                                local oppTo = res.bestmove:sub(3, 4)
                                local targetPiece = board[oppTo]
                                local targetIsMine = targetPiece and ((targetPiece == targetPiece:upper()) == (myColor == "w"))
                                if targetIsMine then
                                    local simBoard = copyBoard(board)
                                    local movedPiece = simBoard[res.bestmove:sub(1, 2)]
                                    if applyUci(simBoard, res.bestmove) then
                                        local simRights = updateRights(rights, res.bestmove, targetPiece)
                                        local simEp = nextEnPassant(movedPiece, res.bestmove)
                                        local simWhite = not white
                                        local simFullmove = fullmove + (white and 0 or 1)
                                        local simFen = boardToFen(simBoard, simWhite, simRights, simEp, simFullmove)
                                        local preRes = queryEngine(simFen, simWhite)
                                        if preRes then
                                            bestUci = preRes.bestmove
                                            isPremoveArrow = true
                                            altMoves = preRes.lines
                                            if evalCp == nil and evalMate == nil then
                                                evalCp, evalMate = preRes.cp, preRes.mate
                                            end
                                            handledAsPremove = true
                                            debug("Recapture premove: " .. tostring(bestUci) .. " (vs " .. res.bestmove .. ")")
                                        end
                                    end
                                end
                            end

                            if not handledAsPremove then
                                bestUci = res.bestmove
                                isPremoveArrow = false
                                altMoves = res.lines
                            end

                            lastPositionKey = positionKey
                            lastMoveText = key
                        end
                    end
                elseif err and DEBUG and parseFailReads == 1 then
                    print("[New Chess] FEN build error: " .. tostring(err))
                end
            end
        end
        task.wait(POLL_INTERVAL)
    end
end)
