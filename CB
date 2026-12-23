local Players = game:GetService("Players")
local player = Players.LocalPlayer
local API_URL = "https://rochess-gateway.vercel.app/api/analyze"
local API_KEY = ""
local ROCHESS_SESSION = tostring(tick()) .. ":" .. tostring(math.random(1, 1000000000))
local DEVICE_ID = "anonymous"
pcall(function() DEVICE_ID = tostring(gethwid()) end)
if DEVICE_ID == "" or DEVICE_ID == "nil" then DEVICE_ID = "anonymous" end
local running = true
local DEBUG = true
local lastMoveText = nil
local lastPositionKey = nil
local pendingMoveText = nil
local pendingMoveReads = 0
local parseFailKey = nil
local parseFailReads = 0
local bestArrow, bestHead = nil, nil
local worldArrow, worldHead = nil, nil
local bestUci = nil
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
            if x.ClassName == "MeshPart" and x.Name == "Body" then reference = x.Position break end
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
        local color = body.Color
        local white = color and color.R > 150
        local whiteCode = ({p="P", n="N", b="B", r="R", q="Q", k="K"})[code]
        local squareName = string.sub(files, file, file) .. tostring(rank)
        board[squareName] = white and whiteCode or code
    end
    local opponent = tableFolder:FindFirstChild("OpponentPieces")
    for _, model in ipairs(tableFolder:GetChildren()) do
        if model.ClassName == "Model" and model.Name ~= "ChessClock" and model.Name ~= "OpponentPieces" then put(model) end
    end
    if opponent then
        for _, model in ipairs(opponent:GetChildren()) do
            if model.ClassName == "Model" then put(model) end
        end
    end
    local count = 0
    for _ in pairs(board) do count = count + 1 end
    if count < 4 then return nil end
    local rows = {}
    for rank = 8, 1, -1 do
        local row, empty = "", 0
        for file = 1, 8 do
            local piece = board[string.sub(files, file, file) .. tostring(rank)]
            if piece then
                if empty > 0 then row, empty = row .. tostring(empty), 0 end
                row = row .. piece
            else empty = empty + 1 end
        end
        if empty > 0 then row = row .. tostring(empty) end
        rows[#rows + 1] = row
    end
    local whiteToMove = (#moves % 2) == 0
    return table.concat(rows, "/") .. " " .. (whiteToMove and "w" or "b") .. " - - 0 1"
end

local back = {R="Rook", N="Knight", B="Bishop", Q="Queen", K="King"}

local function sq(file, rank)
    return string.sub(files, file, file) .. tostring(rank)
end

local function fileOf(s) return string.find(files, s:sub(1, 1), 1, true) end
local function rankOf(s) return tonumber(s:sub(2, 2)) end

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
    local promotion = san:match("=([QRBN])")
    san = san:gsub("=([QRBN])", "")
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
    board[from], board[to] = nil, piece
    if uci:sub(5, 5) ~= "" then board[to] = uci:sub(5, 5):upper() == uci:sub(5, 5) and uci:sub(5, 5) or uci:sub(5, 5) end
    if piece:upper() == "K" and math.abs(fileOf(to) - fileOf(from)) == 2 then
        local home = piece == "K" and "1" or "8"
        local rookFrom, rookTo
        if to:sub(1,1) == "g" then rookFrom, rookTo = "h"..home, "f"..home
        else rookFrom, rookTo = "a"..home, "d"..home end
        board[rookTo], board[rookFrom] = board[rookFrom], nil
    end
    return true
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
    local board, white, rights = initialBoard(), true, "KQkq"
    local function removeRight(ch)
        rights = rights:gsub(ch, "")
    end
    local function updateRights(uci, captured)
        local from, to = uci:sub(1, 2), uci:sub(3, 4)
        if from == "e1" then removeRight("K"); removeRight("Q") end
        if from == "e8" then removeRight("k"); removeRight("q") end
        if from == "h1" then removeRight("K") end
        if from == "a1" then removeRight("Q") end
        if from == "h8" then removeRight("k") end
        if from == "a8" then removeRight("q") end
        if captured == "R" and to == "h1" then removeRight("K") end
        if captured == "R" and to == "a1" then removeRight("Q") end
        if captured == "r" and to == "h8" then removeRight("k") end
        if captured == "r" and to == "a8" then removeRight("q") end
    end
    local i = 1
    while i <= #moves do
        local san = moves[i]
        local uci = parseMove(board, san, white)
        local captured = uci and board[uci:sub(3, 4)]
        if not uci or not applyUci(board, uci) then return nil, "could not parse " .. san end
        updateRights(uci, captured)
        white = not white
        i = i + 1
    end
    local rows = {}
    for rank = 8, 1, -1 do
        local row, empty = "", 0
        for file = 1, 8 do
            local p = board[sq(file, rank)]
            if p then if empty > 0 then row, empty = row .. tostring(empty), 0 end; row = row .. p else empty = empty + 1 end
        end
        if empty > 0 then row = row .. tostring(empty) end
        rows[#rows + 1] = row
    end
    if rights == "" then rights = "-" end
    return table.concat(rows, "/") .. " " .. (white and "w" or "b") .. " " .. rights .. " - 0 " .. tostring(math.floor(#moves / 2) + 1)
end

local function analyze(fen)
    debug("Sending FEN: " .. tostring(fen))
    local body = game:GetService("HttpService"):JSONEncode({fen=fen, depth=21, analysis_time=1.0, engine="stockfish", target_elo=3000})
    local headers = { ["X-RoChess-Session"] = ROCHESS_SESSION, ["X-RoChess-Device"] = DEVICE_ID }
    if API_KEY ~= "" then headers["X-API-Key"] = API_KEY end
    local ok, raw = pcall(function() return httppost(API_URL, body, "application/json", headers) end)
    if not ok then
        print("[New Chess] Error FEN: " .. tostring(fen) .. " | request failed: " .. tostring(raw))
        return false
    end
    local decoded, result = pcall(function() return game:GetService("HttpService"):JSONDecode(raw) end)
    if not decoded or type(result) ~= "table" then
        print("[New Chess] Error FEN: " .. tostring(fen) .. " | invalid API response")
        return false
    end
    if not result.bestmove then
        print("[New Chess] Error FEN: " .. tostring(fen) .. " | " .. tostring(result.detail or result.error or "no best move"))
        return false
    end
    local uci = tostring(result.bestmove or "")
    debug("FEN: " .. tostring(fen))
    debug("Best move: " .. uci)
    bestUci = #uci >= 4 and uci or nil
    return true
end

local RunService = game:GetService("RunService")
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
        if not bestUci then
            if worldArrow then worldArrow.Visible = false end
            if worldHead then worldHead.Visible = false end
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
            local half = boardPart.Size.X * 0.5
            local right, look = boardPart.CFrame.RightVector, boardPart.CFrame.LookVector
            local center = boardPart.Position - right * (BOARD_SQUARE_STEP * 3.5 * fileAxisSign) - look * (BOARD_SQUARE_STEP * 3.5 * rankAxisSign)
            return center + right * BOARD_SQUARE_STEP * fileAxisSign * (f - 1) + look * BOARD_SQUARE_STEP * rankAxisSign * (r - 1) + Vector3.new(0, BOARD_ARROW_HEIGHT, 0)
        end
        local a, b = worldSquare(bestUci:sub(1, 2)), worldSquare(bestUci:sub(3, 4))
        if not a or not b then return end
        local from, vf = WorldToScreen(a)
        local to, vt = WorldToScreen(b)
        if not vf or not vt then
            if worldArrow then worldArrow.Visible = false end
            if worldHead then worldHead.Visible = false end
            return
        end
        local dx, dy = to.X - from.X, to.Y - from.Y
        local length = math.sqrt(dx * dx + dy * dy)
        if length < 1 then return end
        local ux, uy = dx / length, dy / length
        local px, py = -uy, ux
        local shaftEnd = Vector2.new(to.X - ux * 18, to.Y - uy * 18)
        if not worldArrow then worldArrow = Drawing.new("Line") end
        if not worldHead then worldHead = Drawing.new("Triangle") end
        worldArrow.From, worldArrow.To = from, shaftEnd
        worldArrow.Color, worldArrow.Thickness, worldArrow.ZIndex, worldArrow.Visible = Color3.fromRGB(40, 220, 80), 4, 100, true
        worldHead.PointA = to
        worldHead.PointB = Vector2.new(to.X - ux * 18 + px * 9, to.Y - uy * 18 + py * 9)
        worldHead.PointC = Vector2.new(to.X - ux * 18 - px * 9, to.Y - uy * 18 - py * 9)
        worldHead.Color, worldHead.Filled, worldHead.ZIndex, worldHead.Visible = Color3.fromRGB(40, 220, 80), true, 100, true
end)

task.spawn(function()
    while running do
        local moves = readMoves()
        local key = table.concat(moves, " ")
        if #moves > 0 and cachedTableFolder then
            if key == pendingMoveText then
                pendingMoveReads = pendingMoveReads + 1
            else
                pendingMoveText = key
                pendingMoveReads = 1
            end
            if pendingMoveReads >= 2 and key ~= lastMoveText then
                local fen, err = buildFen(moves)
                if not fen then
                    if key == parseFailKey then
                        parseFailReads = parseFailReads + 1
                    else
                        parseFailKey = key
                        parseFailReads = 1
                    end
                    if parseFailReads >= 3 then
                        fen, err = livePieceFen(moves)
                        parseFailReads = 0
                    end
                else
                    parseFailKey = nil
                    parseFailReads = 0
                end
                if fen then
                    local positionKey = fen:match("^(%S+ %S+ %S+ %S+)")
                    if positionKey and positionKey ~= lastPositionKey and analyze(fen) then
                        lastPositionKey = positionKey
                        lastMoveText = key
                    end
                elseif err and DEBUG and parseFailReads == 1 then
                    print("[New Chess] FEN build error: " .. tostring(err))
                end
            end
        end
        task.wait(0.5)
    end
end)
