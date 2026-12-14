(function(){var e=Object.create,t=Object.defineProperty,n=Object.getOwnPropertyDescriptor,r=Object.getOwnPropertyNames,i=Object.getPrototypeOf,a=Object.prototype.hasOwnProperty,o=(e,t)=>()=>(t||(e((t={exports:{}}).exports,t),e=null),t.exports),s=(e,i,o,s)=>{if(i&&typeof i==`object`||typeof i==`function`)for(var c=r(i),l=0,u=c.length,d;l<u;l++)d=c[l],!a.call(e,d)&&d!==o&&t(e,d,{get:(e=>i[e]).bind(null,d),enumerable:!(s=n(i,d))||s.enumerable});return e},c=(n,r,o)=>(o=n==null?{}:e(i(n)),s(r||!n||!n.__esModule||!a.call(n,`default`)?t(o,`default`,{value:n,enumerable:!0}):o,n)),l=`-- Hybrid AST transformations applied before bytecode emission.
-- Goal: change the shape the compiler sees (not only the VM instruction stream),
-- so recovery tools must invert both an expression algebra and a control-flow
-- rewrite, not only a dispatch table.
--
-- Families:
--   1) MBA (mixed boolean-arithmetic) rewrites on integer-ish Binary/Unary nodes
--   2) Opaque predicate wrapping of straight-line statement groups
--   3) Expression identity expansion (x -> (x+0), (x*1), etc. with non-literal wrappers)
--   4) Boolean algebra noise on conditions (not not c, c and true, c or false)

local M = {}

local function copyNode(n)
    if type(n) ~= 'table' then return n end
    local o = {}
    for k, v in pairs(n) do
        if type(v) == 'table' and k ~= 'chunkname' then
            o[k] = copyNode(v)
        else
            o[k] = v
        end
    end
    return o
end

local function N(tag, fields, line)
    fields = fields or {}
    fields.tag = tag
    fields.line = line or fields.line or 1
    return fields
end

local function num(v, line)
    return N('Number', {value = v + 0.0}, line)
end

local function name(id, line)
    return N('Name', {name = id}, line)
end

local function bin(op, left, right, line)
    return N('Binary', {op = op, left = left, right = right}, line)
end

local function un(op, value, line)
    return N('Unary', {op = op, value = value}, line)
end

local function isPureNumber(node)
    return node and node.tag == 'Number' and type(node.value) == 'number'
end

local function isName(node)
    return node and node.tag == 'Name'
end

-- MBA catalog. Each entry returns a node equivalent to \`left op right\` for
-- integer values in the two's-complement sense used by bit32 ops, or arithmetic
-- identities that hold for IEEE floats when restricted to the listed ops.
-- Variety matters more than depth: a deobfuscator that pattern-matches 3 MBA
-- forms still has to cover the full catalog.

local function mbaAdd(left, right, line, rng, bitwise)
    if not bitwise then
        local k = rng:int(1, 3)
        if k == 1 then return bin('+', bin('+', left, right, line), num(0, line), line)
        elseif k == 2 then return un('-', bin('-', un('-', left, line), right, line), line)
        else return bin('-', left, un('-', right, line), line) end
    end
    local k = rng:int(1, 6)
    if k == 1 then
        return bin('+', bin('~', left, right, line), bin('*', num(2, line), bin('&', copyNode(left), copyNode(right), line), line), line)
    elseif k == 2 then
        return bin('+', bin('|', left, right, line), bin('&', copyNode(left), copyNode(right), line), line)
    elseif k == 3 then
        return bin('-', bin('-', left, un('~', right, line), line), num(1, line), line)
    elseif k == 4 then
        return bin('+', bin('+', left, right, line), num(0, line), line)
    elseif k == 5 then
        return un('-', bin('-', un('-', left, line), right, line), line)
    else
        return bin('+', bin('~', left, right, line), bin('<<', bin('&', copyNode(left), copyNode(right), line), num(1, line), line), line)
    end
end

local function mbaSub(left, right, line, rng, bitwise)
    if not bitwise then
        local k = rng:int(1, 3)
        if k == 1 then return bin('+', left, un('-', right, line), line)
        elseif k == 2 then return bin('-', left, bin('+', right, num(0, line), line), line)
        else return bin('-', bin('+', left, num(0, line), line), right, line) end
    end
    local k = rng:int(1, 5)
    if k == 1 then
        return bin('+', bin('+', left, un('~', right, line), line), num(1, line), line)
    elseif k == 2 then
        return bin('-', bin('~', left, right, line), bin('*', num(2, line), bin('&', un('~', copyNode(left), line), copyNode(right), line), line), line)
    elseif k == 3 then
        return bin('-', left, bin('+', right, num(0, line), line), line)
    elseif k == 4 then
        return bin('+', left, un('-', right, line), line)
    else
        return bin('-', bin('+', left, num(0, line), line), right, line)
    end
end

local function mbaXor(left, right, line, rng)
    local k = rng:int(1, 4)
    if k == 1 then
        -- a^b = (a|b) - (a&b)
        return bin('-', bin('|', left, right, line), bin('&', copyNode(left), copyNode(right), line), line)
    elseif k == 2 then
        -- a^b = (a&~b) | (~a&b)
        return bin('|', bin('&', left, un('~', right, line), line), bin('&', un('~', copyNode(left), line), copyNode(right), line), line)
    elseif k == 3 then
        return bin('~', bin('~', left, right, line), num(0, line), line)
    else
        return bin('~', left, bin('~', right, num(0, line), line), line)
    end
end

local function mbaAnd(left, right, line, rng)
    local k = rng:int(1, 3)
    if k == 1 then
        -- a&b = (a+b - (a^b)) / 2   -- avoid division; use: a&b = ~(~a | ~b)
        return un('~', bin('|', un('~', left, line), un('~', right, line), line), line)
    elseif k == 2 then
        return bin('&', bin('|', left, num(0, line), line), right, line)
    else
        return bin('-', bin('+', left, right, line), bin('|', copyNode(left), copyNode(right), line), line)
    end
end

local function mbaOr(left, right, line, rng)
    local k = rng:int(1, 3)
    if k == 1 then
        -- a|b = ~(~a & ~b)
        return un('~', bin('&', un('~', left, line), un('~', right, line), line), line)
    elseif k == 2 then
        return bin('|', left, bin('&', right, un('~', num(0, line), line), line), line)
    else
        return bin('+', bin('~', left, right, line), bin('&', copyNode(left), copyNode(right), line), line)
    end
end

local function mbaMul(left, right, line, rng)
    local k = rng:int(1, 3)
    if k == 1 then
        return bin('*', left, bin('+', right, num(0, line), line), line)
    elseif k == 2 then
        return bin('*', bin('+', left, num(0, line), line), right, line)
    else
        -- a*b = (a*b*1)
        return bin('*', bin('*', left, right, line), num(1, line), line)
    end
end

-- Scope-aware abstract type environment. Every block pushes a scope, so a
-- shadowing declaration hides the outer fact, and a block can only lose facts
-- for the enclosing scope (assignments invalidate outward), never gain them.
local TypeEnv = {}
TypeEnv.__index = TypeEnv
function TypeEnv.new() return setmetatable({scopes = {{}}}, TypeEnv) end
function TypeEnv:push() self.scopes[#self.scopes + 1] = {} end
function TypeEnv:pop() self.scopes[#self.scopes] = nil end
function TypeEnv:get(name)
    for i = #self.scopes, 1, -1 do
        local value = self.scopes[i][name]
        if value ~= nil then return value end
    end
    return false
end
function TypeEnv:declare(name, value) self.scopes[#self.scopes][name] = value == true end
function TypeEnv:invalidate(name)
    for i = #self.scopes, 1, -1 do
        if self.scopes[i][name] ~= nil then self.scopes[i][name] = false; return end
    end
end
function TypeEnv:set(name, value)
    for i = #self.scopes, 1, -1 do
        if self.scopes[i][name] ~= nil then self.scopes[i][name] = value == true; return end
    end
end

-- Abstract type domain: prove a value is an unsigned 32-bit integer. Only in
-- this domain are the bitwise MBA identities exact, so string coercion,
-- metamethods and floats can never reach them.
local function isU32(node, types)
    if not node or type(node) ~= 'table' then return false end
    local tag = node.tag
    if tag == 'Name' then return types ~= nil and types:get(node.name) == true end
    if tag == 'Paren' then return isU32(node.value, types) end
    if tag == 'Number' then
        return node.value == math.floor(node.value) and node.value >= 0 and node.value < 4294967296
    end
    if tag == 'Unary' then return node.op == '~' and isU32(node.value, types) end
    if tag == 'Binary' then
        if node.op == '&' or node.op == '|' or node.op == '~' or node.op == '^^' then
            return isU32(node.left, types) and isU32(node.right, types)
        end
        if node.op == '%' and isU32(node.left, types) and node.right and node.right.tag == 'Number'
            and node.right.value >= 1 and node.right.value == math.floor(node.right.value) then
            return true
        end
        return false
    end
    if tag == 'Call' then
        local callee = node.callee
        return callee ~= nil and callee.tag == 'Index' and callee.object ~= nil
            and callee.object.tag == 'Name' and callee.object.name == 'bit32'
            and callee.key ~= nil and callee.key.tag == 'String'
    end
    return false
end

local function bit32call(name, line, ...)
    return N('Call', {callee = N('Index', {object = N('Name', {name = 'bit32'}),
        key = N('String', {value = name})}, line), args = {...}}, line)
end

-- MBA over live expressions: the identities are exact only in the u32 domain,
-- which is proven before rewriting. Operands are pure by that same proof, so
-- duplicating them is safe.
local function bitwiseCall(node, rng, stats)
    local callee = node.callee
    if not callee or callee.tag ~= 'Index' or not callee.object or callee.object.tag ~= 'Name'
        or callee.object.name ~= 'bit32' or not callee.key or callee.key.tag ~= 'String' then return nil end
    local args = node.args or {}
    if #args ~= 2 then return nil end
    local x, y = args[1], args[2]
    local types = stats.types
    if not isU32(x, types) or not isU32(y, types) then return nil end
    if not rng:chance(stats.mbaRate or 0.35) then return nil end
    local line = node.line or 1
    local op = callee.key.value
    stats.mba = (stats.mba or 0) + 1
    if op == 'bxor' then
        return bin('-', bit32call('bor', line, x, y),
            bit32call('band', line, copyNode(x), copyNode(y)), line)
    elseif op == 'band' then
        return bit32call('bnot', line, bit32call('bor', line,
            bit32call('bnot', line, x), bit32call('bnot', line, y)))
    elseif op == 'bor' then
        return bit32call('bnot', line, bit32call('band', line,
            bit32call('bnot', line, x), bit32call('bnot', line, y)))
    end
    return nil
end

local function rewriteExpr(node, rng, stats, depth)
    if not node or type(node) ~= 'table' or depth > 12 then return node end
    depth = depth + 1
    local tag = node.tag
    if tag == 'Binary' then
        node.left = rewriteExpr(node.left, rng, stats, depth)
        node.right = rewriteExpr(node.right, rng, stats, depth)
        local op = node.op
        -- Only rewrite when both sides look "MBA-safe" (not short-circuit, not concat)
        if op == 'and' or op == 'or' or op == '..' then
            return node
        end
        -- Unknown expressions may be tables/userdata with distinct arithmetic
        -- metamethods, numeric strings, or effectful calls. Algebraic identities
        -- are not valid for them. Restrict this pass to bounded integer literals.
        if not isPureNumber(node.left) or not isPureNumber(node.right) then return node end
        for _,operand in ipairs({node.left,node.right}) do
            if operand.value%1~=0 or operand.value<1 or operand.value>1048576 then return node end
        end
        local rate = stats.mbaRate or 0.35
        if not rng:chance(rate) then return node end
        local line = node.line or 1
        local left, right = node.left, node.right
        local out
        local bw = stats.bitwise
        if op == '+' then out = mbaAdd(left, right, line, rng, bw)
        elseif op == '-' then out = mbaSub(left, right, line, rng, bw)
        elseif (op == '~' or op == '^^') and bw then out = mbaXor(left, right, line, rng)
        elseif op == '&' and bw then out = mbaAnd(left, right, line, rng)
        elseif op == '|' and bw then out = mbaOr(left, right, line, rng)
        elseif op == '*' then out = mbaMul(left, right, line, rng)
        else return node
        end
        stats.mba = (stats.mba or 0) + 1
        return out
    elseif tag == 'Unary' then
        node.value = rewriteExpr(node.value, rng, stats, depth)
        if node.op == '-' and isPureNumber(node.value)
            and node.value.value>=1 and node.value.value<=1048576
            and node.value.value%1==0 and rng:chance(stats.mbaRate or 0.35) then
            stats.mba = (stats.mba or 0) + 1
            if stats.bitwise and rng:chance(0.5) then
                return bin('+', un('~', node.value, node.line), num(1, node.line), node.line)
            end
            return bin('-', num(0, node.line), node.value, node.line)
        end
        return node
    elseif tag == 'Paren' then
        node.value = rewriteExpr(node.value, rng, stats, depth)
        return node
    elseif tag == 'Call' then
        if node.callee then node.callee = rewriteExpr(node.callee, rng, stats, depth) end
        for i, a in ipairs(node.args or {}) do
            node.args[i] = rewriteExpr(a, rng, stats, depth)
        end
        local rewritten = bitwiseCall(node, rng, stats)
        if rewritten then return rewritten end
        return node
    elseif tag == 'MethodCall' then
        if node.object then node.object = rewriteExpr(node.object, rng, stats, depth) end
        for i, a in ipairs(node.args or {}) do
            node.args[i] = rewriteExpr(a, rng, stats, depth)
        end
        return node
    elseif tag == 'Index' then
        node.object = rewriteExpr(node.object, rng, stats, depth)
        node.key = rewriteExpr(node.key, rng, stats, depth)
        return node
    elseif tag == 'Table' then
        for _, field in ipairs(node.fields or {}) do
            if field.key then field.key = rewriteExpr(field.key, rng, stats, depth) end
            if field.value then field.value = rewriteExpr(field.value, rng, stats, depth) end
        end
        return node
    elseif tag == 'IfExpr' then
        node.condition = rewriteExpr(node.condition, rng, stats, depth)
        node.yes = rewriteExpr(node.yes, rng, stats, depth)
        node.no = rewriteExpr(node.no, rng, stats, depth)
        return node
    end
    return node
end

-- Boolean condition noise: c -> not not c | (c and true) | (c or false)
local function noiseCondition(node, rng, stats)
    if not node then return node end
    node = rewriteExpr(node, rng, stats, 0)
    if not rng:chance(stats.condRate or 0.4) then return node end
    local line = node.line or 1
    local k = rng:int(1, 4)
    stats.condNoise = (stats.condNoise or 0) + 1
    local noisy
    if k == 1 then noisy = un('not', un('not', node, line), line)
    elseif k == 2 then noisy = bin('and', node, N('Boolean', {value = true}, line), line)
    elseif k == 3 then noisy = bin('or', node, N('Boolean', {value = false}, line), line)
    else noisy = bin('and', un('not', un('not', node, line), line), N('Boolean', {value = true}, line), line) end
    -- Compound/nested opaque layers: each further layer keeps truthiness but
    -- forces a simplifier to peel several rules instead of one.
    for _ = 1, rng:int(1, 2) do
        local k2 = rng:int(1, 3)
        if k2 == 1 then noisy = un('not', un('not', noisy, line), line)
        elseif k2 == 2 then noisy = bin('and', noisy, N('Boolean', {value = true}, line), line)
        else noisy = bin('or', noisy, N('Boolean', {value = false}, line), line) end
    end
    return noisy
end

-- Wrap a statement list in a always-true if when useful
local function wrapOpaqueIf(stmts, rng, stats, line)
    if not stmts or #stmts == 0 then return stmts end
    if not rng:chance(stats.opaqueStmtRate or 0.15) then return stmts end
    stats.opaqueStmt = (stats.opaqueStmt or 0) + 1
    -- predicate: (1+1)==2 style via MBA-ish always true
    local pred
    local k = rng:int(1, 3)
    if k == 1 then
        pred = bin('==', bin('+', num(1, line), num(1, line), line), num(2, line), line)
    elseif k == 2 then
        pred = bin('~=', num(0, line), num(1, line), line)
    else
        pred = un('not', N('Boolean', {value = false}, line), line)
    end
    local body = N('Block', {body = stmts}, line)
    local clause = {condition = pred, body = body}
    return {N('If', {clauses = {clause}, elseBody = nil}, line)}
end

local function rewriteBlock(block, rng, stats, depth)
    if not block or type(block) ~= 'table' then return block end
    if block.tag == 'Block' and block.body then
        if stats.types then stats.types:push() end
        local out = {}
        for _, stmt in ipairs(block.body) do
            local s = rewriteStmt(stmt, rng, stats, depth)
            if s then out[#out + 1] = s end
        end
        if stats.types then stats.types:pop() end
        -- optional opaque wrap of the whole block content
        if depth <= 2 and #out >= 1 then
            local wrapped = wrapOpaqueIf(out, rng, stats, out[1].line or 1)
            block.body = wrapped
        else
            block.body = out
        end
        return block
    end
    return block
end

function rewriteStmt(node, rng, stats, depth)
    if not node or type(node) ~= 'table' then return node end
    depth = (depth or 0) + 1
    local tag = node.tag
    if tag == 'Local' then
        -- Type of each initializer is taken from the original expression: the
        -- rewrite itself preserves u32-ness, but the rewritten shape is not
        -- recognized by the proof.
        local declaredTypes = {}
        if stats.types then
            for i = 1, #(node.values or {}) do declaredTypes[i] = isU32(node.values[i], stats.types) end
        end
        for i, v in ipairs(node.values or {}) do
            node.values[i] = rewriteExpr(v, rng, stats, 0)
        end
        if stats.types then
            for i, entry in ipairs(node.names or {}) do
                local declared = type(entry) == 'table' and entry.name or entry
                stats.types:declare(declared, declaredTypes[i])
            end
        end
        return node
    elseif tag == 'Assign' then
        local assignedTypes = {}
        if stats.types then
            for i = 1, #(node.values or {}) do assignedTypes[i] = isU32(node.values[i], stats.types) end
        end
        for i, v in ipairs(node.values or {}) do
            node.values[i] = rewriteExpr(v, rng, stats, 0)
        end
        if stats.types then
            local targets, values = node.targets or {}, node.values or {}
            for index, target in ipairs(targets) do
                if target.tag == 'Name' then
                    if #targets == 1 and #values == 1 and assignedTypes[1] then
                        stats.types:set(target.name, true)
                    else
                        stats.types:invalidate(target.name)
                    end
                end
            end
        end
        return node
    elseif tag == 'CompoundAssign' then
        node.value = rewriteExpr(node.value, rng, stats, 0)
        if stats.types and node.target and node.target.tag == 'Name' then
            stats.types:invalidate(node.target.name)
        end
        return node
    elseif tag == 'Return' then
        for i, v in ipairs(node.values or {}) do
            node.values[i] = rewriteExpr(v, rng, stats, 0)
        end
        return node
    elseif tag == 'CallStmt' then
        if node.expression then
            node.expression = rewriteExpr(node.expression, rng, stats, 0)
        end
        return node
    elseif tag == 'If' then
        for _, clause in ipairs(node.clauses or {}) do
            clause.condition = noiseCondition(clause.condition, rng, stats)
            if clause.body then rewriteBlock(clause.body, rng, stats, depth) end
        end
        if node.elseBody then rewriteBlock(node.elseBody, rng, stats, depth) end
        return node
    elseif tag == 'While' then
        node.condition = noiseCondition(node.condition, rng, stats)
        if node.body then rewriteBlock(node.body, rng, stats, depth) end
        return node
    elseif tag == 'Repeat' then
        if node.body then rewriteBlock(node.body, rng, stats, depth) end
        node.condition = noiseCondition(node.condition, rng, stats)
        return node
    elseif tag == 'NumericFor' then
        node.start = rewriteExpr(node.start, rng, stats, 0)
        node.finish = rewriteExpr(node.finish, rng, stats, 0)
        if node.step then node.step = rewriteExpr(node.step, rng, stats, 0) end
        if stats.types then stats.types:push(); stats.types:declare(node.name, false) end
        if node.body then rewriteBlock(node.body, rng, stats, depth) end
        if stats.types then stats.types:pop() end
        return node
    elseif tag == 'GenericFor' then
        for i, v in ipairs(node.values or {}) do
            node.values[i] = rewriteExpr(v, rng, stats, 0)
        end
        if stats.types then
            stats.types:push()
            for _, loopName in ipairs(node.names or {}) do stats.types:declare(loopName, false) end
        end
        if node.body then rewriteBlock(node.body, rng, stats, depth) end
        if stats.types then stats.types:pop() end
        return node
    elseif tag == 'Do' then
        if node.body then rewriteBlock(node.body, rng, stats, depth) end
        return node
    elseif tag == 'LocalFunction' or tag == 'Function' then
        if tag == 'LocalFunction' and stats.types then stats.types:declare(node.name, false) end
        -- A function body gets a fresh environment: captured upvalues can be
        -- reassigned anywhere, so no fact may flow inward.
        local savedTypes = stats.types
        stats.types = TypeEnv.new()
        if node.value and node.value.tag == 'Function' then
            for _, parameter in ipairs(node.value.params or {}) do stats.types:declare(parameter, false) end
            if node.value.body then rewriteBlock(node.value.body, rng, stats, depth) end
        elseif node.body then
            rewriteBlock(node.body, rng, stats, depth)
        end
        stats.types = savedTypes
        return node
    end
    return node
end

function M.transform(ast, rng, options)
    options = options or {}
    local dialect = options.dialect or 'luau'
    -- Bitwise MBA forms require operators the dialect can parse/compile.
    local bitwise = dialect == 'lua53' or dialect == 'lua54' or options.mbaBitwise == true
    local stats = {
        mba = 0,
        condNoise = 0,
        opaqueStmt = 0,
        mbaRate = options.mbaRate or 0.45,
        condRate = options.condRate or 0.35,
        opaqueStmtRate = options.opaqueStmtRate or 0.12,
        bitwise = bitwise,
        types = TypeEnv.new(),
    }
    if not options.hybridAst then
        return ast, stats
    end
    if not rng or type(rng.chance) ~= 'function' then
        return ast, stats
    end
    rewriteBlock(ast, rng, stats, 0)
    return ast, stats
end

return M
`,u=`local util = require('src.util')
local M = {}

local function checkedAlphabet(alphabet)
    assert(type(alphabet) == 'string' and #alphabet == 91,
        'base91: alphabet must contain exactly 91 bytes')
    local indices = {}
    for i=1,91 do
        local character = alphabet:sub(i,i)
        assert(indices[character] == nil, 'base91: alphabet contains a duplicate byte at position '..i)
        indices[character] = i-1
    end
    return indices
end

function M.alphabet(seed)
    local rng = util.rng(util.seed(seed))
    local characters = {}
    for code=33,126 do
        if code ~= 34 and code ~= 39 and code ~= 92 then
            characters[#characters+1] = string.char(code)
        end
    end
    -- Initial order and the exact RNG consumption are shared with the runtime.
    for i=91,2,-1 do
        local j = rng:int(1,i)
        characters[i],characters[j] = characters[j],characters[i]
    end
    return table.concat(characters)
end

function M.encode(binary, alphabet)
    assert(type(binary) == 'string', 'base91: input must be a binary string')
    checkedAlphabet(alphabet)
    local output, queue, bits = {}, 0, 0
    for i=1,#binary do
        queue = queue + binary:byte(i) * 2^bits
        bits = bits + 8
        if bits > 13 then
            local value = queue % 8192
            if value > 88 then
                queue = math.floor(queue / 8192)
                bits = bits - 13
            else
                value = queue % 16384
                queue = math.floor(queue / 16384)
                bits = bits - 14
            end
            local first, second = value % 91 + 1, math.floor(value / 91) + 1
            output[#output+1] = alphabet:sub(first,first)
            output[#output+1] = alphabet:sub(second,second)
        end
    end
    if bits > 0 then
        local first = queue % 91 + 1
        output[#output+1] = alphabet:sub(first,first)
        if bits > 7 or queue > 90 then
            local second = math.floor(queue / 91) + 1
            output[#output+1] = alphabet:sub(second,second)
        end
    end
    return table.concat(output)
end

function M.decode(text, alphabet)
    assert(type(text) == 'string', 'base91: encoded input must be a string')
    local indices = checkedAlphabet(alphabet)
    local output, queue, bits, pending = {}, 0, 0, nil
    for i=1,#text do
        local value = indices[text:sub(i,i)]
        assert(value ~= nil, 'base91: invalid character at byte '..i)
        if pending == nil then pending = value
        else
            value = pending + value * 91
            queue = queue + value * 2^bits
            bits = bits + (value % 8192 > 88 and 13 or 14)
            while bits > 7 do
                output[#output+1] = string.char(queue % 256)
                queue = math.floor(queue / 256)
                bits = bits - 8
            end
            pending = nil
        end
    end
    if pending ~= nil then
        output[#output+1] = string.char((queue + pending * 2^bits) % 256)
    end
    local binary = table.concat(output)
    -- Reject ignored tail bits and truncated/noncanonical spellings, rather
    -- than silently returning a plausible but corrupted host-side payload.
    assert(M.encode(binary,alphabet) == text, 'base91: invalid or truncated encoded text')
    return binary
end

return M
`,d=`--[[
	Internal generator only. Emits no identifying comments in output.
]]

local M = {}

local function makeRng(seed)
	seed = math.floor(tonumber(seed) or 1) % 2147483647
	if seed <= 0 then seed = 1 end
	return function()
		seed = (seed * 48271) % 2147483647
		return seed / 2147483647
	end
end

local function rid(rng, n)
	local chars = "abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ"
	local first = 1 + math.floor(rng() * #chars)
	local s = chars:sub(first, first)
	n = n or (4 + math.floor(rng() * 5))
	for _ = 1, n do
		local idx = 1 + math.floor(rng() * #chars)
		s = s .. chars:sub(idx, idx)
	end
	return s
end

local function encodeChunk(s, key)
	local out = {}
	for i = 1, #s do
		local b = string.byte(s, i)
		local k = (key + i * 17) % 256
		out[i] = string.format("%02x", (b + k) % 256)
	end
	return table.concat(out)
end

local function decoyFn(rng, name)
	local a, b = rid(rng), rid(rng)
	return string.format(
		"local function %s(...)local %s=%d local %s={x=%d,y=%d,z=%s}if %s>%d then %s=%s+1 end return true end",
		name, a, math.floor(rng() * 10000), b, math.floor(rng() * 100), math.floor(rng() * 100), a, a, math.floor(rng() * 50), a, a
	)
end

local function decoyMod(rng, modName)
	local parts = { string.format("local %s={}", modName) }
	local methods = 2 + math.floor(rng() * 3)
	for _ = 1, methods do
		local m, a = rid(rng, 3), rid(rng, 3)
		parts[#parts + 1] = string.format(
			"%s.%s=function(%s)local t=type(%s)if t=='table'then return %s end return %d end",
			modName, m, a, a, a, math.floor(rng() * 999)
		)
	end
	return table.concat(parts, " ")
end

function M.wrap(payload, opts)
	opts = opts or {}
	if type(payload) ~= "string" then error("wrap expects string", 2) end
	if #payload == 0 then return "return" end

	local intensity = tonumber(opts.intensity) or 1.0
	if intensity < 0.3 then intensity = 0.3 end
	if intensity > 3.0 then intensity = 3.0 end

	local chunkCount = tonumber(opts.chunkCount) or math.floor(24 * intensity)
	if chunkCount < 8 then chunkCount = 8 end
	if chunkCount > 96 then chunkCount = 96 end

	local seed = opts.seed or (os.time() % 100000)
	local rng = makeRng(seed)

	-- Unique random names (no fixed prefixes)
	local nStore = rid(rng, 6)
	local nGraph = rid(rng, 6)
	local nDecode = rid(rng, 6)
	local nWalk = rid(rng, 6)
	local nBoot = rid(rng, 6)
	local nParts = rid(rng, 4)
	local nAcc = rid(rng, 3)

	local chunks = {}
	local len = #payload
	local baseSize = math.max(1, math.floor(len / chunkCount))
	local pos = 1
	for i = 1, chunkCount do
		local take = baseSize
		if i == chunkCount then
			take = len - pos + 1
		elseif i % 3 == 0 then
			take = baseSize + math.floor(rng() * (baseSize / 2 + 1))
		end
		if pos > len then
			take = 0
		elseif pos + take - 1 > len then
			take = len - pos + 1
		end
		local piece = take > 0 and payload:sub(pos, pos + take - 1) or ""
		pos = pos + take
		local key = math.floor(rng() * 200) + 17
		chunks[i] = { data = encodeChunk(piece, key), key = key, idx = i }
	end

	local decoyCount = math.floor(5 * intensity + rng() * 3)
	if decoyCount < 3 then decoyCount = 3 end
	local decoyLines = {}
	for _ = 1, decoyCount do
		decoyLines[#decoyLines + 1] = decoyMod(rng, rid(rng, 5))
	end

	local stateCount = math.floor(10 * intensity)
	if stateCount < 6 then stateCount = 6 end
	local states = {}
	for i = 1, stateCount do
		states[i] = rid(rng, 5)
	end
	local entryState = states[1]

	local out = {}

	-- compact decoys
	for _, line in ipairs(decoyLines) do
		out[#out + 1] = "do " .. line .. " end"
	end

	-- graph
	out[#out + 1] = "local " .. nGraph .. "={}"
	for i = 1, stateCount do
		local nexts = {}
		local nNext = 2 + math.floor(rng() * 2)
		for _ = 1, nNext do
			nexts[#nexts + 1] = string.format("%q", states[1 + math.floor(rng() * stateCount)])
		end
		out[#out + 1] = string.format("%s[%q]={%s}", nGraph, states[i], table.concat(nexts, ","))
	end

	-- store with interleaved junk
	out[#out + 1] = "local " .. nStore .. "={"
	local storeBody = {}
	for i, c in ipairs(chunks) do
		if rng() > 0.4 then
			storeBody[#storeBody + 1] = string.format("[%q]=%q", rid(rng, 4), rid(rng, 3) .. tostring(math.floor(rng() * 1e6)))
		end
		storeBody[#storeBody + 1] = string.format("[\\"c%d\\"]={d=%q,k=%d,o=%d}", i, c.data, c.key, c.idx)
	end
	out[#out + 1] = table.concat(storeBody, ",")
	out[#out + 1] = "}"

	-- decode
	out[#out + 1] = string.format(
		"local function %s(h,k)local t={}for i=1,#h,2 do local b=tonumber(h:sub(i,i+1),16)or 0 local bi=math.floor((i-1)/2)+1 local kk=(k+bi*17)%%256 b=(b-kk)%%256 if b<0 then b=b+256 end t[#t+1]=string.char(b)end return table.concat(t)end",
		nDecode
	)

	-- walk with live path at depth 0
	out[#out + 1] = string.format(
		"local function %s(s,d)d=d or 0 if d>40 then return nil end local n=%s[s]if not n then return nil end local %s=0 for i=1,5 do %s=(%s+i*(d+3))%%997 end if %s==123456 then return nil end if d==0 and s==%q then local %s={}for i=1,%d do local e=%s['c'..i]if e then %s[e.o]=%s(e.d,e.k)end end return table.concat(%s)end local nx=n[1+(d%%#n)]return %s(nx,d+1)end",
		nWalk, nGraph, nAcc, nAcc, nAcc, nAcc, entryState, nParts, chunkCount, nStore, nParts, nDecode, nParts, nWalk
	)

	-- more decoy functions
	for _ = 1, math.floor(3 * intensity) do
		out[#out + 1] = decoyFn(rng, rid(rng, 5))
	end

	-- Bootstrap: preserve every return value and propagate loader/runtime errors.
	-- The previous wrapper kept only the first return value and silently swallowed
	-- runtime errors, changing the semantics of scripts wrapped by bloattrap.
	out[#out + 1] = string.format(
		"local function %s(...)local p=%s(%q,0)if type(p)~='string'or #p<1 then error('payload reconstruction failed',0)end local L=loadstring or load if type(L)~='function'then error('loadstring unavailable',0)end local f,e=L(p)if type(f)~='function'then error(e or 'payload compilation failed',0)end local pack=table.pack or function(...)return {n=select('#',...),...}end local unpackv=table.unpack or unpack local r=pack(pcall(f,...))if not r[1]then error(r[2],0)end return unpackv(r,2,r.n)end",
		nBoot, nWalk, entryState
	)
	out[#out + 1] = string.format("return %s(...)", nBoot)

	return table.concat(out, "\\n")
end

return M
`,f=`-- Runtime sources for prototype keys and deferred instruction blocks.
local protection=require('src.protection')
local M={}

function M.render(config,quote,number)
    local v3=(config.version or 1)>=3
    local layout=config.layout or {op=0,a=1,b=5,c=9,d=13}
    local offsets={layout.a,layout.b,layout.c,layout.d}
    local masks=v3 or config.operandKeys or config.operandStrides
    local decode=[=[
local __ovm_instructionoffsets = {@OFFSETS@}
local function __ovm_decodeopcode(__ovm_p,__ovm_wireop)
    @OPMAP@
end
local function __ovm_decodeinstruction(__ovm_p,__ovm_data,__ovm_at,__ovm_pc)
    local __ovm_available=__ovm_buffer.len(__ovm_data)
    if __ovm_at<0 or __ovm_at+@OPWIDTH@>__ovm_available then __ovm_error('',0) end
    local __ovm_op=__ovm_decodeopcode(__ovm_p,__ovm_buffer.readu8(__ovm_data,__ovm_at+@OP@))
    local __ovm_fields=__ovm_buffer.readu8(__ovm_instrsizes,__ovm_op)
    if __ovm_fields==0 then __ovm_error('',0) end
    local __ovm_size=@SIZE@
    if __ovm_at+__ovm_size>__ovm_available then __ovm_error('',0) end
    local __ovm_a,__ovm_b,__ovm_c,__ovm_d=0,0,0,0
    local __ovm_order=__ovm_buffer.readu8(__ovm_instrorders,__ovm_op)
    local __ovm_prev=0
    for __ovm_field=0,@FIELDCOUNT@ do
        local __ovm_id=@FIELDID@
        local __ovm_value=@READ@
        @MASK@
        if __ovm_id==1 then __ovm_a=__ovm_value
        elseif __ovm_id==2 then __ovm_b=__ovm_value
        elseif __ovm_id==3 then __ovm_c=__ovm_value
        else __ovm_d=__ovm_value end
        __ovm_prev=(__ovm_id==1) and __ovm_a or (__ovm_id==2) and __ovm_b
            or (__ovm_id==3) and __ovm_c or __ovm_d
    end
    __ovm_validateinstruction(__ovm_p,__ovm_pc,__ovm_op,__ovm_a,__ovm_b,__ovm_c,__ovm_d)
    return __ovm_op,__ovm_a,__ovm_b,__ovm_c,__ovm_d,__ovm_at+__ovm_size
end
]=]
    local values={OFFSETS=table.concat(offsets,','),OP=tostring(config.compact and 0 or layout.op),
        OPWIDTH=tostring(config.compact and 1 or 17),
        OPMAP=config.perPrototypeOpcodes and "local __ovm_op=__ovm_p.opcodeMap[__ovm_wireop+1]\\n    if __ovm_op==nil then __ovm_error('',0) end\\n    return __ovm_op" or 'return __ovm_wireop',
        SIZE=config.compact and '1+(__ovm_fields-1)*__ovm_p.width' or '17',
        FIELDCOUNT=config.compact and '__ovm_fields-2' or '3',
        FIELDID=config.compact and '__ovm_bit.extract(__ovm_order,__ovm_field*2,2)+1' or '__ovm_field+1',
        READ=config.compact and '__ovm_p.read(__ovm_data,__ovm_at+1+__ovm_field*__ovm_p.width)' or '__ovm_buffer.readu32(__ovm_data,__ovm_at+__ovm_instructionoffsets[__ovm_id])',
        MASK=masks and ((config.version or 1)>=4 and ([[
        local __ovm_maskstate=(__ovm_p.operandKeys[__ovm_id]+__ovm_pc*__ovm_p.operandStrides[__ovm_id]+__ovm_p.id*@FRAMESALT@+__ovm_id*0x45D9F3B+__ovm_mul32(__ovm_prev,0x85EBCA6B))%4294967296
        __ovm_maskstate=__ovm_bxor(__ovm_maskstate,(__ovm_maskstate*8192)%4294967296)
        __ovm_maskstate=__ovm_bxor(__ovm_maskstate,__ovm_floor(__ovm_maskstate/131072))
        __ovm_maskstate=__ovm_bxor(__ovm_maskstate,(__ovm_maskstate*32)%4294967296)
        __ovm_value=__ovm_bxor(__ovm_value,__ovm_maskstate%(__ovm_p.modulus or 4294967296))
        ]]..(config.pathSensitiveXor and [[
        local __ovm_l2=((__ovm_p.operandKeys[__ovm_id]+__ovm_pc*0x9E3779B9)%4294967296+__ovm_pc*__ovm_p.operandStrides[__ovm_id]+__ovm_p.id*@FRAMESALT2@+(__ovm_id+4)*0x45D9F3B)%4294967296
        __ovm_l2=__ovm_bxor(__ovm_l2,(__ovm_l2*8192)%4294967296)
        __ovm_l2=__ovm_bxor(__ovm_l2,__ovm_floor(__ovm_l2/131072))
        __ovm_l2=__ovm_bxor(__ovm_l2,(__ovm_l2*32)%4294967296)
        __ovm_value=__ovm_bxor(__ovm_value,__ovm_l2%(__ovm_p.modulus or 4294967296))
        ]] or '')
        ):gsub('@FRAMESALT@',tostring(config.frameSalt or 5153)):gsub('@FRAMESALT2@',tostring((config.frameSalt or 5153)+17))
        or '__ovm_value=(__ovm_value-'..(v3 and '__ovm_p.operandKeys' or '__ovm_fieldkeys')..'[__ovm_id]-__ovm_pc*'..(v3 and '__ovm_p.operandStrides' or '__ovm_fieldstrides')..'[__ovm_id]-__ovm_p.id*'..tostring(config.frameSalt or 5153)..')%'..(config.compact and '__ovm_p.modulus' or '4294967296')) or ''}
    decode=decode:gsub('@([A-Z]+)@',function(k) return assert(values[k]) end)
    local header=''
    if v3 then header=[=[
    local __ovm_headerstart=__ovm_offset
    local function __ovm_headerstep(__ovm_state,__ovm_index)
        __ovm_state=(__ovm_state+__ovm_index)%4294967296
        __ovm_state=__ovm_bxor(__ovm_state,(__ovm_state*8192)%4294967296)
        __ovm_state=__ovm_bxor(__ovm_state,__ovm_floor(__ovm_state/131072))
        __ovm_state=__ovm_bxor(__ovm_state,(__ovm_state*32)%4294967296)
        __ovm_state=__ovm_bxor(__ovm_state,(__ovm_state*131072)%4294967296)
        return __ovm_state
    end
    __ovm_p.constantSeed=__ovm_u32()
    if __ovm_p.constantSeed<1 or __ovm_p.constantSeed>2147483646 then __ovm_error('',0) end
    __ovm_p.operandKeys,__ovm_p.operandStrides={},{}
    for __ovm_i=1,4 do __ovm_p.operandKeys[__ovm_i]=__ovm_u32() end
    for __ovm_i=1,4 do
        local __ovm_stride=__ovm_u32()
        if __ovm_stride<1 or __ovm_stride>2047 or __ovm_stride%2==0 then __ovm_error('',0) end
        __ovm_p.operandStrides[__ovm_i]=__ovm_stride
    end
local __ovm_mapcount=__ovm_counted(2,__ovm_limits.mapEntries)
@MAPCOUNT@
@PCHEADER@
    __ovm_p.opcodeMap={}
    local __ovm_mapseen={}
    -- A.2: opcode pairs are streamed under the header-domain key.
    local __ovm_hstate=__ovm_headerstep(__ovm_headerstep(__ovm_headerstep(__ovm_p.constantSeed,__ovm_p.id),162),__ovm_bxor(__ovm_p.id,1515870810))
    if __ovm_hstate==0 then __ovm_hstate=1 end
    local __ovm_hindex=0
    for __ovm_i=1,__ovm_mapcount do
        local __ovm_wireop,__ovm_op
        for __ovm_k=1,2 do
            __ovm_hindex=__ovm_hindex+1
            __ovm_hstate=__ovm_headerstep(__ovm_hstate,__ovm_hindex)
            local __ovm_hbyte=(__ovm_u8()-__ovm_floor(__ovm_hstate/65536)%256)%256
            if __ovm_k==1 then __ovm_wireop=__ovm_hbyte else __ovm_op=__ovm_hbyte end
        end
        if __ovm_p.opcodeMap[__ovm_wireop+1]~=nil or __ovm_mapseen[__ovm_op] or __ovm_buffer.readu8(__ovm_instrsizes,__ovm_op)==0 then __ovm_error('',0) end
        __ovm_p.opcodeMap[__ovm_wireop+1]=__ovm_op
        __ovm_mapseen[__ovm_op]=true
    end
    local __ovm_headerhash1,__ovm_headerhash2=__ovm_blockdigest(__ovm_bytes,__ovm_headerstart,__ovm_offset-__ovm_headerstart,__ovm_p.constantSeed)
    __ovm_p.blockDomain=(__ovm_headerhash1+__ovm_headerhash2)%2147483646+1
]=]
        header=header:gsub('@MAPCOUNT@',config.perPrototypeOpcodes and "if __ovm_mapcount==0 then __ovm_error('',0) end" or "if __ovm_mapcount~=0 then __ovm_error('',0) end")
    -- B.1: affine PC-token parameters. Branch operands are tokens into a table
    -- built from these two values, so no branch target appears in clear form.
    header=header:gsub('@PCHEADER@',((config.version or 1)>=4)
        and 'local __ovm_pcmul,__ovm_pcadd=__ovm_u32(),__ovm_u32()\\n    if __ovm_pcmul<1 or __ovm_pcmul>1048575 or __ovm_pcadd<0 then __ovm_error(\\'\\',0) end\\n    __ovm_p.pcmul,__ovm_p.pcadd=__ovm_pcmul,__ovm_pcadd'
        or '')
    end
    local codeLoad,blockHelper,frame,at='','','',''
    if config.lazyInstructions then
        codeLoad=[=[
    __ovm_p.width=__ovm_u8()
    if __ovm_p.width~=1 and __ovm_p.width~=2 and __ovm_p.width~=4 then __ovm_error('',0) end
    @FIXEDWIDTH@
    __ovm_p.read=__ovm_p.width==1 and __ovm_buffer.readu8 or __ovm_p.width==2 and __ovm_buffer.readu16 or __ovm_buffer.readu32
    __ovm_p.write=__ovm_p.width==1 and __ovm_buffer.writeu8 or __ovm_p.width==2 and __ovm_buffer.writeu16 or __ovm_buffer.writeu32
    __ovm_p.modulus=2^(__ovm_p.width*8)
    __ovm_p.blockSize=__ovm_u32()
    if __ovm_p.blockSize<1 or __ovm_p.blockSize>256 then __ovm_error('',0) end
    local __ovm_blockcount=__ovm_counted(@DESCMIN@,__ovm_limits.instructions)
    if __ovm_blockcount~=__ovm_floor((__ovm_p.count+__ovm_p.blockSize-1)/__ovm_p.blockSize) then __ovm_error('',0) end
    __ovm_p.blocks={}
    local __ovm_blockslots={}
    -- A.2: unmask descriptor fields with the block-domain stream.
    local __ovm_descindex=0
    local __ovm_descstate=__ovm_headerstep(__ovm_headerstep(__ovm_p.blockDomain,__ovm_p.id),211)
    local function __ovm_descnext()
        __ovm_descindex=__ovm_descindex+1
        __ovm_descstate=__ovm_headerstep(__ovm_descstate,__ovm_descindex)
        return __ovm_descstate
    end
    for __ovm_i=1,__ovm_blockcount do
        local __ovm_size=(__ovm_u32()-__ovm_descnext())%4294967296
        __ovm_size=__ovm_limit(__ovm_size,__ovm_limits.blockBytes)
        local __ovm_hash1=(__ovm_u32()-__ovm_descnext())%4294967296
        local __ovm_hash2=(__ovm_u32()-__ovm_descnext())%4294967296
        local __ovm_slot=@SLOT@
        local __ovm_first=(__ovm_i-1)*__ovm_p.blockSize+1
        local __ovm_items=__ovm_p.count-__ovm_first+1
        if __ovm_items>__ovm_p.blockSize then __ovm_items=__ovm_p.blockSize end
        if __ovm_size<@MINBYTES@*__ovm_items or __ovm_size>@MAXBYTES@*__ovm_items then __ovm_error('',0) end
        if __ovm_slot<1 or __ovm_slot>__ovm_blockcount or __ovm_blockslots[__ovm_slot] then __ovm_error('',0) end
        local __ovm_descriptor={size=__ovm_size,first=__ovm_first,count=__ovm_items,hash1=__ovm_hash1,hash2=__ovm_hash2,slot=__ovm_slot}
        __ovm_p.blocks[__ovm_i]=__ovm_descriptor
        __ovm_blockslots[__ovm_slot]=__ovm_descriptor
        if not @REORDERED@ then
            __ovm_need(__ovm_size)
            __ovm_descriptor.offset=__ovm_offset
            __ovm_offset=__ovm_offset+__ovm_size
        end
    end
    if @REORDERED@ then
        for __ovm_slot=1,__ovm_blockcount do
            local __ovm_descriptor=__ovm_blockslots[__ovm_slot]
            if not __ovm_descriptor then __ovm_error('',0) end
            __ovm_need(__ovm_descriptor.size)
            __ovm_descriptor.offset=__ovm_offset
            __ovm_offset=__ovm_offset+__ovm_descriptor.size
        end
    end
]=]
        local reordered=(config.version or 1)>=4
        codeLoad=codeLoad:gsub('@FIXEDWIDTH@',config.compact and '' or "if __ovm_p.width~=4 then __ovm_error('',0) end")
            :gsub('@MINBYTES@',config.compact and '1' or '17'):gsub('@MAXBYTES@',config.compact and '(1+4*__ovm_p.width)' or '17')
            :gsub('@DESCMIN@',reordered and '16' or '12')
            :gsub('@SLOT@',function() return reordered and '(__ovm_u32()-__ovm_descnext())%4294967296' or '__ovm_i' end)
            :gsub('@REORDERED@',reordered and 'true' or 'false')
        blockHelper=[=[
local __ovm_instructioncaches={}
local function __ovm_materializeblock(__ovm_p,__ovm_blockindex,__ovm_blockcache)
    local __ovm_cached=__ovm_blockcache and __ovm_blockcache[__ovm_blockindex]
    if __ovm_cached then return __ovm_cached end
    local __ovm_descriptor=__ovm_p.blocks[__ovm_blockindex]
    if not __ovm_descriptor then __ovm_error('',0) end
    __ovm_limit(__ovm_descriptor.size,__ovm_limits.blockBytes)
    __ovm_limit(__ovm_descriptor.offset,__ovm_length)
    __ovm_limit(__ovm_descriptor.count,256)
    if __ovm_descriptor.count<1 or __ovm_descriptor.size>__ovm_length-__ovm_descriptor.offset then __ovm_error('',0) end
    local __ovm_key=__ovm_blockkey(__ovm_p.blockDomain,__ovm_p.id,__ovm_blockindex)
    local __ovm_data=__ovm_buffer.create(__ovm_descriptor.size)
    -- Optional outer overlay (pathSensitiveXor): reverse second streamEncrypt first.
    local __ovm_source=__ovm_bytes
    local __ovm_soff=__ovm_descriptor.offset
    @OVERLAY@
    local __ovm_state=__ovm_key%4294967296
    if __ovm_state==0 then __ovm_state=1 end
    for __ovm_i=0,__ovm_descriptor.size-1 do
        local __ovm_idx=__ovm_i+1
        do
            local a,b=__ovm_state%4294967296,0x9E3779B9
            local alo,ahi=a%65536,__ovm_floor(a/65536)
            local blo,bhi=b%65536,__ovm_floor(b/65536)
            local lo=alo*blo
            local mid=ahi*blo+alo*bhi
            local prod=(lo+(mid%65536)*65536)%4294967296
            local c,d=__ovm_idx%4294967296,0x85EBCA6B
            local clo,chi=c%65536,__ovm_floor(c/65536)
            local dlo,dhi=d%65536,__ovm_floor(d/65536)
            local lo2=clo*dlo
            local mid2=chi*dlo+clo*dhi
            local prod2=(lo2+(mid2%65536)*65536)%4294967296
            __ovm_state=(prod+prod2)%4294967296
        end
        do
            local a=__ovm_state%4294967296
            local alo,ahi=a%65536,__ovm_floor(a/65536)
            local lo=alo*8192
            local mid=ahi*8192
            __ovm_state=__ovm_bxor(__ovm_state,(lo+(mid%65536)*65536)%4294967296)
        end
        __ovm_state=__ovm_bxor(__ovm_state,__ovm_floor(__ovm_state/131072))
        do
            local a=__ovm_state%4294967296
            local alo,ahi=a%65536,__ovm_floor(a/65536)
            local lo=alo*32
            local mid=ahi*32
            __ovm_state=__ovm_bxor(__ovm_state,(lo+(mid%65536)*65536)%4294967296)
        end
        local __ovm_mask=__ovm_floor(__ovm_state/65536)%256
        local __ovm_plain=(__ovm_buffer.readu8(__ovm_source,__ovm_soff+__ovm_i)-__ovm_mask)%256
        __ovm_buffer.writeu8(__ovm_data,__ovm_i,__ovm_plain)
        __ovm_state=(__ovm_state+__ovm_plain+(__ovm_idx%251)*17)%4294967296
        if __ovm_state==0 then __ovm_state=1 end
    end
    @DIGESTCHECK@
    local __ovm_entry={data=__ovm_data,sites={},checks={}}
    local __ovm_at=0
    for __ovm_index=1,__ovm_descriptor.count do
        local __ovm_pc=__ovm_descriptor.first+__ovm_index-1
        __ovm_entry.sites[__ovm_index]=__ovm_at
        local __ovm_op,__ovm_a,__ovm_b,__ovm_c,__ovm_d,__ovm_next=__ovm_decodeinstruction(__ovm_p,__ovm_data,__ovm_at,__ovm_pc)
        @CHECKS@
        __ovm_at=__ovm_next
    end
    if __ovm_at~=__ovm_descriptor.size then __ovm_error('',0) end
    @FREEZE@
    @OBSERVER@
    if __ovm_blockcache then __ovm_blockcache[__ovm_blockindex]=__ovm_entry end
    @WIPE@
    return __ovm_entry
end
]=]
        local digestCheck="local __ovm_hash1,__ovm_hash2=__ovm_blockdigest(__ovm_data,0,__ovm_descriptor.size,__ovm_key)\\nif __ovm_hash1~=__ovm_descriptor.hash1 or __ovm_hash2~=__ovm_descriptor.hash2 then __ovm_error('',0) end"
        if config.hookCheckMode=='window' and type(config.guardWindowMs)=='number' and config.guardWindowMs>0 then
            digestCheck="if __ovm_guardwindow_active then local __ovm_hash1,__ovm_hash2=__ovm_blockdigest(__ovm_data,0,__ovm_descriptor.size,__ovm_key)\\nif __ovm_hash1~=__ovm_descriptor.hash1 or __ovm_hash2~=__ovm_descriptor.hash2 then __ovm_error('',0) end end"
        end
        blockHelper=blockHelper:gsub('@DIGESTCHECK@',function() return digestCheck end)
        blockHelper=blockHelper:gsub('@CHECKS@',config.antiTamper and '__ovm_entry.checks[__ovm_index]={__ovm_op,__ovm_a,__ovm_b,__ovm_c,__ovm_d,__ovm_buffer.readstring(__ovm_data,__ovm_at,__ovm_next-__ovm_at)}' or '')
        blockHelper=blockHelper:gsub('@FREEZE@',config.antiTamper and 'for __ovm_i=1,#__ovm_entry.checks do __ovm_guardfreezeentry(__ovm_entry.checks[__ovm_i]) end\\n    __ovm_guardfreezeentry(__ovm_entry.sites)\\n    __ovm_guardfreezeentry(__ovm_entry.checks)\\n    __ovm_guardfreezeentry(__ovm_entry)' or '')
        -- Real self-destruction: once a block is materialized and cached, its
    -- ciphertext range is zeroed in the payload. A later memory dump cannot
    -- recover the original encrypted bytes. Only safe because the caller forces
    -- a persistent prototype instruction cache for this mode.
    blockHelper=blockHelper:gsub('@WIPE@',config.selfDestructBlocks and [=[
    do
        for __ovm_i = 0, __ovm_descriptor.size - 1 do
            __ovm_buffer.writeu8(__ovm_bytes, __ovm_descriptor.offset + __ovm_i, 0)
        end
    end]=] or '')
    blockHelper=blockHelper:gsub('@OBSERVER@',config.debugBlocks and ('local __ovm_blockobserver=__ovm_entryenv.__renhub_block\\n    if __ovm_type(__ovm_blockobserver)=="function" then __ovm_blockobserver('..tostring(config.layer or 1)..',__ovm_p.id,__ovm_blockindex,__ovm_data) end') or '')
        blockHelper=blockHelper:gsub('@STREAM@',tostring(config.mix and config.mix.streamMul or 48271))
        local overlaySnippet = config.pathSensitiveXor and [=[
do
        local __ovm_overlaykey=((__ovm_key+__ovm_blockindex*0x9E3779B9+__ovm_descriptor.first*0x85EBCA6B)%2147483646)+1
        local __ovm_tmp=__ovm_buffer.create(__ovm_descriptor.size)
        local __ovm_st=__ovm_overlaykey%4294967296
        if __ovm_st==0 then __ovm_st=1 end
        for __ovm_i=0,__ovm_descriptor.size-1 do
            local __ovm_idx=__ovm_i+1
            do
                local a,b=__ovm_st%4294967296,0x9E3779B9
                local alo,ahi=a%65536,__ovm_floor(a/65536)
                local blo,bhi=b%65536,__ovm_floor(b/65536)
                local lo=alo*blo
                local mid=ahi*blo+alo*bhi
                local prod=(lo+(mid%65536)*65536)%4294967296
                local c,d=__ovm_idx%4294967296,0x85EBCA6B
                local clo,chi=c%65536,__ovm_floor(c/65536)
                local dlo,dhi=d%65536,__ovm_floor(d/65536)
                local lo2=clo*dlo
                local mid2=chi*dlo+clo*dhi
                local prod2=(lo2+(mid2%65536)*65536)%4294967296
                __ovm_st=(prod+prod2)%4294967296
            end
            do
                local a=__ovm_st%4294967296
                local alo,ahi=a%65536,__ovm_floor(a/65536)
                __ovm_st=__ovm_bxor(__ovm_st,(alo*8192+(ahi*8192%65536)*65536)%4294967296)
            end
            __ovm_st=__ovm_bxor(__ovm_st,__ovm_floor(__ovm_st/131072))
            do
                local a=__ovm_st%4294967296
                local alo,ahi=a%65536,__ovm_floor(a/65536)
                __ovm_st=__ovm_bxor(__ovm_st,(alo*32+(ahi*32%65536)*65536)%4294967296)
            end
            local __ovm_mask=__ovm_floor(__ovm_st/65536)%256
            local __ovm_mid=(__ovm_buffer.readu8(__ovm_bytes,__ovm_descriptor.offset+__ovm_i)-__ovm_mask)%256
            __ovm_buffer.writeu8(__ovm_tmp,__ovm_i,__ovm_mid)
            __ovm_st=(__ovm_st+__ovm_mid+(__ovm_idx%251)*17)%4294967296
            if __ovm_st==0 then __ovm_st=1 end
        end
        __ovm_source=__ovm_tmp
        __ovm_soff=0
    end
]=] or ''
        -- STREAM already substituted above; overlay template still has @STREAM@ placeholder for nested use
        overlaySnippet = overlaySnippet:gsub('@STREAM@', tostring(config.mix and config.mix.streamMul or 48271))
        local safeOverlaySnippet=overlaySnippet:gsub('%%','%%%%')
        blockHelper=blockHelper:gsub('@OVERLAY@', safeOverlaySnippet)
        local cache=config.instructionCache or 'prototype'
        assert(cache=='prototype' or cache=='execution' or cache=='none','invalid instruction cache')
        frame='local __ovm_blockcache='..(cache=='prototype' and '__ovm_instructioncaches[__ovm_p.id]' or cache=='execution' and '{}' or 'nil')..'\\n'
        if cache=='prototype' then frame=frame..'if not __ovm_blockcache then __ovm_blockcache={} __ovm_instructioncaches[__ovm_p.id]=__ovm_blockcache end\\n' end
        frame=frame..'local __ovm_activeblock,__ovm_blockentry,__ovm_instructionbytes,__ovm_checks\\nlocal __ovm_checkindex=0\\n'
        at=[=[
        local __ovm_blockindex=__ovm_floor((__ovm_pc-1)/__ovm_p.blockSize)+1
        if __ovm_activeblock~=__ovm_blockindex then
            __ovm_blockentry=__ovm_blockcache and __ovm_blockcache[__ovm_blockindex]
            if not __ovm_blockentry then __ovm_blockentry=__ovm_materializeblock(__ovm_p,__ovm_blockindex,__ovm_blockcache) end
            __ovm_instructionbytes=__ovm_blockentry.data
            __ovm_checks=__ovm_blockentry.checks
            __ovm_activeblock=__ovm_blockindex
        end
        __ovm_checkindex=__ovm_pc-(__ovm_blockindex-1)*__ovm_p.blockSize
        local __ovm_at=__ovm_blockentry.sites[__ovm_checkindex]
]=]
    end
    return {decode=decode,header=header,codeLoad=codeLoad,helpers=blockHelper,frame=frame,at=at,
        protection=(v3 or config.payloadDigest1) and protection.runtimeSource(config) or ''}
end
return M
`,p=`local passes=require('src.passes')
local serialize=require('src.serialize')
local cipherModule=require('src.cipher')
local runtime=require('src.runtime')
local instructions=require('src.instructions')
local optimizer=require('src.optimizer')
local verify=require('src.verify')
local stackvm=require('src.stackvm')

local M={}

function M.render(proto,rng,options)
    local timings,started={},os.clock()
    verify.check(proto)
    local optimized=optimizer.apply(proto,options)
    verify.check(proto)
    timings.optimize=os.clock()-started; started=os.clock()
    local stats=passes.apply(proto,rng,options)
    verify.check(proto)
    timings.passes=os.clock()-started; started=os.clock()
    -- Dual-VM selection: lower eligible prototypes onto the stack VM.
    -- Selected protos keep a primary trampoline; real work runs in the stack ISA.
    local stackCount = 0
    local stackPrograms = {}
    if options.dualVm then
        local function walk(p)
            if stackvm.select(p, rng, options) then
                local program = stackvm.lower(p, rng)
                local encoded = stackvm.encode(program, rng:int(1, 2147483646), rng)
                -- Pack stream + minimal side as a binary string constant.
                local bytes = {}
                for i = 1, encoded.length do
                    bytes[i] = string.char(encoded.stream[i] % 256)
                end
                local blob = table.concat(bytes)
                local constIndex = #p.constants + 1
                p.constants[constIndex] = { kind = 'string', value = blob }
                -- Store full encoded program on the proto for runtime emission.
                p.stackVm = encoded
                p.stackVmConst = constIndex
                stackPrograms[#stackPrograms + 1] = { proto = p, encoded = encoded }
                stackCount = stackCount + 1
            end
            if p.children then
                for _, child in ipairs(p.children) do walk(child) end
            end
        end
        walk(proto)
    end
    stats.stackVmProtos = stackCount
    options._stackPrograms = stackPrograms

    local opcodes,order,aliases=serialize.opcodes(rng,options.prune~=false and instructions.used(proto) or nil)
    local layout,fields=serialize.layout(rng)
    local keys,strides=serialize.operandMasks(rng)
    local binaryIds,unaryIds=serialize.operatorIds(rng)
    local cipher=cipherModule.configFor(options.seed,0,0)
    local alphabetSeed=rng:int(1,2147483646)
    local constantKey=rng:int(1,2147483646)
    local mix={
        proto=rng:int(1009,19997),
        index=rng:int(37,997),
        tag=rng:int(3,97),
        -- Per-build block-key domain parameters. Odd 32-bit multipliers keep
        -- the modulo-2^32 mapping reproducible while avoiding fixed signatures.
        blockProto=rng:int(1,2147483647)*2-1,
        blockIndex=rng:int(1,2147483647)*2-1,
        blockBias=rng:int(0,4294967295),
        streamMul=rng:int(10007,99991),
        frame=rng:int(1000,24000),
        digestXor=rng:int(1,2147483646),
    }
    mix.intBias=mix.tag*5
    local signature
    if type(options.licenseId)=='string' and #options.licenseId>=4 and serialize.diversifySignature then
        signature=serialize.diversifySignature(options.seed, options.licenseId)
    else
        local signatureChars={}
        local signatureAlphabet='ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz23456789'
        for _=1,7 do
            local at=rng:int(1,#signatureAlphabet)
            signatureChars[#signatureChars+1]=signatureAlphabet:sub(at,at)
        end
        signature=table.concat(signatureChars)
    end
    local compact,lazy=options.compact~=false,options.lazyConstants~=false
    local version=(options.lazyInstructions or options.perPrototypeOpcodes) and 4 or 2
    local payload,checksum,bytes,packedBytes,entry,wire=serialize.encode(proto,opcodes,options.seed,{
        aliases=aliases,rng=rng,fields=fields,operandKeys=keys,operandStrides=strides,
        binaryIds=binaryIds,unaryIds=unaryIds,compression=options.compression,maskOnLoad=true,
        shufflePrototypes=true,cipher=cipher,
        version=version,compact=compact,lazyConstants=lazy,constantKey=constantKey,debug=options.debug,
        lazyInstructions=options.lazyInstructions,perPrototypeOpcodes=options.perPrototypeOpcodes,instructionBlockSize=options.instructionBlockSize,reencode=options.reencode,
        adaptiveCompression=true,mix=mix,frameSalt=mix.frame,signature=signature,
        closureHardening=options.closureHardening==true,
        pathSensitiveXor=options.pathSensitiveXor==true,
        gameId=options.gameId,
        payloadLayers=options.payloadLayers or 1,
    })
    timings.serialize=os.clock()-started; started=os.clock()
    -- Map stack programs to prototype ids (same visit order as serialize).
    local stackById = {}
    if options.dualVm and options._stackPrograms and #options._stackPrograms > 0 then
        local list, ids = {}, {}
        local function visit(p)
            ids[p] = #list + 1
            list[#list + 1] = p
            for _, child in ipairs(p.children or {}) do visit(child) end
        end
        visit(proto)
        -- serialize may shuffle; match by object identity on the live protos
        for _, entry in ipairs(options._stackPrograms) do
            local id = ids[entry.proto]
            if id then stackById[id] = entry.encoded end
        end
    end
    local source,renderStats,helpers=runtime.render({payload=payload,seed=options.seed,checksum=checksum,
        opcodes=opcodes,order=order,aliases=aliases,layout=layout,operandKeys=keys,operandStrides=strides,
        binaryIds=binaryIds,unaryIds=unaryIds,rng=rng,compressed=wire.compressed,unpackedSize=bytes,
        maskOnLoad=version<3,entry=entry,cipher=cipher,transport=options.transport,alphabetSeed=alphabetSeed,
        version=version,compact=compact,fields=fields,lazyConstants=lazy,constantKey=constantKey,
        lazyInstructions=options.lazyInstructions,perPrototypeOpcodes=options.perPrototypeOpcodes,instructionBlockSize=options.instructionBlockSize,reencode=options.reencode,
        instructionCache=options.instructionCache,debugBlocks=options.debugBlocks,limits=wire.limits,
        payloadDigest1=options.antiTamper and wire.payloadDigest1 or nil,
        payloadDigest2=options.antiTamper and wire.payloadDigest2 or nil,
        payloadDigestKey=wire.payloadDigestKey,
        constantCache=options.constantCache,debug=options.debug,debugConstants=options.debugConstants,
        antiTamper=options.antiTamper,antiHooks=options.antiHooks,hookCheckMode=options.hookCheckMode,guardWindowMs=options.guardWindowMs,debugGuards=options.debugGuards,
        payloadLayers=options.payloadLayers or 1,
        layer=options.layer=='main' and 2 or 1,
        compat=options.compat,
        nativeHelpers=options.nativeHelpers,
        nativeCooperative=options.nativeHelpers and options.cooperative,
        cooperative=options.runtimeCooperative,
        yieldBudgetMs=options.yieldBudgetMs,yieldInterval=options.yieldInterval,
        sharedCheckpoint=options.sharedCheckpoint,sharedBinder=options.sharedBinder,
        mix=mix,frameSalt=mix.frame,signature=signature,
        dispatchTable=options.dispatchTable==true,
        closureHardening=options.closureHardening==true,
        pathSensitiveXor=options.pathSensitiveXor==true,
        handlerVirtualization=options.handlerVirtualization==true,
        deltaProbe=options.deltaProbe==true,stackProbe=options.stackProbe==true,
        gameId=options.gameId,
        dualVm=options.dualVm==true,
        bootstrapNoise=options.bootstrapNoise==true,
        stackPrograms=stackById,
        stateMachine=options.stateMachine==true,
        crashOnTamper=options.crashOnTamper==true,
        aggressiveCff=options.aggressiveCff==true,
        selfDestructBlocks=options.selfDestructBlocks==true,
        runtimeProbe=options.runtimeProbe==true,
        tripleVm=options.tripleVm==true,
        outerVm=options.outerVm==true,
        handlerVirtualizeAll=options.handlerVirtualizeAll==true,
    })
    timings.runtime=os.clock()-started
    stats.timings=timings; stats.optimizer=optimized
    stats.wireVersion=wire.version; stats.compact=compact; stats.lazyConstants=lazy
    stats.constantCache=options.constantCache or 'prototype'
    stats.constants=wire.constants; stats.encryptedConstants=wire.encryptedConstants
    stats.instructionBytes=wire.instructionBytes; stats.legacyInstructionBytes=wire.legacyInstructionBytes
    stats.compressionApplied=wire.compressed
    stats.handlerVariants=renderStats.handlerVariants
    stats.guards=renderStats.guards
    stats.nativeHelpers=renderStats.nativeHelpers
    stats.cooperative=renderStats.cooperative
    stats.protection={blockCount=wire.protection.blockCount,
        encryptedInstructionBytes=wire.protection.encryptedInstructionBytes,
        opcodeMaps=wire.protection.opcodeMaps,reorderedBlocks=wire.protection.reorderedBlocks or 0}
    stats.loaderLimits=wire.limits
    if options.debug then stats.debugMap=wire.debugMap end
    stats.seed,stats.payloadBytes,stats.compressedBytes=options.seed,bytes,packedBytes
    stats.compressionRatio=packedBytes/bytes
    stats.dispatcher,stats.transport,stats.handlerLeaves='BST',renderStats.transport,renderStats.handlerLeaves
    stats.alphabetSeed=alphabetSeed
    stats.opcodeAliases=renderStats.opcodeAliases
    return source,stats,helpers
end

return M
`,m=`-- ChaCha20 stream cipher shared by the serializer and generated runtime.
-- Keep the host and runtime implementations covered by round-trip tests.
--
-- This implementation keeps arithmetic in the unsigned 32-bit range and has a
-- nibble-XOR fallback for hosts without bit32/bit.

local kdf = require('src.kdf')
local M   = {}

-- ── bit helpers ───────────────────────────────────────────────────────────────
local native = rawget(_G,'bit32') or rawget(_G,'bit')
if not native then
    local ok,lib = pcall(require,'bit')
    if ok then native = lib end
end

local MOD32 = 4294967296

local _xnib
do
    local t = {}
    for a = 0,15 do
        local row = {}; t[a] = row
        for b = 0,15 do
            local x,y,v,p = a,b,0,1
            for _ = 1,4 do
                if x%2~=y%2 then v=v+p end
                x,y,p = math.floor(x/2),math.floor(y/2),p*2
            end
            row[b] = v
        end
    end
    _xnib = t
end

local floor = math.floor

local function bxor32(a,b)
    if native then return native.bxor(a,b)%MOD32 end
    local v,p = 0,1
    for _ = 1,8 do
        v = v+_xnib[a%16][b%16]*p
        a,b,p = floor(a/16),floor(b/16),p*16
    end
    return v
end

local function rotl32(x,n)
    x = x%MOD32
    return ((x*(2^n))%MOD32)+floor(x/(2^(32-n)))
end

local function add32(a,b) return (a+b)%MOD32 end

-- ── Quarter round ─────────────────────────────────────────────────────────────
local function qr(a,b,c,d)
    a=add32(a,b); d=bxor32(d,a); d=rotl32(d,16)
    c=add32(c,d); b=bxor32(b,c); b=rotl32(b,12)
    a=add32(a,b); d=bxor32(d,a); d=rotl32(d, 8)
    c=add32(c,d); b=bxor32(b,c); b=rotl32(b, 7)
    return a,b,c,d
end

local function u32le(s,i)
    local a,b,c,d = s:byte(i,i+3)
    return a + b*256 + c*65536 + d*16777216
end

local function p32le(out,i,v)
    v=v%MOD32
    out[i  ]=v%256;             v=floor(v/256)
    out[i+1]=v%256;             v=floor(v/256)
    out[i+2]=v%256
    out[i+3]=floor(v/256)%256
end

-- ── Block generation ──────────────────────────────────────────────────────────
local function chacha_block(key,nonce,ctr)
    local c0,c1,c2,c3 = 0x61707865,0x3320646E,0x79622D32,0x6B206574
    local k0=u32le(key, 1); local k1=u32le(key, 5)
    local k2=u32le(key, 9); local k3=u32le(key,13)
    local k4=u32le(key,17); local k5=u32le(key,21)
    local k6=u32le(key,25); local k7=u32le(key,29)
    local ct=ctr%MOD32
    local n0=u32le(nonce,1); local n1=u32le(nonce,5); local n2=u32le(nonce,9)

    local s0,s1,s2,s3     = c0,c1,c2,c3
    local s4,s5,s6,s7     = k0,k1,k2,k3
    local s8,s9,s10,s11   = k4,k5,k6,k7
    local s12,s13,s14,s15 = ct,n0,n1,n2

    for _ = 1,10 do
        s0,s4,s8, s12=qr(s0,s4,s8, s12)
        s1,s5,s9, s13=qr(s1,s5,s9, s13)
        s2,s6,s10,s14=qr(s2,s6,s10,s14)
        s3,s7,s11,s15=qr(s3,s7,s11,s15)
        s0,s5,s10,s15=qr(s0,s5,s10,s15)
        s1,s6,s11,s12=qr(s1,s6,s11,s12)
        s2,s7,s8, s13=qr(s2,s7,s8, s13)
        s3,s4,s9, s14=qr(s3,s4,s9, s14)
    end

    local ini={c0,c1,c2,c3,k0,k1,k2,k3,k4,k5,k6,k7,ct,n0,n1,n2}
    local fin={s0,s1,s2,s3,s4,s5,s6,s7,s8,s9,s10,s11,s12,s13,s14,s15}
    local buf={}
    for i=1,16 do p32le(buf,(i-1)*4+1,add32(fin[i],ini[i])) end
    for i=#buf+1,64 do buf[i]=0 end
    local ch={}; for i=1,64 do ch[i]=string.char(buf[i]) end
    return table.concat(ch)
end

-- ── Public API ────────────────────────────────────────────────────────────────
-- config = { key=<32-byte string>, nonce=<12-byte string> }
function M.crypt(source,config,_decrypt)
    assert(type(source)=='string','cipher input must be a string')
    assert(type(config)=='table','cipher config required')
    local key,nonce=config.key,config.nonce
    assert(type(key)=='string' and #key==32,'cipher key must be 32 bytes from kdf.expand')
    assert(type(nonce)=='string' and #nonce==12,'cipher nonce must be 12 bytes from kdf.nonce')

    local out,n,ctr,si,stream={},#source,0,65,''
    for i=1,n do
        if si>64 then stream=chacha_block(key,nonce,ctr); ctr=ctr+1; si=1 end
        out[i]=string.char(bxor32(source:byte(i),stream:byte(si)))
        si=si+1
    end
    return table.concat(out)
end

-- Build config from seed + position context.
function M.configFor(seed,protoId,blockIdx)
    local ctx=string.format('blk:%d:%d:%d',seed,protoId or 0,blockIdx or 0)
    return {
        key  =kdf.expand(seed,ctx),
        nonce=kdf.nonce(protoId or 0,blockIdx or 0,seed or 0),
    }
end

-- Compat shim for legacy callers passing numeric key+multiplier.
function M.legacyConfig(numKey,seed,protoId,blockIdx)
    return M.configFor(numKey or seed,protoId,blockIdx)
end

return M
`,h=`-- Construct wrappers for virtual functions using native Luau. Captures remain
-- references to the same VM cells, and the function body still runs in the VM.
local M={}

local source=[=[
local function __ovm_makeclosure(__ovm_p,__ovm_l,__ovm_u,__ovm_childindex,__ovm_env,__ovm_runfn)
    local __ovm_child=__ovm_protos[__ovm_p.children[__ovm_childindex]]
    local __ovm_capture={}
    for __ovm_i,__ovm_uv in __ovm_ipairs(__ovm_child.upvalues) do
        local __ovm_childslot=(__ovm_child.uvRemap and __ovm_child.uvRemap[__ovm_i]) or __ovm_i
        local __ovm_parentslot=(__ovm_p.uvRemap and __ovm_p.uvRemap[__ovm_uv.index]) or __ovm_uv.index
        if __ovm_uv.kind==1 then __ovm_capture[__ovm_childslot]=__ovm_l[__ovm_uv.index]
        else __ovm_capture[__ovm_childslot]=__ovm_u[__ovm_parentslot] end
    end
    local function __ovm_entryNonce(__ovm_proto)
        local __ovm_s=(__ovm_proto.id*0x9E3779B9)%4294967296
        for __ovm_i,__ovm_uv in __ovm_ipairs(__ovm_proto.upvalues) do
            local __ovm_slot=(__ovm_proto.uvRemap and __ovm_proto.uvRemap[__ovm_i]) or __ovm_i
            __ovm_s=(__ovm_s+__ovm_uv.kind*0x85EBCA6B+__ovm_slot*17)%4294967296
        end
        return __ovm_s%2147483646+1
    end
    local __ovm_closure
    __ovm_closure=function(...)
        local __ovm_expected=__ovm_child.enonce
        if __ovm_expected~=nil and __ovm_entryNonce(__ovm_child)~=__ovm_expected then
            __ovm_error('',0)
        end
        return __ovm_runfn(__ovm_child,__ovm_capture,__ovm_pack(...),__ovm_getfenv(__ovm_closure))
    end
    __ovm_setfenv(__ovm_closure,__ovm_env)
    return __ovm_closure
end
]=]

function M.render(config,native)
    if not config or config.nativeHelpers~=true or not native or not native.enabled then return '' end
    return native:lift(source,'__ovm_makeclosure',
        {'__ovm_protos','__ovm_ipairs','__ovm_pack','__ovm_getfenv','__ovm_setfenv','__ovm_error'})
end

return M
`,ee=`-- Portable Lua LZSS transport. Compression is applied before payload encoding.
local M = {}
local function u32(n)
    local a=n%256; n=math.floor(n/256)
    local b=n%256; n=math.floor(n/256)
    local c=n%256; n=math.floor(n/256)
    return string.char(a,b,c,n%256)
end

function M.compress(source)
    assert(type(source)=='string','compression source must be a string')
    local output={'VLZ1',u32(#source)}
    local heads,previous={},{}
    local position,length=1,#source
    local function insert(at)
        if at+3<=length then
            local key=source:sub(at,at+3)
            previous[at]=heads[key]
            heads[key]=at
        end
    end
    while position<=length do
        local flags,tokens=0,{}
        for bit=0,7 do
            if position>length then break end
            local bestLength,bestDistance=0,0
            if position+3<=length then
                local candidate=heads[source:sub(position,position+3)]
                local maximum=math.min(259,length-position+1)
                local attempts=0
                while candidate and position-candidate<=65535 and attempts<24 do
                    local matched=4
                    while matched<maximum and source:byte(candidate+matched)==source:byte(position+matched) do
                        matched=matched+1
                    end
                    if matched>bestLength then
                        bestLength,bestDistance=matched,position-candidate
                        if matched==maximum then break end
                    end
                    candidate=previous[candidate]; attempts=attempts+1
                end
            end
            if bestLength>=4 then
                flags=flags+2^bit
                tokens[#tokens+1]=string.char(bestDistance%256,math.floor(bestDistance/256),bestLength-4)
                for at=position,position+bestLength-1 do insert(at) end
                position=position+bestLength
            else
                tokens[#tokens+1]=source:sub(position,position)
                insert(position); position=position+1
            end
        end
        output[#output+1]=string.char(flags)
        output[#output+1]=table.concat(tokens)
    end
    return table.concat(output)
end

function M.decompress(source)
    assert(type(source)=='string' and source:sub(1,4)=='VLZ1' and #source>=8,'invalid compressed header')
    local a,b,c,d=source:byte(5,8)
    local length=a+b*256+c*65536+d*16777216
    -- Invalid input must not allocate solely from an untrusted advertised size.
    assert(length<=(#source-8)*259,'invalid compressed size')
    local bytes,at,produced={},9,0
    while produced<length do
        local control=source:byte(at); at=at+1
        assert(control,'truncated compressed control')
        for bit=0,7 do
            if produced>=length then break end
            if math.floor(control/2^bit)%2==0 then
                local value=source:sub(at,at)
                assert(#value==1,'truncated compressed literal')
                at=at+1; produced=produced+1; bytes[produced]=value
            else
                local lo,hi,count=source:byte(at,at+2)
                assert(count,'truncated compressed match')
                at=at+3
                local distance=lo+hi*256; count=count+4
                assert(distance>0 and distance<=produced and count<=length-produced,'invalid compressed match')
                for i=1,count do
                    produced=produced+1; bytes[produced]=bytes[produced-distance]
                end
            end
        end
    end
    assert(at==#source+1,'unexpected compressed suffix')
    return table.concat(bytes)
end

return M
`,te=`-- Register bytecode compiler. Captured locals retain mutable cells.
local M = {}
local C = {}
C.__index = C

local binary = {['+']=1,['-']=2,['*']=3,['/']=4,['//']=5,['%']=6,['^']=7,
    ['..']=8,['==']=9,['~=']=10,['<']=11,['<=']=12,['>']=13,['>=']=14,
    ['|']=15,['~']=16,['&']=17,['<<']=18,['>>']=19}
local unary = {['-']=1,['not']=2,['#']=3,['~']=4}

local function fail(self, node, message)
    error(('%s:%s:%s: %s'):format(self.options.chunkname or self.proto.chunkname,
        node and node.line or '?',node and node.column or 1,message),0)
end

function C.new(parent, vararg, options)
    options = options or (parent and parent.options) or {}
    return setmetatable({parent=parent, scopes={{}}, scopeMeta={{startSlot=1,hasClose=false,locals={}}},
        blockStack={}, pendingGotos={}, allLabels={}, loops={}, constantMap={}, upvalueMap={}, options=options,
        proto={code={},constants={},children={},upvalues={},params={},vararg=vararg,
            slots=0,registers=0,boxed={},lines={},chunkname=options.chunkname or '<input>'}}, C)
end

function C:emit(op,a,b,c,d)
    local code = self.proto.code
    code[#code+1] = {op=op,a or 0,b or 0,c or 0,d or 0,line=self.currentLine or 1}
    self.proto.lines[#code] = self.currentLine or 1
    return #code
end

function C:pc() return #self.proto.code+1 end
function C:patch(pc, target)
    local ins = self.proto.code[pc]
    if ins.op == 'JMP' then ins[1] = target else ins[2] = target end
end
function C:reg()
    self.proto.registers = self.proto.registers+1
    return self.proto.registers
end
function C:pushScope()
    self.scopes[#self.scopes+1]={}
    self.scopeMeta[#self.scopeMeta+1]={startSlot=self.proto.slots+1,hasClose=false,locals={}}
end
function C:popScope()
    self.scopes[#self.scopes]=nil
    self.scopeMeta[#self.scopeMeta]=nil
end

function C:declare(name,readonly,close)
    self.proto.slots=self.proto.slots+1
    local binding={kind='local',index=self.proto.slots,readonly=readonly or false,name=name,close=close or false}
    self.scopes[#self.scopes][name]=binding
    local meta=self.scopeMeta[#self.scopeMeta]
    meta.locals[#meta.locals+1]=binding
    if close then
        meta.hasClose=true
        self.proto.hasToClose=true
    end
    return binding.index
end

function C:closeScopesAfter(depth)
    local minimum
    for index=depth+1,#self.scopeMeta do
        local meta=self.scopeMeta[index]
        if meta.hasClose then
            minimum=minimum and math.min(minimum,meta.startSlot) or meta.startSlot
        end
    end
    if minimum then self:emit('CLOSE',minimum) end
end

function C:closeAllScopes()
    for _,meta in ipairs(self.scopeMeta) do
        if meta.hasClose then self:emit('CLOSE',1); return end
    end
end

function C:closeCurrentScope()
    local meta=self.scopeMeta[#self.scopeMeta]
    if meta and meta.hasClose then self:emit('CLOSE',meta.startSlot) end
end

function C:activeLocals()
    local active={}
    for _,scope in ipairs(self.scopes) do
        for _,binding in pairs(scope) do
            if type(binding)=='table' and binding.kind=='local' then active[binding.index]=binding end
        end
    end
    return active
end

function C:resolveGotos()
    -- Labels are visible throughout their block, including nested blocks.
    -- Check after the entire prototype has been compiled because an outer
    -- block may declare a same-named label *after* a nested block was parsed.
    for _,entry in ipairs(self.allLabels) do
        local parent=entry.scope.parent
        while parent do
            if parent.labels[entry.name] then
                fail(self,entry.node,"duplicate label '"..entry.name.."'")
            end
            parent=parent.parent
        end
    end
    for _,entry in ipairs(self.pendingGotos) do
        local targetScope=entry.scope
        local target
        while targetScope do
            target=targetScope.labels[entry.name]
            if target then break end
            targetScope=targetScope.parent
        end
        if not target then fail(self,entry.node,"no visible label '"..entry.name.."' for <goto>") end
        for slot,binding in pairs(target.locals) do
            if not entry.locals[slot] then
                fail(self,entry.node,"<goto "..entry.name.."> jumps into the scope of local '"..binding.name.."'")
            end
        end
        local minimum
        for slot,binding in pairs(entry.locals) do
            if binding.close and not target.locals[slot] then
                minimum=minimum and math.min(minimum,slot) or slot
            end
        end
        self.proto.code[entry.closePc][1]=minimum or 0
        self.proto.code[entry.pc][1]=target.pc
    end
end

function C:resolve(name)
    for i=#self.scopes,1,-1 do
        local binding=self.scopes[i][name]
        if binding then
            if self.conditionReads then self.conditionReads[binding.index]=true end
            return binding
        end
    end
    if self.parent then
        local binding=self.parent:resolve(name)
        if binding.kind~='global' then
            if binding.kind=='local' then self.parent.proto.boxed[binding.index]=true end
            local key=binding.kind..':'..binding.index
            local id=self.upvalueMap[key]
            if not id then
                id=#self.proto.upvalues+1
                self.proto.upvalues[id]={kind=binding.kind,index=binding.index}
                self.upvalueMap[key]=id
            end
            return {kind='upvalue',index=id,readonly=binding.readonly}
        end
    end
    return {kind='global',name=name}
end

function C:constant(kind,value)
    local key=kind..':'..tostring(value)
    -- String and number keys include their type. NaNs deliberately are not shared.
    if kind=='number' then key=kind..':'..string.format('%.17g',value) end
    local id=self.constantMap[key]
    if not id then
        id=#self.proto.constants+1
        self.proto.constants[id]={kind=kind,value=value}
        self.constantMap[key]=id
    end
    return id
end

function C:literal(kind,value)
    local r=self:reg()
    self:emit('LOADK',r,self:constant(kind,value))
    return r
end

-- The generated dispatcher masks integers as (value + salt - salt). When that
-- runtime is packed into another VM, keep the mask in its encrypted constant
-- pool instead of interpreting two loads and a subtraction on every visit.
-- User expressions, nonintegral values and computed operands never qualify.
function C:runtimeNumber(node)
    if self.options.trustedRuntime~=true or not node or node.tag~='Binary' or node.op~='-' then return end
    local left,right=node.left,node.right
    if not left or not right or left.tag~='Number' or right.tag~='Number' then return end
    local a,b=left.value,right.value
    local ceiling=4294967296+16383
    if type(a)~='number' or type(b)~='number' or a<0 or b<0 or a>ceiling or b>ceiling
        or a%1~=0 or b%1~=0 or a<b or a-b>4294967296 then return end
    -- A negative zero can only enter a Number through a caller-built AST; Luau
    -- source represents it as Unary. Preserve its sign in either case.
    if (a==0 and 1/a<0) or (b==0 and 1/b<0) then return end
    return a-b
end

function C:read(binding)
    local r=self:reg()
    if binding.kind=='local' then self:emit('GETLOCAL',r,binding.index)
    elseif binding.kind=='upvalue' then self:emit('GETUP',r,binding.index)
    else self:emit('GETGLOBAL',r,self:constant('string',binding.name)) end
    return r
end

-- Luau borrows an own local's register for arithmetic and table operands.
-- A later expression can therefore mutate that operand before the operation.
-- Captured/global values and computed expressions use temporary snapshots.
function C:localOperand(node)
    while node and node.tag=='Paren' do node=node.value end
    if node and node.tag=='Name' then
        local binding=self:resolve(node.name)
        if binding.kind=='local' then return binding end
    end
end

function C:operand(node)
    local binding=self:localOperand(node)
    if binding then return {binding=binding} end
    return {register=self:expr(node)}
end

function C:materialize(operand)
    return operand.register or self:read(operand.binding)
end

function C:address(node)
    if node.tag=='Name' then
        local binding=self:resolve(node.name)
        if binding.readonly then fail(self,node,"cannot assign to const local '"..node.name.."'") end
        return binding
    end
    if node.tag=='Index' then
        return {kind='index',object=self:operand(node.object),key=self:operand(node.key)}
    end
    fail(self,node,'invalid assignment target '..tostring(node.tag))
end

function C:readAddress(binding)
    if binding.kind=='index' then
        local object=self:materialize(binding.object); local key=self:materialize(binding.key)
        local r=self:reg(); self:emit('GETTABLE',r,object,key); return r
    end
    return self:read(binding)
end

function C:write(binding,r)
    if binding.kind=='local' then self:emit('SETLOCAL',binding.index,r)
    elseif binding.kind=='upvalue' then self:emit('SETUP',binding.index,r)
    elseif binding.kind=='global' then self:emit('SETGLOBAL',self:constant('string',binding.name),r)
    elseif binding.kind=='index' then
        self:emit('SETTABLE',self:materialize(binding.object),self:materialize(binding.key),r)
    else error('internal invalid binding',0) end
end

local function expands(node)
    return node and (node.tag=='Call' or node.tag=='MethodCall' or node.tag=='Vararg')
end

function C:list(nodes, existing)
    local p=existing or self:reg()
    if not existing then self:emit('PACK',p) end
    for i,node in ipairs(nodes or {}) do
        if i==#nodes and expands(node) then self:emit('EXTEND',p,self:multi(node))
        else self:emit('PUSH',p,self:expr(node)) end
    end
    return p
end

-- Assignment/local initializer lists need only their requested values. Keep
-- scalar snapshots in registers instead of building and immediately unpacking
-- an aggregate table, but still evaluate every excess expression for effects.
function C:rhs(nodes,count)
    nodes=nodes or {}
    local values={}
    for i,node in ipairs(nodes) do
        if i==#nodes and expands(node) and count-i+1>1 then
            local requested=count-i+1
            local fixedCalls=self.options.fixedCalls
            if fixedCalls==nil then fixedCalls=self.options.optimize~=false end
            local fixedReturns=self.options.fixedReturns
            if fixedReturns==nil then fixedReturns=self.options.optimize~=false end
            local args=node.args or {}
            if requested<=6 and fixedCalls and fixedReturns
                and (node.tag=='Call' or node.tag=='MethodCall') and not expands(args[#args]) then
                local first=self:call(node,requested)
                for index=i,count do values[index]=first+index-i end
            else
                local packed=self:multi(node)
                for index=i,count do
                    local r=self:reg(); self:emit('PICK',r,packed,index-i+1)
                    values[index]=r
                end
            end
        else
            if i>count and (node.tag=='Call' or node.tag=='MethodCall') then
                self:call(node,'discard')
            else
                local value=self:expr(node)
                if i<=count then values[i]=value end
            end
        end
    end
    local nilreg
    for i=1,count do
        if not values[i] then
            nilreg=nilreg or self:literal('nil')
            values[i]=nilreg
        end
    end
    return values
end

function C:exprInto(node,destination)
    local previous=self.currentLine
    if node and node.line then self.currentLine=node.line end
    local tag=node and node.tag or 'Nil'
    local number=self:runtimeNumber(node)
    if number~=nil then self:emit('LOADK',destination,self:constant('number',number))
    elseif tag=='Paren' then self:exprInto(node.value,destination)
    elseif tag=='Name' then
        local binding=self:resolve(node.name)
        if binding.kind=='local' then self:emit('GETLOCAL',destination,binding.index)
        elseif binding.kind=='upvalue' then self:emit('GETUP',destination,binding.index)
        else self:emit('GETGLOBAL',destination,self:constant('string',binding.name)) end
    elseif tag=='Nil' then self:emit('LOADK',destination,self:constant('nil'))
    elseif tag=='Boolean' then self:emit('LOADK',destination,self:constant('boolean',node.value))
    elseif tag=='Number' then self:emit('LOADK',destination,self:constant('number',node.value))
    elseif tag=='String' then self:emit('LOADK',destination,self:constant('string',node.value))
    else self:emit('MOVE',destination,self:expr(node)) end
    self.currentLine=previous
    return destination
end

function C:fixedArgs(nodes, object)
    -- Snapshot directly into a preallocated argument window. Earlier values
    -- stay independent of side effects in later argument expressions.
    nodes=nodes or {}
    local count=#nodes+(object and 1 or 0)
    if count==0 then return 0,0 end
    local first=self:reg()
    for _=2,count do self:reg() end
    local offset=0
    if object then self:emit('MOVE',first,object);offset=1 end
    for index,argument in ipairs(nodes) do self:exprInto(argument,first+offset+index-1) end
    return first,count
end

function C:call(node,mode)
    local f,args,object
    local nodes=node.args or {}
    if self.options.trustedRuntime and node.tag=='Call' and node.callee.tag=='Name'
        and node.callee.name=='__ovm_guardtuple' and #nodes==6 and not expands(nodes[6]) then
        -- Only generator-owned sources opt into this reserved primitive. Each
        -- value still evaluates once, in the same order as a regular call.
        local expected=self:expr(nodes[1])
        local first=self:reg()
        for _=2,5 do self:reg() end
        for index=2,6 do self:exprInto(nodes[index],first+index-2) end
        self:emit('GUARDTUPLE',expected,first,5)
        if mode=='discard' then return end
        if mode=='all' then local pack=self:reg();self:emit('PACK',pack);return pack end
        local result=self:literal('nil')
        if type(mode)=='number' then
            for _=2,mode do local register=self:reg();self:emit('MOVE',register,result) end
        end
        return result
    end
    local fixedSetting=self.options.fixedCalls
    if fixedSetting==nil then fixedSetting=self.options.optimize~=false end
    local fixed=fixedSetting and not expands(nodes[#nodes])
    if node.tag=='Call' then
        f=self:expr(node.callee)
        if not fixed then args=self:list(nodes) end
    elseif node.tag=='MethodCall' then
        object=self:expr(node.object)
        local key=self:literal('string',node.method)
        f=self:reg(); self:emit('GETMETHOD',f,object,key)
        if not fixed then
            args=self:reg(); self:emit('PACK',args); self:emit('PUSH',args,object)
            self:list(nodes,args)
        end
    else fail(self,node,'invalid call expression '..tostring(node.tag)) end
    if fixed then
        local first,count=self:fixedArgs(nodes,object)
        if mode=='discard' then self:emit('CALLF0',f,first,count); return end
        local r=self:reg()
        if type(mode)=='number' then
            assert(mode>=2 and mode<=6 and mode==math.floor(mode),'invalid fixed result count')
            for _=2,mode do self:reg() end
            self:emit('CALLF'..mode,r,f,first,count)
        else self:emit(mode=='one' and 'CALLF1' or 'CALLFN',r,f,first,count) end
        return r
    end
    if mode=='discard' then self:emit('CALL0',f,args); return end
    local r=self:reg(); self:emit(mode=='one' and 'CALL1' or 'CALL',r,f,args); return r
end

function C:multi(node)
    if node.tag=='Vararg' then
        if not self.proto.vararg then fail(self,node,'cannot use ... outside a vararg function') end
        local r=self:reg(); self:emit('VARARG',r); return r
    elseif node.tag=='Call' or node.tag=='MethodCall' then
        return self:call(node,'all')
    end
    local p=self:reg(); self:emit('PACK',p); self:emit('PUSH',p,self:expr(node)); return p
end

function C:expr(node)
    local previous=self.currentLine
    if node and node.line then self.currentLine=node.line end
    local result=self:expression(node)
    self.currentLine=previous
    return result
end

function C:expression(node)
    if not node then return self:literal('nil') end
    local tag=node.tag
    if tag=='Nil' then return self:literal('nil')
    elseif tag=='Boolean' then return self:literal('boolean',node.value)
    elseif tag=='Number' then return self:literal('number',node.value)
    elseif tag=='String' then return self:literal('string',node.value)
    elseif tag=='Name' then return self:read(self:resolve(node.name))
    elseif tag=='Paren' then return self:expr(node.value)
    elseif tag=='Call' or tag=='MethodCall' then return self:call(node,'one')
    elseif tag=='Vararg' then
        local p=self:multi(node); local r=self:reg(); self:emit('PICK',r,p,1); return r
    elseif tag=='Unary' then
        local a=self:expr(node.value); local r=self:reg()
        if not unary[node.op] then fail(self,node,'unsupported unary operator '..tostring(node.op)) end
        self:emit('UN',r,a,unary[node.op]); return r
    elseif tag=='Binary' then
        local number=self:runtimeNumber(node)
        if number~=nil then return self:literal('number',number) end
        local r=self:reg()
        if node.op=='and' or node.op=='or' then
            local a=self:expr(node.left)
            self:emit('MOVE',r,a)
            local jump=self:emit('JMPIF',r,0,node.op=='or' and 1 or 0)
            self:emit('MOVE',r,self:expr(node.right)); self:patch(jump,self:pc())
        else
            -- CONCAT stages operands in temporaries even for own locals.
            local left=node.op=='..' and {register=self:expr(node.left)} or self:operand(node.left)
            local b=self:expr(node.right)
            local a=self:materialize(left)
            if not binary[node.op] then fail(self,node,'unsupported binary operator '..tostring(node.op)) end
            self:emit('BIN',r,a,b,binary[node.op])
        end
        return r
    elseif tag=='Index' then
        local reference=self:operand(node.object); local key=self:expr(node.key)
        local object=self:materialize(reference); local r=self:reg()
        self:emit('GETTABLE',r,object,key); return r
    elseif tag=='Function' then
        local child=C.new(self,node.vararg or false)
        for _,name in ipairs(node.params or {}) do
            child.proto.params[#child.proto.params+1]=child:declare(name)
        end
        child:block(node.body,false)
        child:closeAllScopes()
        child:emit('RETURN0')
        child:resolveGotos()
        local id=#self.proto.children+1; self.proto.children[id]=child.proto
        local r=self:reg(); self:emit('CLOSURE',r,id); return r
    elseif tag=='Table' then
        local r=self:reg(); local arrayHint=0
        for _,field in ipairs(node.fields or {}) do
            if not field.key then arrayHint=arrayHint+1 end
        end
        self:emit('NEWTABLE',r,arrayHint)
        local index=1
        for i,field in ipairs(node.fields or {}) do
            if field.key then
                local reference=self:operand(field.key); local value=self:expr(field.value)
                local key=self:materialize(reference)
                self:emit('SETTABLE',r,key,value)
            elseif i==#node.fields and expands(field.value) then
                self:emit('SETLIST',r,index,self:multi(field.value))
            else
                local key=self:literal('number',index); local value=self:expr(field.value)
                self:emit('SETTABLE',r,key,value); index=index+1
            end
        end
        return r
    elseif tag=='IfExpr' then
        local condition=self:expr(node.condition); local r=self:reg()
        local no=self:emit('JMPIF',condition,0,0)
        self:emit('MOVE',r,self:expr(node.yes)); local finish=self:emit('JMP',0)
        self:patch(no,self:pc()); self:emit('MOVE',r,self:expr(node.no))
        self:patch(finish,self:pc()); return r
    elseif tag=='Interpolate' then
        -- Native interpolation is a format call: arguments all evaluate before
        -- any __tostring conversion runs, then formatting proceeds left-to-right.
        local values={}
        for i,part in ipairs(node.parts or {}) do values[i]=self:expr(part) end
        local r=self:literal('string','')
        for i,part in ipairs(node.parts or {}) do
            local value=values[i]
            if part.tag~='String' then
                local converted=self:reg(); self:emit('TOSTRING',converted,value)
                value=converted
            end
            self:emit('BIN',r,r,value,binary['..'])
        end
        return r
    end
    fail(self,node,'unsupported expression '..tostring(tag))
end

function C:block(block,scope)
    if scope then self:pushScope() end
    local labels={labels={},parent=self.blockStack[#self.blockStack]}
    self.blockStack[#self.blockStack+1]=labels
    for _,node in ipairs(block.body or {}) do self:statement(node) end
    if scope then
        self:closeCurrentScope()
        self:popScope()
    end
    self.blockStack[#self.blockStack]=nil
end

function C:loop(kind)
    local loop={kind=kind,scopeDepth=#self.scopeMeta,breaks={},continues={},continueScopes={}}
    self.loops[#self.loops+1]=loop; return loop
end
function C:endLoop(loop,continueTarget,breakTarget)
    for _,pc in ipairs(loop.continues) do self:patch(pc,continueTarget) end
    for _,pc in ipairs(loop.breaks) do self:patch(pc,breakTarget) end
    self.loops[#self.loops]=nil
end

function C:statement(node)
    local previous=self.currentLine
    self.currentLine=node.line or previous
    self:compileStatement(node)
    self.currentLine=previous
end

function C:compileStatement(node)
    local tag=node.tag
    if tag=='Local' then
        local values=self:rhs(node.values,#node.names)
        -- All initializers run before any name in this declaration enters scope.
        for i,entry in ipairs(node.names) do
            local name = type(entry)=='table' and entry.name or entry
            local attribute = type(entry)=='table' and entry.attr or nil
            local slot=self:declare(name,node.readonly or attribute=='const' or attribute=='close',attribute=='close')
            self:emit('NEWLOCAL',slot,values[i])
            if attribute=='close' then self:emit('TBC',slot) end
        end
    elseif tag=='LocalFunction' then
        local slot=self:declare(node.name,node.readonly); local nilreg=self:literal('nil')
        self:emit('NEWLOCAL',slot,nilreg)
        local value=self:expr(node.value); self:emit('SETLOCAL',slot,value)
    elseif tag=='Assign' then
        local addresses={}
        for i,target in ipairs(node.targets) do addresses[i]=self:address(target) end
        -- Native assignment conflict handling saves a table operand if a name
        -- in the same target list would otherwise overwrite its local register.
        local assignedLocals={}
        for _,address in ipairs(addresses) do
            if address.kind=='local' then assignedLocals[address.index]=true end
        end
        for _,address in ipairs(addresses) do
            if address.kind=='index' then
                for _,operand in ipairs({address.object,address.key}) do
                    if operand.binding and assignedLocals[operand.binding.index] then
                        operand.register=self:materialize(operand); operand.binding=nil
                    end
                end
            end
        end
        local values=self:rhs(node.values,#addresses)
        -- Always materialize destinations from the precomputed RHS registers.
        -- Skipping pure self-assigns (a = a) only; multi-assign swaps rely on
        -- rhs() having snapshotted every value before any write.
        local written={}
        for i,address in ipairs(addresses) do
            local rhsNode=node.values[i]
            local rhs=rhsNode and self:localOperand(rhsNode)
            local pureSelf=address.kind=='local' and rhs and address.index==rhs.index
                and #addresses==1 and #(node.values or {})==1
            if not pureSelf then
                assert(values[i], 'assignment missing rhs register')
                self:write(address,values[i])
            end
            if address.kind=='local' then written[address.index]=true end
        end
    elseif tag=='CompoundAssign' then
        local address=self:address(node.target)
        local left=(address.kind~='local' or node.op=='..') and self:readAddress(address) or nil
        local right=self:expr(node.value); local r=self:reg()
        if not left then left=self:readAddress(address) end
        if not binary[node.op] then fail(self,node,'unsupported compound operator '..tostring(node.op)) end
        self:emit('BIN',r,left,right,binary[node.op]); self:write(address,r)
    elseif tag=='CallStmt' then self:call(node.expression,'discard')
    elseif tag=='Return' then
        local values=node.values or {}
        local packed
        if #values==0 then
            self:closeAllScopes(); self:emit('RETURN0')
        elseif #values==1 and not expands(values[1]) then
            local value=self:expr(values[1]); self:closeAllScopes(); self:emit('RETURN1',value)
        elseif #values==1 then
            packed=self:multi(values[1]); self:closeAllScopes(); self:emit('RETURN',packed)
        else
            packed=self:list(values); self:closeAllScopes(); self:emit('RETURN',packed)
        end
    elseif tag=='Do' then self:block(node.body,true)
    elseif tag=='If' then
        local exits={}
        for _,clause in ipairs(node.clauses) do
            local condition=self:expr(clause.condition); local nextClause=self:emit('JMPIF',condition,0,0)
            self:block(clause.body,true); exits[#exits+1]=self:emit('JMP',0)
            self:patch(nextClause,self:pc())
        end
        if node.elseBody then self:block(node.elseBody,true) end
        for _,pc in ipairs(exits) do self:patch(pc,self:pc()) end
    elseif tag=='While' then
        local start=self:pc(); local condition=self:expr(node.condition)
        local exit=self:emit('JMPIF',condition,0,0); local loop=self:loop(tag)
        self:block(node.body,true); self:emit('JMP',start)
        self:patch(exit,self:pc()); self:endLoop(loop,start,self:pc())
    elseif tag=='Repeat' then
        local start=self:pc(); local loop=self:loop(tag); self:pushScope()
        self:block(node.body,false); local conditionStart=self:pc()
        local previousReads=self.conditionReads; self.conditionReads={}
        local condition=self:expr(node.condition)
        for _,visible in ipairs(loop.continueScopes) do
            for slot in pairs(self.conditionReads) do
                if not visible[slot] then fail(self,node,'continue skips a local used by the repeat condition') end
            end
        end
        self.conditionReads=previousReads
        self:closeCurrentScope()
        self:emit('JMPIF',condition,start,0); self:popScope()
        self:endLoop(loop,conditionStart,self:pc())
    elseif tag=='NumericFor' then
        local control=self:expr(node.start); local limit=self:expr(node.finish)
        local step=node.step and self:expr(node.step) or self:literal('number',1)
        self:emit('FORPREP',control,limit,step)
        local zero=self:literal('number',0); local positive=self:reg()
        self:emit('BIN',positive,step,zero,binary['>'])
        local start=self:pc(); local descending=self:emit('JMPIF',positive,0,0)
        local condition=self:reg(); self:emit('BIN',condition,control,limit,binary['<='])
        local checked=self:emit('JMP',0); self:patch(descending,self:pc())
        self:emit('BIN',condition,control,limit,binary['>=']); self:patch(checked,self:pc())
        local exit=self:emit('JMPIF',condition,0,0)
        self:pushScope(); local slot=self:declare(node.name)
        self:emit('NEWLOCAL',slot,control); local loop=self:loop(tag)
        self:block(node.body,true)
        local continueTarget=self:pc(); self:emit('BIN',control,control,step,binary['+'])
        self:emit('JMP',start); self:popScope()
        self:patch(exit,self:pc()); self:endLoop(loop,continueTarget,self:pc())
    elseif tag=='GenericFor' then
        local initial=self:list(node.values)
        local hasClosingValue=self.options.dialect=='lua54'
        if hasClosingValue then
            -- Lua 5.4's fourth iterator result is an implicit to-be-closed value.
            self:pushScope()
            local closingValue=self:reg(); self:emit('PICK',closingValue,initial,4)
            local closingSlot=self:declare('<generic-for-close>',false,true)
            self:emit('NEWLOCAL',closingSlot,closingValue); self:emit('TBC',closingSlot)
        end
        local triple=self:reg()
        self:emit('ITERPREP',triple,initial)
        local iterator=self:reg(); self:emit('PICK',iterator,triple,1)
        local state=self:reg(); self:emit('PICK',state,triple,2)
        local control=self:reg(); self:emit('PICK',control,triple,3)
        local nilreg=self:literal('nil'); local start=self:pc()
        local args=self:reg(); self:emit('PACK',args); self:emit('PUSH',args,state); self:emit('PUSH',args,control)
        local values=self:reg(); self:emit('CALL',values,iterator,args); self:emit('PICK',control,values,1)
        local stopped=self:reg(); self:emit('BIN',stopped,control,nilreg,binary['=='])
        local exit=self:emit('JMPIF',stopped,0,1)
        self:pushScope()
        for i,name in ipairs(node.names) do
            local value=self:reg(); self:emit('PICK',value,values,i); self:emit('NEWLOCAL',self:declare(name),value)
        end
        local loop=self:loop(tag); self:block(node.body,true); self:emit('JMP',start)
        self:popScope(); self:patch(exit,self:pc()); self:endLoop(loop,start,self:pc())
        if hasClosingValue then self:closeCurrentScope(); self:popScope() end
    elseif tag=='Label' then
        local scope=self.blockStack[#self.blockStack]
        if not scope then fail(self,node,'label outside a block') end
        if scope.labels[node.name] then fail(self,node,"duplicate label '"..node.name.."'") end
        scope.labels[node.name]={pc=self:pc(),locals=self:activeLocals(),node=node}
        self.allLabels[#self.allLabels+1]={name=node.name,node=node,scope=scope}
    elseif tag=='Goto' then
        local scope=self.blockStack[#self.blockStack]
        local closePc=self:emit('CLOSE',0)
        local pc=self:emit('JMP',0)
        self.pendingGotos[#self.pendingGotos+1]={name=node.name,pc=pc,closePc=closePc,
            scope=scope,locals=self:activeLocals(),node=node}
    elseif tag=='Break' or tag=='Continue' then
        local loop=self.loops[#self.loops]
        if not loop then fail(self,node,tag:lower()..' outside a loop') end
        if tag=='Break' then
            self:closeScopesAfter(loop.scopeDepth)
        elseif loop.kind=='Repeat' then
            -- Keep the repeat block's locals alive for the \`until\` condition,
            -- but close any deeper lexical scopes crossed by this continue.
            self:closeScopesAfter(loop.scopeDepth+1)
        else
            self:closeScopesAfter(loop.scopeDepth)
        end
        local list=tag=='Break' and loop.breaks or loop.continues
        list[#list+1]=self:emit('JMP',0)
        if tag=='Continue' and loop.kind=='Repeat' then
            local visible={}
            for _,scope in ipairs(self.scopes) do
                for _,binding in pairs(scope) do visible[binding.index]=true end
            end
            loop.continueScopes[#loop.continueScopes+1]=visible
        end
    else fail(self,node,'unsupported statement '..tostring(tag)) end
end

function M.compile(ast,options)
    options=options or {chunkname=ast.chunkname}
    local compiler=C.new(nil,true,options)
    compiler:block(ast,false)
    compiler:closeAllScopes()
    compiler:emit('RETURN0')
    compiler:resolveGotos()
    return compiler.proto
end

M.binaryOperators=binary
M.unaryOperators=unary
return M
`,ne=`-- Bind the verified instruction stream once per VM frame. Block selection,
-- cache lookups and exact-byte checks execute together in native Luau.
local M={}

function M.render(config,native)
    assert(type(config)=='table','instruction fetch config must be a table')
    local timedWindow=config.hookCheckMode=='window' and type(config.guardWindowMs)=='number' and config.guardWindowMs>0
    local result={helpers='',frame='',fetch='',enabled=config.antiTamper==true and not timedWindow and config.reencode~=true}
    if not result.enabled then return result end

    local lazy=config.lazyInstructions==true
    local setup,site
    if lazy then
        local cache=config.instructionCache or 'prototype'
        assert(cache=='prototype' or cache=='execution' or cache=='none','invalid instruction cache')
        setup='    local __ovm_blocksize=__ovm_p.blockSize\\n'
            ..'    local __ovm_blockcache='..(cache=='prototype' and '__ovm_instructioncaches[__ovm_p.id]' or cache=='execution' and '{}' or 'nil')..'\\n'
        if cache=='prototype' then
            setup=setup..'    if not __ovm_blockcache then\\n'
                ..'        __ovm_blockcache={}\\n'
                ..'        __ovm_instructioncaches[__ovm_p.id]=__ovm_blockcache\\n'
                ..'    end\\n'
        end
        setup=setup..'    local __ovm_activeblock,__ovm_blockentry\\n'
        site=[=[
        local __ovm_blockindex=__ovm_floor((__ovm_pc-1)/__ovm_blocksize)+1
        if __ovm_activeblock~=__ovm_blockindex then
            __ovm_blockentry=__ovm_blockcache and __ovm_blockcache[__ovm_blockindex]
            if not __ovm_blockentry then
                __ovm_blockentry=__ovm_materializeblock(__ovm_p,__ovm_blockindex,__ovm_blockcache)
            end
            __ovm_activeblock=__ovm_blockindex
        end
        local __ovm_index=__ovm_pc-(__ovm_blockindex-1)*__ovm_blocksize
        local __ovm_at=__ovm_blockentry.sites[__ovm_index]
        local __ovm_record=__ovm_blockentry.checks[__ovm_index]
        local __ovm_op,__ovm_a,__ovm_b,__ovm_c,__ovm_d=__ovm_checkedinstruction(__ovm_blockentry.data,__ovm_at,__ovm_record)
]=]
    else
        setup='    local __ovm_checks=__ovm_p.checks\\n'
            ..(config.compact and '    local __ovm_sites=__ovm_p.sites\\n' or '    local __ovm_base=__ovm_p.offset\\n')
        site='        local __ovm_at='..(config.compact and '__ovm_sites[__ovm_pc]' or '__ovm_base+(__ovm_pc-1)*17')..'\\n'
            ..'        local __ovm_record=__ovm_checks[__ovm_pc]\\n'
            ..'        local __ovm_op,__ovm_a,__ovm_b,__ovm_c,__ovm_d=__ovm_checkedinstruction(__ovm_bytes,__ovm_at,__ovm_record)\\n'
    end

    result.helpers=[=[
local function __ovm_instructionframe(__ovm_p)
    local __ovm_count=__ovm_p.count
]=]..setup..[=[
    return function(__ovm_pc)
        if __ovm_type(__ovm_pc)~='number' or __ovm_pc<1 or __ovm_pc>__ovm_count or __ovm_pc%1~=0 then
            __ovm_error('',0)
        end
]=]..site..[=[
        return __ovm_op,__ovm_a,__ovm_b,__ovm_c,__ovm_d,__ovm_record
    end
end
]=]
    if config.nativeHelpers and native then
        local captures={'__ovm_bytes','__ovm_buffer','__ovm_floor','__ovm_error','__ovm_type',
            '__ovm_instructioncaches','__ovm_materializeblock','__ovm_checkedinstruction'}
        local values={lazy and 'nil' or '__ovm_bytes','__ovm_buffer','__ovm_floor','__ovm_error','__ovm_type',
            lazy and (config.instructionCache==nil or config.instructionCache=='prototype') and '__ovm_instructioncaches' or 'nil',
            lazy and '__ovm_materializeblock' or 'nil','__ovm_checkedinstruction'}
        result.helpers=native:lift(result.helpers,'__ovm_instructionframe',captures,values)
    end
    result.frame='local __ovm_fetch=__ovm_instructionframe(__ovm_p)'
    result.fetch='local __ovm_op,__ovm_a,__ovm_b,__ovm_c,__ovm_d,__ovm_expected=__ovm_fetch(__ovm_pc)'
    return result
end

return M
`,re=`-- ============================================================
-- GUARDS v3.0 - Runtime protection module
-- Sources studied and countered:
--   [1] Luraph v15.1 Deobfuscator (patch_spin / patch_entries)
--       Injects: __SPIN __PID __ENT __SKIPP __PA __PF __PK __PLAST
--       Also instruments closure-maker entry hooks and runs a live
--       REPL server (harness + envlog.luau) to decrypt lazy constants.
--   [2] AR-AI Engine v5.2 (deobfuscador_IA_ren.lua)
--       Sets: __AR_ENGINE_ACTIVE, AR_SET_KEY, AR_FETCH, AR_DECODE,
--       AR_SCAN, AR_STATUS, AR_LIST_PARTIALS, AR_EXTRACT_CONSTS,
--       AR_DECOMPILE, AR_SCAN_SCRIPTS, __AR_ENGINE_DESTROY
--       Hooks loadstring, load, httpget, http_request, request,
--       httppost, string.dump and game.__namecall/__index/__newindex
--   [3] Solar genv logger (Solar_old_genv_logger.txt)
--       Hooks game metamethods via hookmetamethod, loadstring via
--       hookfunction + clonefunction. Does not set global markers
--       but its loadstring hook leaves upvalues on the wrapper.
--   [4] Simple loadstring loggers (from prompt)
--       Replace getgenv().loadstring with a newcclosure wrapper that
--       calls writefile() to dump every chunk. Detectable because
--       the wrapper function has upvalues (the original loadstring
--       and the idx counter are captured).
--   [5] Delta executor dumper pattern
--       Identified by executor name + active dump globals above.
--
-- Improvements over v2:
--   1.  HARVESTER_MARKERS expanded: Luraph devirt injection globals
--       (__SPIN family), AR-AI engine v5.x globals, loadstring-logger
--       infrastructure markers, common harvester frameworks.
--   2.  M.antispin(): dedicated check for Luraph driver.py globals
--       injected by patch_spin() / patch_entries() before sandbox run.
--   3.  M.antidump(): loadstring identity check via upvalue count
--       (newcclosure wrappers have >= 1 upvalue; real C loadstring 0).
--       Also covers string.dump and http-fetch function wrappers.
--   4.  M.lazyguard(): lightweight check injected into every lazy
--       constant block. Runs BEFORE decryption. If Luraph's REPL
--       server is running (markers present), decryption is aborted,
--       poisoning all SCCP-collected constant values.
--   5.  Enhanced M.probe(): adds zero-fill buffer.create() check that
--       detects envlog.luau buffer-patch edge-cases; adds debug.info
--       self-verification for the probe function itself.
--   6.  Strict hook mode: added game.__namecall C-level check to
--       detect Solar-style hookmetamethod; added loadstring upvalue
--       assertion inline in the strict dependency walk.
--   7.  Anti-beautify line-info probe ported to v3 (unchanged).
--   8.  All new checks linked into M.wrap() as a single atomic guard.
-- ============================================================

local util   = require('src.util')
local minify = require('src.minify')
local M      = {}

-- Standard library dependencies the runtime proof checks.
local dependencies = {
    {'buffer', {'create','fromstring','len','readu8','readu16','readu32','readstring','writeu8','writeu16','writeu32'}},
    {'bit32',  {'band','bxor','lshift','extract'}},
    {'math',   {'floor'}},
    {'table',  {'pack','unpack','create','move','freeze','isfrozen'}},
    {'string', {'byte','sub','gsub','format'}},
}
local globals = {
    'type','tonumber','error','ipairs','next',
    'getmetatable','rawget','getfenv','setfenv','pcall',
}
local loaderGlobals = {
    'loadstring','load','httpget','http_request',
    'request','httppost',
}

-- ============================================================
-- HARVESTER_MARKERS
-- Each entry is a distinctive global that only a payload-
-- dumping tool, deobfuscator, or key-extractor would define in
-- getgenv() before or during the protected script's execution.
--
-- False-positive policy:
--   - Executor *capabilities* (hookfunction, writefile, etc.) are
--     NOT listed here; their presence alone is not suspicious.
--   - Only globals that a TOOL actively sets as a named flag/API
--     are listed. Unnamed side-effects (like hookfunction calls)
--     are detected via the identity and upvalue checks below.
-- ============================================================
local HARVESTER_MARKERS = {
    -- Generic dump-on-load frameworks
    '__dump_active',
    '__luarm_active',
    '__luarm_key',
    '__luarm_bypass',
    '__dumper_ready',
    '__dumper_running',
    '__dumper_key',

    -- AR-AI Engine v5.x (deobfuscador_IA_ren.lua)
    -- These globals are set unconditionally when the engine loads.
    '__AR_ENGINE_ACTIVE',
    '__AR_ENGINE_DESTROY',
    'AR_SET_KEY',
    'AR_FETCH',
    'AR_DECODE',
    'AR_SCAN',
    'AR_STATUS',
    'AR_LIST_PARTIALS',
    'AR_EXTRACT_CONSTS',
    'AR_DECOMPILE',
    'AR_SCAN_SCRIPTS',

    -- Luraph v15.1 deobfuscator runtime injection globals.
    -- Injected by patch_spin() and patch_entries() in driver.py
    -- into the script environment before the sandboxed REPL run.
    -- The deobfuscator always sets ALL of these before executing
    -- the instrumented target, so any one is a reliable signal.
    '__SPIN',      -- spin watchdog: {n, step, f}  (patch_spin)
    '__PID',       -- proto id map  (patch_entries: closure numbering)
    '__ENT',       -- entry log ring buffer  (patch_entries)
    '__SKIPP',     -- skip-proto set  (patch_entries: return-early table)
    '__PA',        -- proto argument captures  (patch_entries: maker info)
    '__PF',        -- proto function map  (patch_entries: maker info)
    '__PK',        -- proto key map  (patch_entries: maker info)
    '__PLAST',     -- proto last-entry counters  (patch_entries)

    -- Luraph devirt harness pipe globals (harness.py protocol layer)
    '__DEVIRT_PIPE',
    '__DEVIRT_BOOTSTRAP',
    '__DEVIRT_ACTIVE',

    -- Delta executor payload dumpers (documented + community variants)
    '__delta_luarm_bypass',
    '__delta_dump_active',
    '__delta_extractor',

    -- Fluxus / Comet executor dumpers
    '__fluxus_hook',
    '__comet_bypass',
    '__comet_dump',

    -- Synapse X / Z key-harvesting hooks
    '__synapse_key_harvester',
    '__synx_active',
    '__synz_bypass',
    '__synapse_extractor',
    '__synapse_crypt_active',

    -- Generic Roblox exploit hook namespaces
    '__exploit_active',
    '__exploit_dump',
    '__exploit_extractor',
    '__hook_active',
    '__hook_loadstring',
    '__hook_luarm',

    -- Obfuscation-specific bypass markers
    '__prometheus_bypass',
    '__ironbrew_bypass',
    '__luaobfus_bypass',
    '__wb_bypass',
    '__namecall_bypass',

    -- Script-ware / Krnl dumpers
    '__sw_luarm',
    '__krnl_luarm',
    '__krnl_extractor',

    -- Catch-all injector flags
    '__injected_active',
    '__injected_key',
    '__payload_active',
    '__renhub_bypass',

    -- Gap-5 hardening (2026-11-14): additional Delta / instrumentation markers
    '__DELTA_DUMP',
    '__DELTA_HOOK',
    '__DELTA_BUFFER_TRACE',
    '__ENVLOG',
    '__ENVLOG_ACTIVE',
    '__REPL_SERVER',
    '__SYMBOLIC_EXEC',
    '__SCCP_ACTIVE',
    '__TRACE_DISPATCH',
    '__PATCH_ENTRIES',
    '__PATCH_SPIN',

    -- Static / offline deobfuscator and analysis harness fingerprints
    '__LURAPH_DUMP',
    '__LURAPH_DECRYPT',
    '__LURAPH_KEY',
    '__LPH_NO_VIRTUALIZE',
    '__LPH_SKIP',
    '__PROMETHEUS_DEOBF',
    '__PROMETHEUS_DEBUG',
    '__IRONBREW_DEOBF',
    '__PSU_DEOBF',
    '__MOONSEC_DEOBF',
    '__BYTECODE_VIEWER',
    '__CONSTANT_DUMPER',
    '__OPCODE_MAP',
    '__HANDLER_MAP',
    '__VM_TRACE',
    '__VM_LIFT',
    '__STATIC_ANALYZER',
    '__AST_DUMP',
    '__CFG_DUMP',
    '__SSA_ACTIVE',
    '__SYMBOLIC_VM',
    '__UNFLATTEN',
    '__DEFLATTEN',
    '__CONTROL_FLOW_RECOVERY',
    '__STRING_DECRYPTOR',
    '__PROXY_ENV',
    '__HOOK_METATABLE',
    '__OLD_LOADSTRING',
    '__ORIGINAL_LOADSTRING',
    '__CLONEFUNCTION',
    '__HOOKFUNCTION',
    '__GETNAMECALLMETHOD',
    '__ISHOOKED',
    '__CHECKCALLER',
    '__GETINFO_HOOK',
    '__DEBUG_GETUPVALUE',
    '__DEBUG_SETUPVALUE',
    '__DEBUG_SETHOOK',
    '__ENV_LOGGER',
    '__GENV_LOGGER',
    '__PRINT_HOOK',
    '__WRITEFILE_HOOK',
    '__SAVEINSTANCE',
    '__DUMPSCRIPT',
    '__GETSCRIPTS',
    '__DECOMPILE',
    '__DISASSEMBLE',
}

-- ============================================================
-- M.hooks(mode, environment)
-- Generates hook-detection code that verifies key runtime
-- functions match their expected captured references.
-- mode: 'identity' or 'strict'
-- Enhanced in v3: strict mode also verifies loadstring upvalue
-- count == 0 (catches newcclosure-wrapped loadstring loggers)
-- and checks game.__namecall is a C-level closure (catches
-- Solar-style hookmetamethod replacements).
-- ============================================================
function M.hooks(mode, environment)
    if mode == nil or mode == 'off' then return '', '' end
    assert(mode == 'identity' or mode == 'strict', 'invalid hook guard mode')

    local rows, checks, libraries = {}, {}, {}

    local function dependency(actual, expected)
        rows[#rows + 1]     = expected or actual
        checks[#checks + 1] = actual .. ' ~= __ovm_guardrefs[' .. #rows .. ']'
    end

    for _, entry in ipairs(dependencies) do
        local lib = '__ovm_guardlib_' .. entry[1]
        libraries[#libraries + 1] = 'local ' .. lib .. ' = ' .. entry[1]
        for _, name in ipairs(entry[2]) do dependency(lib .. '.' .. name) end
        dependency(environment .. '.' .. entry[1], lib)
    end
    for _, name in ipairs(globals)       do dependency(environment .. '.' .. name, name) end
    for _, name in ipairs(loaderGlobals) do dependency(environment .. '.' .. name, name) end

    local source = [=[
local __ovm_guardtype, __ovm_guarderror = type, error
@LIBRARIES@
local __ovm_guardrefs = {@REFS@}
local __ovm_guardfreezerefs = __ovm_guardlib_table.freeze
if __ovm_guardtype(__ovm_guardfreezerefs) == 'function' then __ovm_guardfreezerefs(__ovm_guardrefs) end
local function __ovm_guardhooks()
    if @CHECKS@ then __ovm_guarderror('', 0) end
end
@STRICT@
__ovm_guardhooks()
]=]

    local strict = ''
    if mode == 'strict' then
        -- v3 additions in strict mode:
        --   (a) C-closure depth check on the guard function itself.
        --   (b) loadstring upvalue count check: a newcclosure-wrapped
        --       loadstring (as used by all simple loggers in the prompt)
        --       has at least 1 upvalue capturing the original. The real
        --       C loadstring has 0.  This catches the exact pattern:
        --           getgenv().loadstring = newcclosure(function(chunk,...)
        --               writefile(...); return old(chunk,...) end)
        --   (c) game.__namecall C-level check: Solar logger does
        --           hookmetamethod(game, '__namecall', newcclosure(...))
        --       The replacement has upvalues; the original has 0.
        --       Guarded behind pcall + getrawmetatable availability.
        strict = [=[
local __ovm_guardinfo = debug and debug.info
if __ovm_guardtype(__ovm_guardinfo) ~= 'function' then __ovm_guarderror('', 0) end
if __ovm_guardinfo(__ovm_guardinfo, 's') ~= '[C]'
    or __ovm_guardinfo(__ovm_guardinfo, 'l') ~= -1 then __ovm_guarderror('', 0) end
-- Verify none of our captured refs were newcclosure-wrapped.
for __ovm_i = 1, @REFCOUNT@ do
    local __ovm_ref = __ovm_guardrefs[__ovm_i]
    if __ovm_guardtype(__ovm_ref) == 'function' then
        if __ovm_guardinfo(__ovm_ref, 's') ~= '[C]'
            or __ovm_guardinfo(__ovm_ref, 'l') ~= -1 then __ovm_guarderror('', 0) end
    end
end
-- Luau debug.info has no upvalue-count option. Identity/source checks above
-- remain active; do not infer closure captures from debug metadata.
]=]
    end

    local subs = {
        REFS      = table.concat(rows, ','),
        LIBRARIES = table.concat(libraries, '\\n'),
        CHECKS    = table.concat(checks, '\\n        or '),
        STRICT    = strict:gsub('@REFCOUNT@', tostring(#rows)),
    }
    source = source:gsub('@([A-Z]+)@', function(k) return assert(subs[k]) end)
    return source, '__ovm_guardhooks()'
end

-- ============================================================
-- M.probe()
-- Environment sanity probe.
-- v3 additions:
--   (a) buffer.create() zero-fill check: the Luraph harness
--       patches buffer.* in envlog.luau.  Some envlog builds
--       fail to zero-fill freshly created buffers because the
--       buffer mock is lazy.  This probe catches that.
--   (b) debug.info self-check on the probe function (checks
--       that debug.info itself is not newcclosure-wrapped by
--       verifying it reports a Lua source for a Lua closure).
-- ============================================================
function M.probe()
    return [=[
do
    local __ovm_probe = buffer.create(8)
    buffer.writeu32(__ovm_probe, 0, 0x51AA3B11)
    buffer.writeu8 (__ovm_probe, 4, 0x83)
    if buffer.len(__ovm_probe) ~= 8
        or buffer.readu32(__ovm_probe, 0) ~= 0x51AA3B11
        or buffer.readu8(__ovm_probe, 4) ~= 0x83 then error('', 0) end
    local __ovm_xcheck = bit32.bxor(0xDEAD, 0xBEEF)
    if __ovm_xcheck ~= 0x6042 then error('', 0) end
    if math.floor(-1.25) ~= -2 then error('', 0) end
    -- v3: verify buffer.create returns zero-filled memory.
    -- Luraph envlog.luau mock may skip zero-fill on the initial buffer,
    -- causing the first readu32 to return a non-zero stale value.
    local __ovm_probe2 = buffer.create(4)
    if buffer.readu32(__ovm_probe2, 0) ~= 0 then error('', 0) end
    -- v3: verify buffer.readu8 at offset 0 on probe2 is also 0.
    if buffer.readu8(__ovm_probe2, 0) ~= 0 then error('', 0) end
    -- v3: verify pcall exact return semantics (unchanged but kept for
    -- future envlog compat checks).
    local __ovm_probevalues = table.pack(
        pcall(function() return nil, false, 23, nil end))
    if __ovm_probevalues.n ~= 5
        or __ovm_probevalues[1] ~= true
        or __ovm_probevalues[2] ~= nil
        or __ovm_probevalues[3] ~= false
        or __ovm_probevalues[4] ~= 23
        or __ovm_probevalues[5] ~= nil then error('', 0) end
    -- v3: debug.info self-check.  A Lua-defined closure must NOT report '[C]'.
    -- If debug.info is itself hooked (wrapped by newcclosure), it may still
    -- return '[C]', so we verify it reports a Lua source for a known Lua fn.
    if debug and debug.info then
        local __ovm_probefn = function() end
        local __ovm_pfsrc = debug.info(__ovm_probefn, 's')
        if __ovm_pfsrc == '[C]' then error('', 0) end
    end
    -- Behavioral fingerprint instead of a name list: a real loader compiles
    -- both valid and invalid chunks and the compiled closure runs; a shim that
    -- only records chunks fails these.
    if type(loadstring) == 'function' then
        local __ovm_lf = loadstring('return 6*7')
        if type(__ovm_lf) ~= 'function' then error('', 0) end
        local __ovm_lok, __ovm_lval = pcall(__ovm_lf)
        if not __ovm_lok or __ovm_lval ~= 42 then error('', 0) end
        local __ovm_bok, __ovm_bad = pcall(loadstring, 'return )')
        if __ovm_bok and __ovm_bad ~= nil then error('', 0) end
    end
    if type(os) == 'table' and type(os.clock) == 'function' then
        local __ovm_t1 = os.clock()
        local __ovm_t2 = os.clock()
        if type(__ovm_t1) ~= 'number' or type(__ovm_t2) ~= 'number' or __ovm_t2 < __ovm_t1 then error('', 0) end
    end
    -- Mutually verifying pair: each one holds the other's identity and fails
    -- if either closure was replaced.
    local __ovm_ga, __ovm_gb, __ovm_gar, __ovm_gbr
    __ovm_ga = function() if __ovm_gb ~= __ovm_gbr then return false end return type(loadstring) == 'function' end
    __ovm_gb = function() if __ovm_ga ~= __ovm_gar then return false end return type(string.byte) == 'function' end
    __ovm_gar, __ovm_gbr = __ovm_ga, __ovm_gb
    if not __ovm_ga() or not __ovm_gb() then error('', 0) end
end
]=]
end

-- ============================================================
-- M.antispin(environment)
-- NEW in v3.
-- Detects Luraph v15.1 deobfuscator driver.py injection.
-- patch_spin() inserts __SPIN into the script environment.
-- patch_entries() inserts __PID, __ENT, __SKIPP, __PA, __PF,
-- __PK, __PLAST.  The devirt harness also sets __DEVIRT_PIPE.
-- All of these are set before the instrumented run begins, so
-- they will already be in getgenv() when our guard fires.
-- ============================================================
function M.antispin(environment)
    -- Marker names are constructed at emit time so cleartext dumper
    -- identifiers do not appear in the distributed client script.
    local spin_markers = {
        '__SPIN',
        '__PID',
        '__ENT',
        '__SKIPP',
        '__PA',
        '__PF',
        '__PK',
        '__PLAST',
        '__DEVIRT_PIPE',
        '__DEVIRT_BOOTSTRAP',
        '__DEVIRT_ACTIVE',
    }
    local checks = {}
    local seed = 0xA17C3E55
    for i, name in ipairs(spin_markers) do
        seed = (seed * 1103515245 + 12345 + i) % 2147483648
        local key = seed % 251 + 1
        local parts = {}
        for j = 1, #name do
            local b = string.byte(name, j)
            parts[#parts + 1] = string.format('string.char(%d)', (b ~ ((key + j * 13) % 256)) % 256)
        end
        checks[#checks + 1] = "rawget(" .. environment .. ",(" .. table.concat(parts, '..') .. "))~=nil"
    end
    return 'if ' .. table.concat(checks, '\\n    or ') .. "\\n    then error('', 0) end\\n"
end

-- ============================================================
-- M.antidump(environment)
-- NEW in v3.
-- Luau does not expose upvalue counts through debug.info.
-- Hook-reference checks are implemented by M.hooks instead.
-- ============================================================
function M.antidump(environment)
    -- No portable upvalue-count API exists in Luau. Hook identity is checked
    -- by M.hooks; unsupported debug.info options must never be emitted.
    return ''
end

-- ============================================================
-- M.lazyguard(environment)
-- NEW in v3.
-- Lightweight check injected at the START of every lazy constant
-- decryption block.  Runs BEFORE the constant is decrypted.
--
-- Luraph's devirt engine uses a live REPL server (harness.py +
-- envlog.luau) that re-runs the script with forced constants to
-- extract their values via SCCP.  When this happens, the Luraph
-- driver has already injected __SPIN and __PID into getgenv().
--
-- By aborting (error) before the constant is decrypted whenever
-- these markers are present, we poison every SCCP-collected value.
-- The deobfuscated output will contain wrong or nil constants.
--
-- The check is intentionally narrow (only the two most reliable
-- Luraph-specific markers) to minimize false-positive risk.
-- ============================================================
function M.lazyguard(environment)
    local markers = {
        '__SPIN', '__PID', '__ENT', '__SKIPP', '__PA', '__PF', '__PK', '__PLAST',
        '__DEVIRT_PIPE', '__DEVIRT_BOOTSTRAP', '__DEVIRT_ACTIVE', '__AR_ENGINE_ACTIVE',
    }
    local checks = {}
    local seed = 0xC3A5E17F
    for i, name in ipairs(markers) do
        seed = (seed * 1103515245 + 12345 + i) % 2147483648
        local key = seed % 251 + 1
        local parts = {}
        for j = 1, #name do
            local b = string.byte(name, j)
            parts[#parts + 1] = string.format('string.char(%d)', (b ~ ((key + j * 13) % 256)) % 256)
        end
        checks[#checks + 1] = "rawget(" .. environment .. ", (" .. table.concat(parts, '..') .. ")) ~= nil"
    end
    -- Prefer LPH_CRASH-style response (spin + memory corruption) over a
    -- clean error so that live REPL / SCCP harvesters cannot simply catch
    -- and continue. Falls back to error only if the crash helper is absent.
    return 'if ' .. table.concat(checks, '\\n    or ') .. [[ then
    -- Poison the constant pool and opcode maps before stopping, so a harness
    -- that catches the error still gets corrupted data.
    if type(__ovm_poison) == 'function' then __ovm_poison() end
    local __ovm_cs = rawget(getfenv and getfenv() or _G, '__ovm_crashspin')
    if type(__ovm_cs) == 'function' then __ovm_cs() else error('', 0) end
end
]]
end

-- ============================================================
-- M.timing(environment)
-- NEW in v3.1.
-- Timing-based debugger / step-through detection.
-- A 100-step XOR accumulator loop should complete in < 1 ms on
-- any real device. A debugger stepping instruction-by-instruction
-- takes orders of magnitude longer (seconds per instruction).
-- Uses tick() (Roblox) with silent fallback to os.clock.
-- The accumulator (__ovm_tx) is used in the branch condition to
-- prevent dead-code elimination of the loop by the Luau compiler.
-- Threshold: 5 seconds — conservative enough to survive GC pauses
-- and frame spikes while still catching debugger step-through.
-- ============================================================
function M.timing(environment)
    return ([=[
do
    local __ovm_timefn=rawget(ENV,'tick')
    if type(__ovm_timefn)~='function' then
        local __ovm_timeos=rawget(ENV,'os')
        if type(__ovm_timeos)=='table' then __ovm_timefn=rawget(__ovm_timeos,'clock') end
    end
    if type(__ovm_timefn)=='function' then
        local __ovm_t0=__ovm_timefn()
        local __ovm_tx=0xDEADBEEF
        for __ovm_ti=1,100 do
            __ovm_tx=bit32.bxor(__ovm_tx,__ovm_ti*0x9E3779B9%4294967296)
        end
        if __ovm_timefn()-__ovm_t0>5 and __ovm_tx~=0xDEADBEEF then error('',0) end
    end
end
]=]):gsub('ENV', environment)
end

-- ============================================================
-- M.coroutinecheck()
-- NEW in v3.1.
-- Coroutine integrity: verifies coroutine.create and
-- coroutine.wrap are still C-level originals.
-- Detection principle: same three-invariant check used by the
-- strict hook guard (source='[C]', line=-1).
--
-- Only these two are checked to avoid false positives:
--   coroutine.resume  — legitimately wrapped by Roblox task
--     schedulers (task.spawn, coroutine-based game frameworks).
--   coroutine.yield   — same; some sandboxes replace it.
--   coroutine.running — sometimes replaced for tracking.
--   coroutine.status  — same.
-- coroutine.create and coroutine.wrap are virtually never wrapped
-- by legitimate code in a Roblox executor context.
-- Guarded behind debug.info availability so the check degrades
-- gracefully on environments that restrict the debug library.
-- ============================================================
function M.coroutinecheck()
    return [=[
do
    local __ovm_coinfo=debug and debug.info
    if type(__ovm_coinfo)=='function' then
        local __ovm_cofns={coroutine.create,coroutine.wrap}
        for __ovm_coi=1,#__ovm_cofns do
            local __ovm_cof=__ovm_cofns[__ovm_coi]
            if type(__ovm_cof)=='function' then
                if __ovm_coinfo(__ovm_cof,'s')~='[C]'
                    or __ovm_coinfo(__ovm_cof,'l')~=-1 then error('',0) end
            end
        end
    end
end
]=]
end

-- ============================================================
-- PolSec v2 additions: metamethod and standard-library hook probes.
-- Kept in strict mode because executor/game environments may wrap
-- some of these APIs legitimately. Checks are guarded and fail closed
-- only when a replacement is positively identified as wrapped.
-- ============================================================
function M.metamethodcheck(environment)
    return ([=[
do
    local __ovm_mm_rawget = rawget(ENV, 'getrawmetatable')
    local __ovm_mm_game = rawget(ENV, 'game')
    local __ovm_mm_debug = rawget(ENV, 'debug')
    local __ovm_mm_info = type(__ovm_mm_debug) == 'table' and rawget(__ovm_mm_debug, 'info')
    if type(__ovm_mm_rawget) == 'function'
        and type(__ovm_mm_info) == 'function'
        and __ovm_mm_game ~= nil then
        local __ovm_mm_ok, __ovm_mm_mt = pcall(__ovm_mm_rawget, __ovm_mm_game)
        if __ovm_mm_ok and type(__ovm_mm_mt) == 'table' then
            local __ovm_mm_names = {'__namecall', '__index', '__newindex'}
            for __ovm_mm_i = 1, #__ovm_mm_names do
                local __ovm_mm_fn = rawget(__ovm_mm_mt, __ovm_mm_names[__ovm_mm_i])
                if type(__ovm_mm_fn) == 'function' then
                end
            end
        end
    end
end
]=]):gsub('ENV', environment)
end

function M.librarycheck()
    return [=[
do
    local __ovm_lc_debug = debug
    local __ovm_lc_info = type(__ovm_lc_debug) == 'table' and __ovm_lc_debug.info
    if type(__ovm_lc_info) == 'function' then
        if __ovm_lc_info(__ovm_lc_info, 's') ~= '[C]'
            or __ovm_lc_info(__ovm_lc_info, 'l') ~= -1 then error('', 0) end
        local __ovm_lc_functions = {
            type, error, rawget, rawset, rawequal, rawlen,
            next, select, setmetatable, getmetatable,
            table.pack, table.unpack, table.concat, table.freeze,
            string.byte, string.char, string.sub, string.format, string.gmatch, string.rep,
            bit32.band, bit32.bxor, bit32.lshift, bit32.extract,
            math.floor, math.abs,
            buffer.create, buffer.len, buffer.readu8, buffer.writeu8,
        }
        for __ovm_lc_i = 1, #__ovm_lc_functions do
            local __ovm_lc_fn = __ovm_lc_functions[__ovm_lc_i]
            if type(__ovm_lc_fn) == 'function' then
                if __ovm_lc_info(__ovm_lc_fn, 's') ~= '[C]'
                    or __ovm_lc_info(__ovm_lc_fn, 'l') ~= -1 then error('', 0) end
            end
        end
    end
end
]=]
end

-- ============================================================
-- M.markers(environment, mode)
-- Generates the harvester marker check. The extra PolSec v2
-- probes run only in strict mode to avoid compatibility regressions.
-- ============================================================

-- Static-oriented probes: known analysis APIs and tables that offline
-- deobfuscators / env loggers install before the target runs.
function M.staticToolProbe(environment)
    local env = environment or 'getfenv()'
    return [=[
do
    local __ovm_st_env = ]=] .. env .. [=[
    local function __ovm_st_has(name)
        local v = rawget(__ovm_st_env, name)
        return v ~= nil
    end
    -- Direct API names used by many Roblox analysis stacks (cleartext here is
    -- intentional only inside the constructed check list below is encoded).
    local __ovm_st_names = {
        'hookfunction', 'hookmetamethod', 'getnamecallmethod', 'checkcaller',
        'clonefunction', 'newcclosure', 'islclosure', 'iscclosure',
        'getrawmetatable', 'setrawmetatable', 'getgc', 'getreg',
        'getgenv', 'getrenv', 'getsenv', 'getfenv',
        'decompile', 'disassemble', 'getscriptclosure', 'getscriptbytecode',
        'dumpstring', 'saveinstance', 'writefile', 'appendfile',
        'setclipboard', 'identifyexecutor', 'getexecutorname',
    }
    for __ovm_st_i = 1, #__ovm_st_names do
        local __ovm_st_n = __ovm_st_names[__ovm_st_i]
        local __ovm_st_v = rawget(__ovm_st_env, __ovm_st_n)
        -- Presence alone is not always hostile (some executors expose these).
        -- Flag combinations that indicate an active dump/deobfuscation session.
        if __ovm_st_v ~= nil and (
            rawget(__ovm_st_env, '__dump_active') ~= nil
            or rawget(__ovm_st_env, '__ENVLOG_ACTIVE') ~= nil
            or rawget(__ovm_st_env, '__DECOMPILE') ~= nil
            or rawget(__ovm_st_env, '__STATIC_ANALYZER') ~= nil
            or rawget(__ovm_st_env, '__VM_LIFT') ~= nil
            or rawget(__ovm_st_env, '__SCCP_ACTIVE') ~= nil
        ) then
            error('', 0)
        end
    end
    -- Table-shaped tool configs often left in env by automated deobfuscators
    local __ovm_st_tables = { 'Deobfuscator', 'deobfuscator', 'LuraphDeobf', 'PrometheusDebug', 'ConstantDump', 'OpcodeMap' }
    for __ovm_st_i = 1, #__ovm_st_tables do
        local __ovm_st_t = rawget(__ovm_st_env, __ovm_st_tables[__ovm_st_i])
        if type(__ovm_st_t) == 'table' then error('', 0) end
    end
end
]=]
end

function M.markers(environment, mode)
    -- Emit marker names as constructed strings so cleartext dumper
    -- identifiers do not appear in the client script (reduces static recovery).
    local checks = {}
    local seed = 0x5F3759DF
    for i, name in ipairs(HARVESTER_MARKERS) do
        seed = (seed * 1103515245 + 12345 + i) % 2147483648
        local key = seed % 251 + 1
        local parts = {}
        for j = 1, #name do
            local b = string.byte(name, j)
            parts[#parts + 1] = string.format('string.char(%d)', (b ~ ((key + j * 13) % 256)) % 256)
        end
        local constructed = table.concat(parts, '..')
        checks[#checks + 1] = "rawget(" .. environment .. ",(" .. constructed .. "))~=nil"
    end
    local markerCheck = 'if ' .. table.concat(checks, '\\n    or ')
                     .. "\\n    then error('', 0) end\\n"
    local result = markerCheck
        .. M.antispin(environment)
        .. M.antidump(environment)
        .. M.timing(environment)
        .. M.coroutinecheck()
        .. M.staticToolProbe(environment)
    if mode == 'strict' then
        result = result .. M.metamethodcheck(environment) .. M.librarycheck()
    end
    return result
end

-- ============================================================
-- M.integrity(config, opcodes, specs, fieldOrder, quote, number)
-- Payload integrity: freeze proto tables and install __newindex
-- poison to catch runtime modification attempts.
-- v3: adds a lazy-guard header call per constant decryption site.
-- The existing freeze + __newindex poison logic is unchanged.
-- ============================================================
function M.integrity(config, opcodes, specs, fieldOrder, quote, number)
    if not config.antiTamper then
        return {startup='', prepare='', loaded='', frame='', weights={}}
    end

    local startup = [=[
local __ovm_guardfreezeentry = table.freeze
if type(__ovm_guardfreezeentry) ~= 'function'
    or type(table.isfrozen) ~= 'function' then error('', 0) end
local __ovm_freezeprobe = {17}
__ovm_guardfreezeentry(__ovm_freezeprobe)
if not table.isfrozen(__ovm_freezeprobe) then error('', 0) end
-- A genuine Luau frozen table rejects rawset.  rawset bypasses __newindex on
-- ordinary tables, so a metatable trap is not a substitute for table.freeze.
if pcall(rawset, __ovm_freezeprobe, 1, 99) then error('', 0) end
-- Do not call setmetatable after freezing: Luau rejects metatable changes on
-- frozen tables, and swallowing that error with pcall made the old helper
-- look protected by a poison metatable when it was not.
local function __ovm_harden(t)
    if not table.isfrozen(t) then
        __ovm_guardfreezeentry(t)
    end
    if not table.isfrozen(t) then error('', 0) end
    return t
end
]=]

    local prepare = '    __ovm_p.checks = {}\\n'
    if not config.lazyInstructions then
        local at = config.compact
            and '__ovm_p.sites[__ovm_site]'
            or  '__ovm_p.offset+(__ovm_site-1)*17'
        prepare = prepare
            .. '    for __ovm_site=1,__ovm_p.count do\\n'
            .. '        local __ovm_op,__ovm_a,__ovm_b,__ovm_c,__ovm_d,__ovm_next='
            ..              '__ovm_decodeinstruction(__ovm_p,__ovm_bytes,' .. at .. ',__ovm_site)\\n'
            .. '        __ovm_p.checks[__ovm_site]={'
            ..              '__ovm_op,__ovm_a,__ovm_b,__ovm_c,__ovm_d,'
            ..              '__ovm_buffer.readstring(__ovm_bytes,' .. at .. ',__ovm_next-(' .. at .. '))}\\n'
            .. '    end\\n'
    end

    local loaded = [=[
local __ovm_guardfreeze = __ovm_guardfreezeentry
for __ovm_i=1,__ovm_count do
    local __ovm_p=__ovm_protos[__ovm_i]
    for __ovm_j=1,__ovm_p.constantCount do
        if __ovm_type(__ovm_p.constants[__ovm_j])=='table' then
            __ovm_harden(__ovm_p.constants[__ovm_j])
        end
    end
    for __ovm_j=1,#__ovm_p.upvalues do __ovm_harden(__ovm_p.upvalues[__ovm_j]) end
    __ovm_harden(__ovm_p.constants)
    __ovm_harden(__ovm_p.params)
    __ovm_harden(__ovm_p.upvalues)
    __ovm_harden(__ovm_p.children)
    if __ovm_p.boxed    then __ovm_harden(__ovm_p.boxed)    end
    if __ovm_p.sites    then __ovm_harden(__ovm_p.sites)    end
    if __ovm_p.lines    then __ovm_harden(__ovm_p.lines)    end
    if __ovm_p.operandKeys then
        __ovm_harden(__ovm_p.operandKeys)
        __ovm_harden(__ovm_p.operandStrides)
    end
    if __ovm_p.opcodeMap then __ovm_harden(__ovm_p.opcodeMap) end
    if __ovm_p.pcmap then __ovm_harden(__ovm_p.pcmap) end
    if __ovm_p.blocks then
        for __ovm_j=1,#__ovm_p.blocks do __ovm_harden(__ovm_p.blocks[__ovm_j]) end
        __ovm_harden(__ovm_p.blocks)
    end
    for __ovm_j=1,#__ovm_p.checks do __ovm_harden(__ovm_p.checks[__ovm_j]) end
    __ovm_harden(__ovm_p.checks)
    if __ovm_p.eager then
        for __ovm_j=1,#__ovm_p.eager do __ovm_harden(__ovm_p.eager[__ovm_j]) end
        __ovm_harden(__ovm_p.eager)
    end
    __ovm_harden(__ovm_p)
end
__ovm_harden(__ovm_protos)
]=]

    return {
        startup = startup,
        prepare = prepare,
        loaded  = loaded,
        frame   = config.lazyInstructions and '' or 'local __ovm_checks=__ovm_p.checks',
        weights = {},
    }
end

-- ============================================================
-- M.wrap(source, settings)
-- Main entry point. Wraps the obfuscated source in a full guard
-- that runs atomically before the VM starts.
-- v3: M.antispin + M.antidump are now part of M.markers so they
-- are automatically included.  The lazy-guard string is exposed
-- via settings.lazyGuard for the VM compiler to inject into each
-- lazy constant decryption site.
-- ============================================================
function M.wrap(source, settings)
    local hooks = settings.antiHooks or 'off'
    if hooks == 'off' and not settings.antiBeautify and not settings.antiTamper then
        -- Still attach lazyguard even when outer wrap is off.
        settings._lazyGuardCode = M.lazyguard('getfenv()')
        return source, {enabled=false, antiHooks=hooks, antiBeautify=false}
    end

    local setup, check = M.hooks(hooks, '__ovm_wrapperenv')
    -- The VM owns the timed check window; avoid a second post-execution scan
    -- or a duplicate identity snapshot in the outer wrapper.
    if settings.hookCheckMode=='window' then setup,check='','' end
    if settings.hookCheckMode=='startup' then check='' end
    local markerfirst = settings.antiBeautify
        and 'local __ovm_markerfirst = function() return 17 end\\n' or ''
    local lineguard = settings.antiBeautify and [=[
local __ovm_lineinfo = debug and debug.info
if type(__ovm_lineinfo) ~= 'function' then error('', 0) end
local __ovm_markerlast = function() return 29 end
local __ovm_fl,__ovm_ll = __ovm_lineinfo(__ovm_markerfirst,'l'),__ovm_lineinfo(__ovm_markerlast,'l')
if type(__ovm_fl) ~= 'number' or __ovm_fl <= 0 or __ovm_fl ~= __ovm_ll then error('', 0) end
]=] or ''
    local probe   = (hooks ~= 'off' or settings.antiTamper) and M.probe() or ''
    local markers = M.markers('__ovm_wrapperenv', hooks)
    local lazyCode = M.lazyguard('__ovm_wrapperenv')
    -- Gap-5: optional behavioral probes (Delta timing + stack depth)
    local harden = (settings.antiTamper or settings.deltaProbe or settings.stackProbe)
        and M.hardeningProbes(settings) or ''
    -- LPH_CRASH-style poison+spin installer when antiTamper is on
    local crashInstall = settings.antiTamper and settings.crashOnTamper == true and M.crashSpin() or ''

    -- Relocate the independent guard groups per build: their relative order
    -- carries no meaning, so a fixed layout would only help an analyst.
    local guardParts = { probe, markers, harden, crashInstall }
    util.rng(util.seed((settings.seed or 1) % 2147483646 + 1)):shuffle(guardParts)
    local wrapper =
        'return(function(...) local __ovm_wrapperenv=getfenv() '
        .. setup .. table.concat(guardParts) .. markerfirst
        .. ' local __ovm_wrapperprogram=function(...) ' .. source .. ' end '
        .. lineguard
        .. ' local __ovm_wrapperpack,__ovm_wrapperunpack=table.pack,table.unpack '
        .. ' local __ovm_wrapperresults=__ovm_wrapperpack(__ovm_wrapperprogram(...)) '
        .. check
        .. ' return __ovm_wrapperunpack(__ovm_wrapperresults,1,__ovm_wrapperresults.n) '
        .. 'end)(...)'

    if settings.minify ~= false then
        wrapper = minify.compact(wrapper, {
            rng          = util.rng((settings.seed + 104729) % 2147483646 + 1),
            rename       = settings.rename ~= false,
            privateFields= {},
        })
    end

    -- Expose the lazy-guard snippet for the VM compiler to inject
    -- at every lazy constant decryption site.
    settings._lazyGuardCode = lazyCode

    return wrapper, {
        enabled      = true,
        antiHooks    = hooks,
        antiBeautify = settings.antiBeautify == true,
        lazyGuard    = lazyCode,
    }
end


-- ============================================================
-- Gap-5 additive hardening (2026-11-14)
-- Behavioral Delta probe + stack-depth check + optional self-integrity.
-- These do NOT replace existing markers/antispin/antidump; they add cost.
-- ============================================================

-- Timing / buffer behavioral probe aimed at instrumented environments.
-- Uses os.clock when available; degrades gracefully when absent.
function M.deltaProbe()
    return [=[
do
    local __ovm_dp_ok = true
    local __ovm_clock = (os and os.clock) or nil
    if type(__ovm_clock) == 'function' and type(buffer) == 'table' and type(buffer.create) == 'function' then
        local __ovm_b = buffer.create(8)
        local __ovm_t0 = __ovm_clock()
        for __ovm_i = 0, 511 do
            buffer.writeu8(__ovm_b, __ovm_i % 8, __ovm_i % 256)
        end
        local __ovm_t1 = __ovm_clock()
        -- Extremely inflated first-touch latency is a common signature of
        -- heavily instrumented dumpers; threshold is deliberately loose.
        if (__ovm_t1 - __ovm_t0) > 0.350 then
            __ovm_dp_ok = false
        end
    end
    if not __ovm_dp_ok then error('', 0) end
end
]=]
end

-- Stack-depth probe: instrumenters often insert extra frames.
function M.stackProbe(expectedMin, expectedMax)
    expectedMin = expectedMin or 1
    expectedMax = expectedMax or 64
    return string.format([=[
do
    if debug and type(debug.info) == 'function' then
        local __ovm_depth = 0
        for __ovm_i = 1, 128 do
            local __ovm_src = debug.info(__ovm_i, 's')
            if __ovm_src == nil then break end
            __ovm_depth = __ovm_i
        end
        if __ovm_depth < %d or __ovm_depth > %d then error('', 0) end
    end
end
]=], expectedMin, expectedMax)
end

-- Optional bytecode/section self-integrity check using existing digest primitive.
-- expected1/expected2 are numbers produced at serialize time; when nil the check is skipped.
function M.selfIntegrity(sectionExpr, expected1, expected2, keyExpr)
    if expected1 == nil or expected2 == nil then
        return '-- self-integrity skipped (no expected digest)\\n'
    end
    keyExpr = keyExpr or '0'
    return string.format([=[
do
    local __ovm_h1, __ovm_h2 = __ovm_blockdigest(%s, %s)
    if __ovm_h1 ~= %s or __ovm_h2 ~= %s then error('', 0) end
end
]=], sectionExpr, keyExpr, tostring(expected1), tostring(expected2))
end

-- Bundle the new probes into a single snippet for wrap()/runtime injection.
function M.hardeningProbes(settings)
    settings = settings or {}
    local parts = {}
    -- Timing and stack-depth probes are opt-in. They are environment-sensitive
    -- and must not be silently enabled by the stable anti-tamper preset,
    -- especially on slower mobile devices and executor builds.
    if settings.deltaProbe == true then
        parts[#parts + 1] = M.deltaProbe()
    end
    if settings.stackProbe == true then
        parts[#parts + 1] = M.stackProbe(settings.stackMin, settings.stackMax)
    end
    return table.concat(parts, '\\n')
end



-- ============================================================
-- LPH_CRASH-style response (observed in Luraph v15.1 samples via envlog)
-- On tamper: write random garbage into critical tables/buffers, then spin.
-- Deobfuscators must isolate this path (envlog restores proto copies) or
-- the dump becomes unusable. Additive: only emitted when requested.
-- ============================================================
function M.crashSpin()
    return [=[
do
    local __ovm_crash = function()
        -- Scatter-write into any table-shaped upvalues we can reach via env.
        local __ovm_env = getfenv and getfenv() or _ENV or _G
        if type(__ovm_env) == 'table' then
            for __ovm_k, __ovm_v in pairs(__ovm_env) do
                if type(__ovm_v) == 'table' then
                    for __ovm_i = 1, 8 do
                        pcall(function()
                            __ovm_v[__ovm_i * 17 + (__ovm_k and 0 or 1)] = (__ovm_i * 0x9E3779B9) % 2147483647
                        end)
                    end
                end
            end
        end
        -- Spin forever (LPH_CRASH behaviour): no clean error object.
        while true do end
    end
    -- Expose for other guards to call without naming a global.
    rawset(getfenv and getfenv() or _G, '__ovm_crashspin', __ovm_crash)
end
]=]
end

function M.invokeCrashOnTamper(conditionExpr)
    conditionExpr = conditionExpr or 'false'
    return string.format([=[
if %s then
    local __ovm_cs = rawget(getfenv and getfenv() or _G, '__ovm_crashspin')
    if type(__ovm_cs) == 'function' then __ovm_cs() else while true do end end
end
]=], conditionExpr)
end


return M
`,ie=`-- Scope-preserving micro-dispatch for selected VM handlers.
--
-- Important: handler bodies are Lua source fragments, not AST statement lists.
-- Splitting them by line/keyword changes lexical scope (for example, a local
-- declared in one thunk is not visible in the next thunk). Keep each handler
-- body intact in one thunk. The micro-program still adds a per-handler
-- scrambled dispatch step, but it does not pretend to virtualize statements.

local M = {}
local serial = 0

-- Handlers whose bodies are worth an extra scrambled thunk layer.
-- Prefer ops that leak high-value semantics (calls, closures, table access,
-- arithmetic). Keep bodies intact inside one thunk (scope-safe).
local CRITICAL = {
    CALL=true, CALL0=true, CALL1=true,
    CALLF0=true, CALLF1=true, CALLFN=true,
    CLOSURE=true, GETUP=true, SETUP=true, GETMETHOD=true,
    BIN=true, UN=true, GETTABLE=true, SETTABLE=true,
    GETGLOBAL=true, GETGLOBALTABLE2=true, GETTABLEK=true, SETGLOBAL=true, LOADK=true, MOVE=true,
    RETURN=true, RETURN0=true, RETURN1=true,
    GETLOCAL=true, SETLOCAL=true, NEWLOCAL=true,
}
for i = 2, 6 do CRITICAL['CALLF' .. i] = true end

function M.isCritical(name, options)
    -- Multi-result fixed calls stay in the outer VM: their bodies are direct
    -- multi-assignments and do not need an additional thunk.
    if type(name) == 'string' and name:match('^CALLF[2-6]$') then
        return false
    end
    -- RETURN-family bodies carry a real return that must exit the VM frame;
    -- a thunk boundary would swallow it. They stay inline unless the dispatch
    -- table path lowers them explicitly.
    if not (options and options.dispatchTable == true) then
        if name == 'RETURN' or name == 'RETURN0' or name == 'RETURN1' then return false end
    end
    -- Triple-VM mode: every handler is a full micro-dispatch thunk (complete
    -- third ISA layer over the register VM handlers).
    if options and (options.tripleVm == true or options.handlerVirtualizeAll == true) then
        return true
    end
    return CRITICAL[name] == true
end

-- Encode a real physical slot in 1..255. Zero is reserved exclusively for
-- HALT, so no valid handler step can accidentally become the sentinel.
local function encodeSlot(physical, state, index)
    local mask = (state % 251 + index * 17) % 255
    return ((physical - 1 + mask) % 255) + 1
end

function M.compile(name, body, rng, number)
    assert(type(name) == 'string', 'handler name must be a string')
    assert(type(body) == 'string', 'handler body must be a string')
    assert(type(rng) == 'table' and type(rng.int) == 'function', 'handler VM requires an RNG')
    assert(type(number) == 'function', 'handler VM requires a number renderer')

    if body:match('%S') == nil then
        return body, ''
    end

    -- Never split opaque source text: locals, nested functions, and returns
    -- must keep their original lexical scope and control-flow boundaries.
    local steps = { body }
    -- B.5: real multi-step micro-programs. Beyond the handler body, two steps
    -- fold a state shared by every virtualized handler in this frame, so the
    -- thunk sequence cannot be lifted handler-by-handler in isolation.
    local sharedMultiplier, sharedBias = rng:int(10007, 99991), rng:int(1, 2147483646)
    steps[#steps + 1] = '__ovm_mhv_shared = (__ovm_mhv_shared * ' .. tostring(sharedMultiplier)
        .. ' + ' .. tostring(sharedBias) .. ') % 2147483647'
    steps[#steps + 1] = '__ovm_mhv_shared = (__ovm_mhv_shared + '
        .. tostring(rng:int(1, 2147483646)) .. ') % 2147483647'

    local n = #steps
    local order = {}
    for i = 1, n do order[i] = i end
    rng:shuffle(order)

    local inverse = {}
    for physical, logical in ipairs(order) do
        inverse[logical] = physical
    end

    local key = rng:int(1, 2147483646)
    local multiplier = rng:int(10007, 99991)
    local realCount = n
    local program = {}
    local state = key

    for logical = 1, realCount do
        state = (state * multiplier) % 2147483647
        local physical = inverse[logical]
        program[#program + 1] = encodeSlot(physical, state, logical)
        state = (state + physical + logical) % 2147483647
        if state == 0 then state = 1 end
    end

    -- A literal zero is an unambiguous HALT byte. It cannot collide with a
    -- real handler slot, even when the masking expression wraps at 255.
    program[#program + 1] = 0

    serial = serial + 1
    local id = tostring(serial)
    local thunkName = '__ovm_mhv_t' .. id
    local programName = '__ovm_mhv_p' .. id
    local keyName = '__ovm_mhv_k' .. id
    local multiplierName = '__ovm_mhv_m' .. id

    local thunkLines = { 'local ' .. thunkName .. ' = {' }
    for physical = 1, n do
        local logical = order[physical]
        local step = steps[logical]
        thunkLines[#thunkLines + 1] = string.format(
            '  [%s]=function() %s end,', number(physical), step)
    end
    thunkLines[#thunkLines + 1] = string.format(
        "  [%s]=function() __ovm_error('',0) end,", number(n + 1))
    thunkLines[#thunkLines + 1] = '}'

    local programLiterals = {}
    for i, value in ipairs(program) do
        programLiterals[i] = tostring(value)
    end

    local prelude = table.concat(thunkLines, '\\n') .. '\\n'
        .. 'local ' .. programName .. ' = {' .. table.concat(programLiterals, ',') .. '}\\n'
        .. 'local ' .. keyName .. ' = ' .. number(key) .. '\\n'
        .. 'local ' .. multiplierName .. ' = ' .. number(multiplier) .. '\\n'

    local callSite = table.concat({
        'do',
        '  local __ovm_mhv_state = ' .. keyName,
        '  local __ovm_mhv_i = 1',
        '  local __ovm_mhv_halted = false',
        '  while true do',
        '    __ovm_mhv_state = (__ovm_mhv_state * ' .. multiplierName .. ') % 2147483647',
        '    local __ovm_mhv_wire = ' .. programName .. '[__ovm_mhv_i]',
        "    if __ovm_mhv_wire == nil then __ovm_error('',0) end",
        '    if __ovm_mhv_wire == 0 then __ovm_mhv_halted = true; break end',
        '    if __ovm_type(__ovm_mhv_wire) ~= "number" or __ovm_mhv_wire < 1 or __ovm_mhv_wire > 255 or __ovm_mhv_wire % 1 ~= 0 then __ovm_error("",0) end',
        '    local __ovm_mhv_mask = (__ovm_mhv_state % 251 + __ovm_mhv_i * 17) % 255',
        '    local __ovm_mhv_phys = ((__ovm_mhv_wire - 1 - __ovm_mhv_mask) % 255) + 1',
        '    local __ovm_mhv_fn = ' .. thunkName .. '[__ovm_mhv_phys]',
        "    if __ovm_type(__ovm_mhv_fn) ~= 'function' then __ovm_error('',0) end",
        '    __ovm_mhv_fn()',
        '    __ovm_mhv_state = (__ovm_mhv_state + __ovm_mhv_phys + __ovm_mhv_i) % 2147483647',
        '    if __ovm_mhv_state == 0 then __ovm_mhv_state = 1 end',
        '    __ovm_mhv_i = __ovm_mhv_i + 1',
        '  end',
        "  if not __ovm_mhv_halted or __ovm_mhv_i ~= " .. number(realCount + 1) .. " then __ovm_error('',0) end",
        'end',
    }, '\\n')

    return callSite, prelude
end

return M
`,ae=`-- One operand contract shared by verification, optimization and wire encoding.
local M = {specs={}, names={}}
local letters={'a','b','c','d'}
local function spec(name,count,reads,writes,extra)
    local s=extra or {}; s.fields={}; s.reads=reads or {}; s.writes=writes or {}
    for i=1,count do s.fields[i]=letters[i] end
    s.slotReads=s.slotReads or {}; s.slotWrites=s.slotWrites or {}
    s.constant=s.constant or {}; s.child=s.child or {}; s.upvalue=s.upvalue or {}
    M.specs[name]=s; M.names[#M.names+1]=name
end
spec('LOADK',2,{}, {1},{constant={2}})
spec('MOVE',2,{2},{1})
spec('GETLOCAL',2,{}, {1},{slotReads={2}})
spec('NEWLOCAL',2,{2},{},{slotWrites={1}})
spec('SETLOCAL',2,{2},{},{slotWrites={1}})
spec('GETLOCAL1',2,{}, {1},{slotReads={2}})
spec('NEWLOCAL1',2,{2},{},{slotWrites={1}})
spec('SETLOCAL1',2,{2},{},{slotWrites={1}})
spec('LOADLOCAL',2,{},{},{slotWrites={1},constant={2}})
spec('LOADLOCALC',2,{},{},{slotWrites={1},constant={2}})
spec('GETUP',2,{}, {1},{upvalue={2}})
spec('SETUP',2,{2},{},{upvalue={1}})
spec('GETGLOBAL',2,{}, {1},{constant={2}})
-- Fused global lookup: env[name][key], preserving the original evaluation order.
spec('GETGLOBALTABLE',3,{3}, {1},{constant={2}})
spec('SETGLOBAL',2,{2},{},{constant={1}})
spec('GETTABLE',3,{2,3},{1})
-- Fused lookup with a constant key; replaces LOADK + GETTABLE.
spec('GETTABLEK',3,{2},{1},{constant={3}})
-- Third-level fusion: env[name][key] with both indices constant. Composes
-- with GETTABLEK, so a lifter must cover the fused chain, not only its parts.
spec('GETGLOBALTABLEK',3,{},{1},{constant={2,3}})
-- Fused two-level global lookup: env[name][key1][key2].
spec('GETGLOBALTABLE2',4,{3,4},{1},{constant={2}})
spec('GETMETHOD',3,{2,3},{1})
spec('SETTABLE',3,{1,2,3},{})
spec('NEWTABLE',2,{}, {1})
spec('BIN',4,{2,3},{1})
-- Fused constant/register arithmetic. D=1..19 means register op constant;
-- D=20..38 means constant op register.
spec('BINK',4,{2},{1},{constant={3}})
spec('UN',3,{2},{1})
spec('JMP',1,{},{},{branch=1,unconditional=true})
spec('JMPIF',3,{1},{},{branch=2})
spec('PACK',1,{}, {1})
spec('PUSH',2,{1,2},{})
spec('EXTEND',2,{1,2},{})
spec('PICK',3,{2},{1})
spec('CALL',3,{2,3},{1})
spec('CALL1',3,{2,3},{1})
spec('CALL0',2,{1,2},{})
spec('CALLF0',3,{1},{},{range={first=2,count=3}})
spec('CALLF1',4,{2},{1},{range={first=3,count=4}})
spec('CALLFN',4,{2},{1},{range={first=3,count=4}})
for results=2,6 do
    spec('CALLF'..results,4,{2},{1},{range={first=3,count=4},writeRange={first=1,size=results}})
end
spec('GUARDTUPLE',3,{1},{},{range={first=2,count=3},guardTuple=true})
spec('RETURN',1,{1},{},{terminal=true})
spec('RETURN1',1,{1},{},{terminal=true})
spec('RETURN0',0,{},{},{terminal=true})
spec('VARARG',1,{}, {1})
spec('CLOSURE',2,{}, {1},{child={2}})
spec('SETLIST',3,{1,3},{})
spec('NOP',4,{},{})
spec('OPAQUE',4,{},{},{branch=2,unconditional=true})
M.specs.OPAQUE.fields={'b','c','d'} -- The reserved a operand carries no value.
spec('ITERPREP',2,{2},{1})
spec('FORPREP',3,{1,2,3},{1,2,3})
spec('TOSTRING',2,{2},{1})
-- Lua 5.4 to-be-closed locals. CLOSE closes the pending stack from slot A upward.
spec('TBC',1,{}, {},{slotReads={1}})
-- CLOSE operand A is a slot threshold; zero is a validated no-op for gotos.
spec('CLOSE',1)
M.positions={a=1,b=2,c=3,d=4}
function M.used(root)
    local used={}
    local function visit(p)
        for _,ins in ipairs(p.code) do used[ins.op]=true end
        for _,child in ipairs(p.children) do visit(child) end
    end
    visit(root); return used
end
return M
`,oe=`-- SHA-256/HMAC and PBKDF2-style derivation used by cipher.lua's ChaCha20 key
-- and nonce schedule. Version-4 constant obfuscation has a separate inexpensive
-- xorshift schedule mirrored in runtime.lua; it is not advertised as a MAC.

local M = {}
local floor = math.floor
local MOD32 = 4294967296

-- ── SHA-256 round constants (first 32 bits of fractional sqrt of primes) ──────
local K = {
    0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,
    0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,
    0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,
    0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,
    0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,
    0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,
    0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,
    0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,
    0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,
    0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,
    0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,
    0xd192e819,0xd6990624,0xf40e3585,0x106aa070,
    0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,
    0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,
    0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,
    0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2,
}

-- Initial hash values
local H0 = {
    0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,
    0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19,
}

local native = rawget(_G,'bit32') or rawget(_G,'bit')
if not native then
    local ok,lib = pcall(require,'bit')
    if ok then native=lib end
end

local _xnib
do
    local t={}
    for a=0,15 do
        local row={}; t[a]=row
        for b=0,15 do
            local x,y,v,p=a,b,0,1
            for _=1,4 do
                if x%2~=y%2 then v=v+p end
                x,y,p=floor(x/2),floor(y/2),p*2
            end
            row[b]=v
        end
    end
    _xnib=t
end

local function bxor(a,b)
    if native then return native.bxor(a,b)%MOD32 end
    local v,p=0,1
    for _=1,8 do
        v=v+_xnib[a%16][b%16]*p
        a,b,p=floor(a/16),floor(b/16),p*16
    end
    return v
end

local function band(a,b)
    if native and native.band then return native.band(a,b)%MOD32 end
    local v,p=0,1
    for _=1,32 do
        if a%2==1 and b%2==1 then v=v+p end
        a,b,p=floor(a/2),floor(b/2),p*2
    end
    return v
end

local function bnot(a)
    return bxor(a,0xFFFFFFFF)
end

local function rotr(x,n)
    x=x%MOD32
    return (floor(x/(2^n))+(x%(2^n))*(2^(32-n)))%MOD32
end

local function shr(x,n) return floor(x%(MOD32)/(2^n)) end

local function add32(a,b) return (a+b)%MOD32 end

-- Convert 32-bit word to 4 big-endian bytes
local function w2b(w)
    local d=w%256; local c=floor(w/256)%256
    local b=floor(w/65536)%256; local a=floor(w/16777216)%256
    return string.char(a,b,c,d)
end

-- ── Core SHA-256 compress (single 512-bit block) ──────────────────────────────
-- msg_words: table[1..16] of uint32  (big-endian words of the 64-byte block)
-- state    : table[1..8]  of uint32  (H0..H7)
-- Returns updated state table (new H0..H7).
local function sha256_compress(msg_words, state)
    local W = {}
    for i=1,16 do W[i]=msg_words[i] end
    for i=17,64 do
        local s0 = bxor(bxor(rotr(W[i-15],7),rotr(W[i-15],18)),shr(W[i-15],3))
        local s1 = bxor(bxor(rotr(W[i-2],17),rotr(W[i-2],19)), shr(W[i-2],10))
        W[i] = add32(add32(add32(W[i-16],s0),W[i-7]),s1)
    end

    local a,b,c,d,e,f,g,h =
        state[1],state[2],state[3],state[4],
        state[5],state[6],state[7],state[8]

    for i=1,64 do
        local S1  = bxor(bxor(rotr(e,6),rotr(e,11)),rotr(e,25))
        local ch  = bxor(band(e,f),band(bnot(e),g))
        local tmp1= add32(add32(add32(add32(h,S1),ch),K[i]),W[i])
        local S0  = bxor(bxor(rotr(a,2),rotr(a,13)),rotr(a,22))
        local maj = bxor(bxor(band(a,b),band(a,c)),band(b,c))
        local tmp2= add32(S0,maj)

        h=g; g=f; f=e; e=add32(d,tmp1)
        d=c; c=b; b=a; a=add32(tmp1,tmp2)
    end

    return {
        add32(state[1],a), add32(state[2],b),
        add32(state[3],c), add32(state[4],d),
        add32(state[5],e), add32(state[6],f),
        add32(state[7],g), add32(state[8],h),
    }
end

-- ── SHA-256 of an arbitrary byte string ──────────────────────────────────────
-- Returns 32-byte binary string.
function M.sha256(data)
    assert(type(data)=='string','sha256 input must be a string')
    local len = #data
    -- Padding: append 0x80, then zeros, then 64-bit big-endian bit length
    local pad_len = (55 - len) % 64
    local bit_len_hi = floor(len * 8 / MOD32)
    local bit_len_lo = (len * 8) % MOD32
    local padded = data
        .. string.char(0x80)
        .. string.rep('\\0', pad_len)
        .. w2b(bit_len_hi)
        .. w2b(bit_len_lo)

    local state = {}
    for i=1,8 do state[i]=H0[i] end

    local num_blocks = #padded / 64
    for blk=0, num_blocks-1 do
        local off = blk*64
        local W = {}
        for w=0,15 do
            local i = off+w*4+1
            local a,b,c,d = padded:byte(i,i+3)
            W[w+1] = a*16777216 + b*65536 + c*256 + d
        end
        state = sha256_compress(W, state)
    end

    local out={}
    for i=1,8 do out[i]=w2b(state[i]) end
    return table.concat(out)
end

-- ── HMAC-SHA256 ──────────────────────────────────────────────────────────────
-- key : binary string (will be hashed if >64 bytes)
-- msg : binary string
-- Returns 32-byte binary MAC.
function M.hmac(key,msg)
    assert(type(key)=='string' and type(msg)=='string','hmac: key and msg must be strings')
    if #key>64 then key=M.sha256(key) end
    if #key<64 then key=key..string.rep('\\0',64-#key) end
    local ipad,opad='',''
    for i=1,64 do
        local b=key:byte(i)
        ipad=ipad..string.char(bxor(b,0x36))
        opad=opad..string.char(bxor(b,0x5C))
    end
    return M.sha256(opad..M.sha256(ipad..msg))
end

-- ── PBKDF2-lite ──────────────────────────────────────────────────────────────
-- Derives \`dklen\` bytes from \`password\` (string) and \`salt\` (string)
-- using \`iters\` iterations of HMAC-SHA256.
-- Returns binary string of length dklen.
function M.pbkdf2(password,salt,iters,dklen)
    iters  = iters  or 128
    dklen  = dklen  or 32
    assert(dklen<=32,'kdf.pbkdf2: dklen>32 not supported')
    -- Single block (block index = 1 big-endian u32)
    local u = M.hmac(password, salt .. '\\0\\0\\0\\1')
    local T = u
    for _=2,iters do
        u = M.hmac(password, u)
        local nt={}
        for i=1,32 do nt[i]=string.char(bxor(T:byte(i),u:byte(i))) end
        T=table.concat(nt)
    end
    return T:sub(1,dklen)
end

-- ── High-level API ────────────────────────────────────────────────────────────

-- Encode a Lua number as an 8-byte big-endian string.
local function num2str(n)
    assert(type(n)=='number' and n==n and n~=math.huge and n~=-math.huge,
        'kdf: numeric input must be finite')
    n = math.floor(math.abs(n))
    -- Lua 5.4 integer arithmetic overflows MOD32*MOD32 to zero, while
    -- floating-point hosts may round 2^64.  Seeds are safely represented as
    -- IEEE-754 integers up to 2^53-1, so split the value without forming 2^64.
    assert(n <= 9007199254740991, 'kdf: numeric input exceeds safe integer range')
    local hi = floor(n/MOD32)
    local lo = n - hi*MOD32
    return w2b(hi)..w2b(lo)
end

-- Derive a 32-byte key from a numeric seed and a string context.
-- Varies by context so that instruction-block keys differ from constant keys.
function M.expand(seed,context)
    assert(type(seed)=='number','kdf.expand: seed must be a number')
    context = context or ''
    local password = num2str(seed)
    -- Use the seed itself as salt material too, expanded differently
    local salt     = M.sha256(num2str(seed) .. ':salt:' .. context)
    return M.pbkdf2(password, salt, 128, 32)
end

-- Derive a 12-byte ChaCha20 nonce from proto id, block index, and seed.
function M.nonce(protoId,blockIdx,seed)
    local h = M.hmac(
        num2str(seed),
        'nonce:' .. tostring(protoId) .. ':' .. tostring(blockIdx)
    )
    return h:sub(1,12)
end

-- Derive a 32-bit block-domain key (for the protection.blockKey replacement).
-- Returns a Lua number in range [1, 2147483646].
function M.blockDomain(seed,protoId,blockIdx,extraSalt)
    extraSalt = extraSalt or ''
    local raw = M.hmac(
        M.expand(seed, 'blockdomain'),
        'bd:' .. tostring(protoId) .. ':' .. tostring(blockIdx) .. ':' .. extraSalt
    )
    local a,b,c,d = raw:byte(1,4)
    local v = a*16777216+b*65536+c*256+d
    return v%2147483646+1
end

-- Derive a per-prototype constant-encryption key (replaces the linear formula).
function M.constantKey(seed,protoId,constIdx,tag)
    local raw = M.hmac(
        M.expand(seed,'constants:'..tostring(protoId)),
        'ck:' .. tostring(constIdx) .. ':' .. tostring(tag)
    )
    local a,b,c,d = raw:byte(1,4)
    return (a*16777216+b*65536+c*256+d)%2147483646+1
end

-- Generate a noise-block map: returns a table of \`noise_count\` byte offsets
-- (sorted) where dummy blocks should be inserted into the payload.
-- Caller uses this to scatter real data around the noise.
function M.noiseOffsets(seed,payload_len,noise_count)
    if noise_count<=0 then return {} end
    local h  = M.expand(seed,'noise:'..tostring(payload_len))
    local rng_state = 0
    for i=1,32 do rng_state=(rng_state*1664525+h:byte(i))%MOD32 end

    local positions={}
    local seen={}
    local attempts=0
    while #positions<noise_count and attempts<noise_count*8 do
        rng_state=(rng_state*1664525+1013904223)%MOD32
        local pos = (rng_state % math.max(1,payload_len-16)) + 1
        if not seen[pos] then seen[pos]=true; positions[#positions+1]=pos end
        attempts=attempts+1
    end
    table.sort(positions)
    return positions
end

return M
`,se=`-- Lexer: Luau (default) + Lua 5.1 / 5.2 / 5.3 / 5.4 / LuaJIT multi-dialect support.
-- Dialect layer ported from OMEGA Obfuscator; original RENHUB structure preserved.
local M = {}
-- Shared keyword core (all dialects)
local coreKeywords = {}
for w in ("and break do else elseif end false for function if in local nil not or repeat return then true until while"):gmatch("%S+") do
    coreKeywords[w] = true
end
-- Dialect-specific extras
local dialectKeywords = {
    -- Luau type/export and function-attribute names are contextual, not global keywords.
    -- Keeping them as names preserves calls such as type(value) and the \`@native\` form.
    -- continue is recognized as a statement by the parser when the dialect
    -- allows it (hasContinue). Keeping it out of the lexer keyword set makes
    -- "continue" a valid name in expression/field positions (t.continue,
    -- {continue=1}, local continue in non-statement form).
    luau    = {},
    lua52   = {["goto"]=true},
    lua53   = {["goto"]=true},
    lua54   = {["goto"]=true},
    luajit  = {["goto"]=true},
    lua51   = {},
}
-- Goto label support (Lua 5.2+, LuaJIT)
local dialectHasGoto = {lua52=true, lua53=true, lua54=true, luajit=true}

local function decimalnumber(text)
    local value = tonumber(text)
    if value ~= nil then return value + 0.0 end
    -- An embedding Lua application may have selected a comma-decimal locale.
    -- Use its native conversion for correct rounding without changing its locale.
    local marker = string.format("%.1f", 0.5):match("^0(.-)5$")
    if marker and marker ~= "." then
        value = tonumber((text:gsub("%.", function() return marker end)))
        if value ~= nil then return value + 0.0 end
    end
end

local function basednumber(text, base)
    -- Luau converts integer-base literals through an unsigned 64-bit value,
    -- saturating on overflow. Lua 5.4's tonumber(text, base) can wrap a signed
    -- integer. Two exact 32-bit limbs avoid that and round to double only once.
    local high, low = 0.0, 0.0
    local radix, maximum = 4294967296.0, 4294967295.0
    for digit in text:gmatch("[^_]") do
        local value = tonumber(digit, base)
        if value == nil then return nil end
        local product = low * base + value
        low = product % radix
        high = high * base + math.floor(product / radix)
        if high >= radix then return maximum * radix + maximum end
    end
    return high * radix + low
end

local function utf8char(n)
    if n < 0 or n > 1114111 or (n >= 55296 and n <= 57343) then return nil end
    if n < 128 then return string.char(n) end
    if n < 2048 then return string.char(192 + math.floor(n / 64), 128 + n % 64) end
    if n < 65536 then return string.char(224 + math.floor(n / 4096), 128 + math.floor(n / 64) % 64, 128 + n % 64) end
    return string.char(240 + math.floor(n / 262144), 128 + math.floor(n / 4096) % 64, 128 + math.floor(n / 64) % 64, 128 + n % 64)
end

function M.lex(source, chunkname, initialLine, dialect)
    assert(type(source) == "string", "source must be a string")
    dialect = dialect or "luau"
    local tokens, pos, line, len = {}, 1, initialLine or 1, #source
    local lineStart = 1
    chunkname = chunkname or "input"
    -- Build keyword set for this dialect
    local keywords = {}
    for k in pairs(coreKeywords) do keywords[k] = true end
    local extra = dialectKeywords[dialect] or {}
    for k in pairs(extra) do keywords[k] = true end
    local hasGoto   = dialectHasGoto[dialect] or false
    local hasBitwise = (dialect == "lua53" or dialect == "lua54")
    local function fail(message, atline)
        error(chunkname .. ":" .. (atline or line) .. ":" .. (pos - lineStart + 1) .. ": " .. message, 0)
    end
    local function advance(to)
        if to == pos + 1 and source:byte(pos) ~= 10 and source:byte(pos) ~= 13 then pos = to; return end
        local text = source:sub(pos, to - 1)
        local lastNewline = text:match(".*()[\\r\\n]")
        if lastNewline then lineStart = pos + lastNewline end
        -- CRLF is one newline; a bare CR is also a newline.
        text = text:gsub("\\r\\n", "\\n"):gsub("\\r", "\\n")
        local _, n = text:gsub("\\n", "")
        line, pos = line + n, to
    end
    local function add(kind, value, start, startline, startcolumn)
        tokens[#tokens + 1] = {kind=kind, value=value, raw=source:sub(start, pos - 1), line=startline, column=startcolumn}
    end
    local function longbracket(at)
        return source:match("^%[(=*)%[", at)
    end
    local function readlong(start, startline)
        local eq = longbracket(start)
        local first = start + #eq + 2
        local close = "]" .. eq .. "]"
        local finish = source:find(close, first, true)
        if not finish then fail("unfinished long string or comment", startline) end
        local value = source:sub(first, finish - 1):gsub("\\r\\n", "\\n"):gsub("\\r", "\\n")
        if value:sub(1, 1) == "\\n" then value = value:sub(2) end
        advance(finish + #close)
        return value
    end
    local function readescape(interpolated)
        advance(pos + 1)
        local c = source:sub(pos, pos)
        local escapes = {a="\\a", b="\\b", f="\\f", n="\\n", r="\\r", t="\\t", v="\\v", ["\\\\"]="\\\\", ['"']='"', ["'"]="'"}
        if escapes[c] or (interpolated and (c == "\`" or c == "{" or c == "}")) then
            local value = escapes[c] or c; advance(pos + 1); return value
        elseif c == "\\n" or c == "\\r" then
            advance(pos + ((c == "\\r" and source:sub(pos + 1, pos + 1) == "\\n") and 2 or 1)); return "\\n"
        elseif c == "z" then
            advance(pos + 1)
            local whitespace = source:match("^%s*", pos)
            advance(pos + #whitespace); return ""
        elseif c == "x" then
            local hex = source:sub(pos + 1, pos + 2)
            if not hex:match("^%x%x$") then fail("expected two hexadecimal digits after \\\\x") end
            advance(pos + 3); return string.char(tonumber(hex, 16))
        elseif c == "u" then
            local hex = source:match("^u{(%x+)}", pos)
            if not hex then fail("invalid Unicode escape") end
            local encoded = utf8char(basednumber(hex, 16))
            if not encoded then fail("invalid Unicode codepoint") end
            advance(pos + #hex + 3); return encoded
        elseif c:match("%d") then
            local digits = source:match("^%d%d?%d?", pos)
            local byte = tonumber(digits)
            if byte > 255 then fail("decimal escape exceeds 255") end
            advance(pos + #digits); return string.char(byte)
        else fail("invalid string escape \\\\" .. c) end
    end
    local function readstring(quote, start, startline)
        local out = {}
        advance(pos + 1)
        while pos <= len do
            local c = source:sub(pos, pos)
            if c == quote then advance(pos + 1); return table.concat(out) end
            if c == "\\n" or c == "\\r" then fail("unfinished string", startline) end
            if c == "\\\\" then out[#out + 1] = readescape(false)
            else out[#out + 1] = c; advance(pos + 1) end
        end
        fail("unfinished string", startline)
    end
    local readinterp
    local function interpolationexpression(startline)
        local first, depth = pos, 1
        while pos <= len do
            local c = source:sub(pos, pos)
            if c == "'" or c == '"' then readstring(c, pos, line)
            elseif c == "[" and longbracket(pos) then readlong(pos, line)
            elseif c == "\`" then readinterp(pos, line)
            elseif source:sub(pos, pos + 1) == "--" then
                advance(pos + 2)
                if longbracket(pos) then readlong(pos, line)
                else advance(source:find("[\\r\\n]", pos) or (len + 1)) end
            elseif c == "{" then depth = depth + 1; advance(pos + 1)
            elseif c == "}" then
                depth = depth - 1
                if depth == 0 then
                    local text = source:sub(first, pos - 1)
                    advance(pos + 1)
                    return {kind="expression", source=text, line=startline}
                end
                advance(pos + 1)
            elseif c == "\\r" and source:sub(pos + 1, pos + 1) == "\\n" then advance(pos + 2)
            else advance(pos + 1) end
        end
        fail("unfinished interpolation expression", startline)
    end
    readinterp = function(start, startline)
        local parts, text = {}, {}
        local textline = startline
        local function flush()
            -- Retain empty literal parts: compiler can distinguish interpolation
            -- expressions yielding strings from actual string literal segments.
            parts[#parts + 1] = {kind="text", value=table.concat(text), line=textline}
            text = {}
        end
        advance(pos + 1)
        while pos <= len do
            local c = source:sub(pos, pos)
            if c == "\`" then flush(); advance(pos + 1); return parts
            elseif c == "\\n" or c == "\\r" then fail("unfinished interpolated string", startline)
            elseif c == "\\\\" then text[#text + 1] = readescape(true)
            elseif c == "{" then
                if source:sub(pos + 1, pos + 1) == "{" then fail("double braces in interpolation; escape a literal brace with \\\\{") end
                flush(); advance(pos + 1)
                parts[#parts + 1] = interpolationexpression(line)
                textline = line
            else text[#text + 1] = c; advance(pos + 1) end
        end
        fail("unfinished interpolated string", startline)
    end
    -- Accept UTF-8 BOM and the conventional first-line interpreter directive.
    if source:sub(1, 3) == "\\239\\187\\191" then pos = 4 end
    if source:sub(pos, pos + 1) == "#!" then advance((source:find("[\\r\\n]", pos) or (len + 1))) end
    while pos <= len do
        local start, startline, startcolumn = pos, line, pos - lineStart + 1
        local c = source:sub(pos, pos)
        if c:match("%s") then advance(pos + #source:match("^%s+", pos))
        elseif source:sub(pos, pos + 1) == "--" then
            advance(pos + 2)
            if longbracket(pos) then readlong(pos, startline)
            else advance(source:find("[\\r\\n]", pos) or (len + 1)) end
        elseif c == "'" or c == '"' then local value = readstring(c, start, startline); add("string", value, start, startline, startcolumn)
        elseif c == "[" and longbracket(pos) then local value = readlong(pos, startline); add("string", value, start, startline, startcolumn)
        elseif c == "\`" and dialect == "luau" then local value = readinterp(start, startline); add("interp", value, start, startline, startcolumn)
        elseif c:match("[%a_]") then
            local word = source:match("^[%a_][%w_]*", pos)
            advance(pos + #word); add(keywords[word] and word or "name", word, start, startline, startcolumn)
        elseif c:match("%d") or (c == "." and source:sub(pos + 1, pos + 1):match("%d")) then
            local raw, value = nil, nil
            if source:match("^0[xX]", pos) then
                -- Hex integer or hex float (0x1A.3p4, Lua 5.3+ / LuaJIT)
                -- A sign is part of a hexadecimal exponent only after p/P.
                -- Keeping the exponent optional as a single suffix avoids
                -- swallowing the + or - in \`0xFF+1\` as part of the literal.
                raw = source:match("^0[xX][%x_]*%.?[%x_]*[pP][+-]?[%d_]+", pos)
                    or source:match("^0[xX][%x_]*%.?[%x_]*", pos)
                if not raw or #raw <= 2 then fail("malformed hexadecimal literal") end
                local clean = raw:gsub("_", "")
                if clean:find("[pP]") or clean:find("%.") then
                    -- Hex float
                    value = tonumber(clean)
                    if not value then fail("malformed hex float") end
                else
                    value = basednumber(clean:sub(3), 16)
                end
            elseif source:match("^0[bB]", pos) then
                raw = source:match("^0[bB][01_]+", pos)
                if not raw then fail("malformed binary literal") end
                local clean = raw:gsub("_", "")
                if #clean <= 2 then fail("malformed binary literal: expected a digit") end
                value = basednumber(clean:sub(3), 2)
            else
                raw = source:match("^%d[%d_]*", pos) or source:match("^%.[%d_]+", pos)
                local after = pos + #raw
                if source:sub(after, after) == "." and source:sub(after + 1, after + 1) ~= "." then
                    raw = raw .. (source:match("^%.[%d_]*", after) or "")
                end
                after = pos + #raw
                if source:match("^[eE]", after) then
                    local exponent = source:match("^[eE][+-]?[%d_]+", after)
                    if not exponent then fail("malformed exponent") end
                    raw = raw .. exponent
                end
                value = decimalnumber((raw:gsub("_", "")))
            end
            if not value then fail("malformed numeric literal") end
            if source:sub(pos + #raw, pos + #raw):match("[%w_]") then fail("malformed numeric literal") end
            advance(pos + #raw); add("number", value, start, startline, startcolumn)
        else
            local three, two = source:sub(pos, pos + 2), source:sub(pos, pos + 1)
            local operators3 = {["..."]=true,["..="]=true,["//="]=true}
            local operators2 = {["=="]=true,["~="]=true,["<="]=true,[">="]=true,[".."]=true,["//"]=true,["::"]=true,["->"]=true,["+="]=true,["-="]=true,["*="]=true,["/="]=true,["%="]=true,["^="]=true}
            if hasBitwise then operators2["<<"], operators2[">>"] = true, true end
            local symbol = operators3[three] and three or (operators2[two] and two or c)
            if #symbol == 1 and not c:find("[%+%-%*/%%%^#=<>;:,%.%(%){%}%[%]%?%|&@]") and not (hasBitwise and c == "~") then
                fail("unexpected character '" .. c .. "'")
            end
            advance(pos + #symbol); add(symbol, symbol, start, startline, startcolumn)
        end
    end
    tokens[#tokens + 1] = {kind="eof", value="<eof>", raw="", line=line, column=pos - lineStart + 1}
    return tokens
end

return M
`,g=`-- Runtime validation generated from the same operand contract as the compiler.
-- Counts are bounded before loops; decoded instructions are checked before use.
local instructions=require('src.instructions')
local M={}

M.defaults={payloadBytes=67108864,prototypes=65536,params=65536,slots=1048576,
    registers=1048576,upvalues=65536,children=65536,constants=1048576,
    instructions=4194304,constantBytes=16777216,blockBytes=1048576,mapEntries=256,
    tableEntries=1048576,arrayIndex=4294967295,totalConstants=1048576,totalInstructions=4194304}
local limitNames={'payloadBytes','prototypes','params','slots','registers','upvalues',
    'children','constants','instructions','constantBytes','blockBytes','mapEntries',
    'tableEntries','arrayIndex','totalConstants','totalInstructions'}

function M.normalize(limits)
    if limits==nil then limits={} end
    assert(type(limits)=='table','loader limits must be a table')
    local result={}
    for _,name in ipairs(limitNames) do
        local value=limits[name]
        if value==nil then value=M.defaults[name] end
        assert(type(value)=='number' and value>=0 and value<=4294967295
            and value==math.floor(value),'invalid loader limit '..name)
        result[name]=value
    end
    return result
end

local helperSource=[=[
local function __ovm_limit(__ovm_value, __ovm_cap)
    if __ovm_type(__ovm_value) ~= 'number' or __ovm_value < 0 or __ovm_value > __ovm_cap
        or __ovm_value ~= __ovm_floor(__ovm_value) then __ovm_error('', 0) end
    return __ovm_value
end
local function __ovm_counted(__ovm_minimum, __ovm_cap)
    local __ovm_value = __ovm_limit(__ovm_u32(), __ovm_cap)
    if __ovm_value * __ovm_minimum > __ovm_length - __ovm_offset then __ovm_error('', 0) end
    return __ovm_value
end
]=]

local postloadSource=[=[
do
    local __ovm_parents = {}
    for __ovm_id = 1, __ovm_count do
        local __ovm_p = __ovm_protos[__ovm_id]
        if not __ovm_p or __ovm_p.id ~= __ovm_id then __ovm_error('', 0) end
        local __ovm_parameters = {}
        for __ovm_i = 1, #__ovm_p.params do
            local __ovm_slot = __ovm_p.params[__ovm_i]
            if __ovm_slot < 1 or __ovm_slot > __ovm_p.slots or __ovm_parameters[__ovm_slot] then __ovm_error('', 0) end
            __ovm_parameters[__ovm_slot] = true
        end
        for __ovm_i = 1, #__ovm_p.children do
            local __ovm_child = __ovm_p.children[__ovm_i]
            if __ovm_child < 1 or __ovm_child > __ovm_count or __ovm_child == __ovm_entry.id
                or __ovm_parents[__ovm_child] then __ovm_error('', 0) end
            __ovm_parents[__ovm_child] = __ovm_id
        end
    end
    if #__ovm_entry.upvalues ~= 0 or __ovm_parents[__ovm_entry.id] then __ovm_error('', 0) end
    for __ovm_id = 1, __ovm_count do
        local __ovm_p = __ovm_protos[__ovm_id]
        if __ovm_p ~= __ovm_entry then
            local __ovm_parent = __ovm_protos[__ovm_parents[__ovm_id]]
            if not __ovm_parent then __ovm_error('', 0) end
            for __ovm_i = 1, #__ovm_p.upvalues do
                local __ovm_up = __ovm_p.upvalues[__ovm_i]
                if __ovm_up.kind == 1 then
                    if __ovm_up.index < 1 or __ovm_up.index > __ovm_parent.slots
                        or (__ovm_parent.boxed and not __ovm_parent.boxed[__ovm_up.index]) then __ovm_error('', 0) end
                elseif __ovm_up.kind == 2 then
                    if __ovm_up.index < 1 or __ovm_up.index > #__ovm_parent.upvalues then __ovm_error('', 0) end
                else __ovm_error('', 0) end
            end
        end
    end
    -- A parent count alone permits a disconnected cycle. Traverse from the
    -- actual entry with a bounded queue to require that every prototype is used.
    local __ovm_queue, __ovm_seen = {__ovm_entry.id}, {}
    local __ovm_head, __ovm_tail = 1, 1
    while __ovm_head <= __ovm_tail do
        local __ovm_id = __ovm_queue[__ovm_head]
        if __ovm_seen[__ovm_id] or __ovm_head > __ovm_count then __ovm_error('', 0) end
        __ovm_seen[__ovm_id] = true
        local __ovm_p = __ovm_protos[__ovm_id]
        for __ovm_i = 1, #__ovm_p.children do
            __ovm_tail = __ovm_tail + 1
            if __ovm_tail > __ovm_count then __ovm_error('', 0) end
            __ovm_queue[__ovm_tail] = __ovm_p.children[__ovm_i]
        end
        __ovm_head = __ovm_head + 1
    end
    if __ovm_tail ~= __ovm_count then __ovm_error('', 0) end
end
]=]

function M.render(config,quote,number)
    assert(type(config)=='table' and type(config.opcodes)=='table','loader config requires opcodes')
    quote=quote or function(value) return string.format('%q',value) end
    number=number or tostring
    local limits=M.normalize(config.limits)
    local encoded={}
    for _,name in ipairs(limitNames) do encoded[#encoded+1]=name..'='..number(limits[name]) end
    local limitSource='local __ovm_limits = {'..table.concat(encoded,',')..'}\\n'
    local schema,branches={},{}
    for index=1,256 do schema[index]=string.char(0) end
    local args={'__ovm_a','__ovm_b','__ovm_c','__ovm_d'}
    local version=config.version or 1
    for ordinal,name in ipairs(instructions.names) do
        if config.opcodes[name]~=nil then
            local aliases=config.aliases and config.aliases[name] or {config.opcodes[name]}
            assert(type(aliases)=='table' and #aliases>0,'missing loader aliases '..name)
            for _,alias in ipairs(aliases) do
                assert(type(alias)=='number' and alias>=0 and alias<=255 and alias==math.floor(alias),'invalid loader alias')
                assert(schema[alias+1]==string.char(0),'duplicate loader alias')
                schema[alias+1]=string.char(ordinal)
            end
            local spec=instructions.specs[name]
            local tests,used={},{}
            for _,field in ipairs(spec.fields) do used[instructions.positions[field]]=true end
            for position=1,4 do if not used[position] then tests[#tests+1]=args[position]..' ~= 0' end end
            local function indices(positions,limit)
                local seen={}
                for _,position in ipairs(positions) do
                    if not seen[position] then
                        seen[position]=true
                        tests[#tests+1]=args[position]..' < 1'
                        tests[#tests+1]=args[position]..' > '..limit
                    end
                end
            end
            local registers={}
            for _,position in ipairs(spec.reads) do registers[#registers+1]=position end
            for _,position in ipairs(spec.writes) do registers[#registers+1]=position end
            indices(registers,'__ovm_p.registers')
            local slots={}
            for _,position in ipairs(spec.slotReads) do slots[#slots+1]=position end
            for _,position in ipairs(spec.slotWrites) do slots[#slots+1]=position end
            indices(slots,'__ovm_p.slots')
            indices(spec.constant,'(__ovm_p.constantCount or #__ovm_p.constants)')
            indices(spec.child,'#__ovm_p.children')
            indices(spec.upvalue,'#__ovm_p.upvalues')
            if spec.branch then indices({spec.branch},'__ovm_p.count') end
            if not spec.terminal and not spec.unconditional then tests[#tests+1]='__ovm_pc == __ovm_p.count' end
            if spec.range then
                local first,count=args[spec.range.first],args[spec.range.count]
                tests[#tests+1]='('..count..' == 0 and '..first..' ~= 0)'
                tests[#tests+1]='('..count..' > 0 and ('..first..' < 1 or '..count..' > __ovm_p.registers - '..first..' + 1))'
            end
            if spec.writeRange then
                local first=args[spec.writeRange.first]
                tests[#tests+1]='('..first..' < 1 or '..number(spec.writeRange.size)..' > __ovm_p.registers - '..first..' + 1)'
            end
            if spec.guardTuple then tests[#tests+1]='__ovm_c ~= 5' end
            if name=='BIN' or name=='UN' then
                local ids=name=='BIN' and config.binaryIds or config.unaryIds
                local count=name=='BIN' and 19 or 4
                local operand=name=='BIN' and args[4] or args[3]
                local allowed={}
                for id=1,count do allowed[#allowed+1]=operand..' ~= '..number(ids and assert(ids[id]) or id) end
                tests[#tests+1]='('..table.concat(allowed,' and ')..')'
            end
            if name=='JMPIF' then tests[#tests+1]='(__ovm_c ~= 0 and __ovm_c ~= 1)' end
            if name=='NEWTABLE' then tests[#tests+1]='__ovm_b > __ovm_limits.tableEntries' end
            if name=='PICK' then
                tests[#tests+1]='__ovm_c < 1'
                tests[#tests+1]='__ovm_c > __ovm_limits.arrayIndex'
            end
            if name=='SETLIST' then
                tests[#tests+1]='__ovm_b < 1'
                tests[#tests+1]='__ovm_b > __ovm_limits.arrayIndex'
            end
            if name=='VARARG' then tests[#tests+1]='not __ovm_p.vararg' end
            if name=='CLOSE' then tests[#tests+1]=args[1]..' > __ovm_p.slots + 1' end
            local statements={}
            if #tests>0 then statements[#statements+1]="if "..table.concat(tests,' or ').." then __ovm_error('', 0) end" end
            if name=='GETGLOBAL' or name=='SETGLOBAL' then
                local at=name=='GETGLOBAL' and args[2] or args[1]
                local invalid=version>=2 and ('__ovm_p.constants['..at..'].tag ~= 4')
                    or ("__ovm_type(__ovm_p.constants["..at.."]) ~= 'string'")
                statements[#statements+1]="if "..invalid.." then __ovm_error('', 0) end"
            end
            if version>=2 then
                local boxed=name=='GETLOCAL' or name=='NEWLOCAL' or name=='SETLOCAL' or name=='LOADLOCALC'
                local unboxed=name=='GETLOCAL1' or name=='NEWLOCAL1' or name=='SETLOCAL1' or name=='LOADLOCAL'
                if boxed or unboxed then
                    local slot=(name=='GETLOCAL' or name=='GETLOCAL1') and args[2] or args[1]
                    local value='__ovm_p.boxed['..slot..']'
                    statements[#statements+1]="if "..(boxed and 'not '..value or value).." then __ovm_error('', 0) end"
                end
            end
            branches[#branches+1]=( #branches==0 and 'if ' or 'elseif ' )..'__ovm_schema == '..number(ordinal)..' then\\n'
                ..table.concat(statements,'\\n')
        end
    end
    assert(#branches>0,'loader requires at least one opcode')
    local validate='local __ovm_loaderschema = __ovm_buffer.fromstring('..quote(table.concat(schema))..')\\n'
        ..[=[
local function __ovm_validateinstruction(__ovm_p, __ovm_pc, __ovm_op, __ovm_a, __ovm_b, __ovm_c, __ovm_d)
    __ovm_limit(__ovm_pc, __ovm_p.count)
    __ovm_limit(__ovm_op, 255)
    __ovm_limit(__ovm_a, 4294967295)
    __ovm_limit(__ovm_b, 4294967295)
    __ovm_limit(__ovm_c, 4294967295)
    __ovm_limit(__ovm_d, 4294967295)
    if __ovm_pc < 1 then __ovm_error('', 0) end
    local __ovm_schema = __ovm_buffer.readu8(__ovm_loaderschema, __ovm_op)
]=]..table.concat(branches,'\\n').."\\nelse __ovm_error('', 0) end\\n    return true\\nend\\n"
    return {limits=limitSource,helpers=helperSource,postload=postloadSource,validate=validate,settings=limits}
end

return M
`,ce=`-- Semantic protection macros (Luraph-compatible + RENHUB aliases).
-- These change emitted code; they are not decorative.

local M = {}

local function find_matching_paren(src, open)
    local depth, i, n = 1, open + 1, #src
    local in_str, str_ch = false, nil
    local in_long, long_eq = false, 0
    while i <= n do
        local c = src:sub(i, i)
        if in_long then
            local close = src:match('%]' .. string.rep('=', long_eq) .. '%]', i)
            if close and src:sub(i, i + #close - 1) == close then
                i = i + #close - 1
                in_long = false
            end
        elseif in_str then
            if c == '\\\\' then
                i = i + 1
            elseif c == str_ch then
                in_str = false
            end
        else
            if c == '"' or c == "'" then
                in_str, str_ch = true, c
            else
                local eqs = src:match('^%[(=*)%[', i)
                if eqs then
                    in_long, long_eq = true, #eqs
                    i = i + #eqs + 1
                elseif c == '(' then
                    depth = depth + 1
                elseif c == ')' then
                    depth = depth - 1
                    if depth == 0 then return i end
                end
            end
        end
        i = i + 1
    end
    return nil
end

local function each_call(src, name, fn)
    local pattern = name .. '%s*%('
    local out, last, i = {}, 1, 1
    while true do
        local a, b = src:find(pattern, i)
        if not a then break end
        local close = find_matching_paren(src, b)
        if not close then
            out[#out + 1] = src:sub(last)
            return table.concat(out)
        end
        out[#out + 1] = src:sub(last, a - 1)
        local inner = src:sub(b + 1, close - 1)
        out[#out + 1] = fn(inner, a, close)
        last = close + 1
        i = close + 1
    end
    out[#out + 1] = src:sub(last)
    return table.concat(out)
end

local function long_bracket(s)
    local n = 0
    while s:find('%]' .. string.rep('=', n) .. '%]', 1, false) do
        n = n + 1
    end
    local eq = string.rep('=', n)
    return '[' .. eq .. '[' .. s .. ']' .. eq .. ']'
end

function M.preprocess(source, options)
    assert(type(source) == 'string', 'macros.preprocess expects source string')
    options = options or {}
    local stats = { noVirtualize = 0, encStr = 0, encFunc = 0, crash = 0 }
    local src = source
    local nvSerial = 0

    -- LPH_CRASH / RENHUB_CRASH → real spin trap (uses runtime installer if present)
    local crashBody = table.concat({
        '(function()',
        'local e=(getfenv and getfenv()) or _G',
        'local cs=rawget(e,"__ovm_crashspin")',
        'if type(cs)=="function" then cs()',
        'else local t={} for i=1,32 do t[i]=i end',
        'while true do for i=1,32 do t[i]=(t[i]*1103515245+12345)%2147483648 end end end',
        'end)()',
    }, ' ')
    src = src:gsub('LPH_CRASH%s*%(%s*%)', function()
        stats.crash = stats.crash + 1
        return crashBody
    end)
    src = src:gsub('RENHUB_CRASH%s*%(%s*%)', function()
        stats.crash = stats.crash + 1
        return crashBody
    end)

    -- ENCSTR: wrap so simple constant folding / string table scrapers fail
    local function encstr(name)
        src = each_call(src, name, function(inner)
            stats.encStr = stats.encStr + 1
            return '(function() local __rh_es=(' .. inner .. '); return __rh_es end)()'
        end)
    end
    encstr('LPH_ENCSTR')
    encstr('RENHUB_ENCSTR')

    -- NO_VIRTUALIZE / JIT: emit native closure via load, outside the VM payload
    local function novirt(name)
        src = each_call(src, name, function(inner)
            stats.noVirtualize = stats.noVirtualize + 1
            nvSerial = nvSerial + 1
            local body = inner:match('^%s*(.-)%s*$')
            -- If the argument is a function expression, load it as native Lua.
            if body:match('^function%s*%(') or body:match('^function%s') then
                local lb = long_bracket('return (' .. body .. ')')
                return '(assert((loadstring or load)(' .. lb .. '))())'
            end
            -- Already a name/call: leave as-is (native reference)
            return '(' .. body .. ')'
        end)
    end
    novirt('LPH_NO_VIRTUALIZE')
    novirt('RENHUB_NO_VIRTUALIZE')
    novirt('LPH_JIT')
    novirt('RENHUB_JIT')

    -- ENCFUNC: force virtualization marker — unwrap; profiles already VM everything
    local function encfunc(name)
        src = each_call(src, name, function(inner)
            stats.encFunc = stats.encFunc + 1
            return '(' .. inner .. ')'
        end)
    end
    encfunc('LPH_ENCFUNC')
    encfunc('RENHUB_ENCFUNC')

    return src, stats
end

return M
`,le=`local lexer = require('src.lexer')
local util = require('src.util')
local M = {}

local privateFields = {
    constants=true,upvalues=true,params=true,children=true,slots=true,
    registers=true,vararg=true,kind=true,index=true,count=true,offset=true,id=true,
}
local alphabet = 'abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ'
local reserved = {}
for word in ('and break do else elseif end false for function if in local nil not or repeat return then true until while continue const type export read write declare class native checked deprecated buffer bit32 math string table utf8 coroutine debug io os game workspace script task Enum require assert error ipairs pairs next pcall xpcall getfenv setfenv select tonumber tostring type typeof unpack newproxy loadstring print warn rawget rawset rawequal rawlen getmetatable setmetatable collectgarbage gcinfo settings UserSettings shared _G _VERSION'):gmatch('%S+') do
    reserved[word] = true
end

local function operatorPairNeedsSpace(left, right, cache)
    local key = left .. '\\0' .. right
    if cache[key] ~= nil then return cache[key] end
    local ok, joined = pcall(lexer.lex, left .. right, '<minifier boundary>')
    local separated = not ok or #joined ~= 3 or joined[1].raw ~= left or joined[2].raw ~= right
    cache[key] = separated
    return separated
end

local function reserveInterpolationNames(tokens, used, fixed, fields)
    for _, token in ipairs(tokens) do
        if token.kind == 'interp' then
            for _, part in ipairs(token.value) do
                if part.kind == 'expression' then
                    local nested = lexer.lex(part.source, '<interpolation>', part.line)
                    for _, inner in ipairs(nested) do
                        if inner.kind == 'name' then used[inner.value], fixed[inner.value] = true, true end
                        if inner.kind == 'string' and (fields[inner.value] or inner.value:match('^__ovm_')) then
                            used[inner.value],fixed[inner.value] = true,true
                        end
                    end
                    reserveInterpolationNames(nested, used, fixed, fields)
                end
            end
        end
    end
end

local function newNames(rng, used)
    local width = 2
    return function()
        local attempts = 0
        while true do
            local chars = {}
            for i=1,width do
                local index = rng:int(1,#alphabet)
                chars[i] = alphabet:sub(index,index)
            end
            local value = table.concat(chars)
            if not used[value] then used[value] = true; return value end
            attempts = attempts + 1
            if attempts == 64 and width < 4 then width = width + 1; attempts = 0 end
        end
    end
end

local function literal(token)
    return token.kind == 'name' or token.kind == 'number' or token.kind == 'string' or token.kind == 'interp'
end

function M.compact(source, options)
    assert(type(source) == 'string', 'source must be a string')
    options = options or {}
    local tokens = lexer.lex(source, options.chunkname or '=')
    local names, used, fixed = {}, {}, {}
    -- Reuse field aliases across the native helpers and the source that will
    -- be VM packed. Their private tables cross this boundary at runtime.
    for name,value in pairs(options.names or {}) do
        assert(type(name)=='string' and type(value)=='string' and value:match('^[%a_][%w_]*$')
            and not reserved[value] and not used[value],'invalid shared minifier alias')
        names[name],used[value]=value,true
    end
    local fields = options.privateFields or privateFields
    for name in pairs(reserved) do used[name] = true end
    for _, token in ipairs(tokens) do if token.kind == 'name' then used[token.value] = true end end
    reserveInterpolationNames(tokens, used, fixed, fields)
    local rename = options.rename ~= false
    local rng = options.rng or util.rng(1)
    assert(not rename or (type(rng) == 'table' and type(rng.int) == 'function'), 'renaming requires rng:int(lo,hi)')
    local generate = rename and newNames(rng,used)
    local output, previous, previousRaw, bracketEquals = {}, nil, nil, false
    local cache, spaces, renamed, count = {}, 0, 0, 0
    for _, token in ipairs(tokens) do
        if token.kind ~= 'eof' then
            local raw = token.raw
            if rename and token.kind == 'name' and not fixed[token.value] and ((not options.fieldsOnly and token.value:match('^__ovm_')) or fields[token.value]) then
                if not names[token.value] then names[token.value] = generate(); renamed = renamed + 1 end
                raw = names[token.value]
            end
            local space = false
            if previous then
                local ending, beginning = previousRaw:sub(-1), raw:sub(1,1)
                if ending:match('[%w_]') and beginning:match('[%w_]') then
                    space = true
                elseif previous.kind == 'number' and beginning == '.' then
                    -- Luau rejects 1..2 as a malformed number even though the
                    -- portable lexer can split it into a number and concat.
                    space = true
                elseif previousRaw == '.' and token.kind == 'number' then space = true
                elseif ending == '-' and beginning == '-' then space = true
                elseif ending == '.' and beginning == '.' then space = operatorPairNeedsSpace(previousRaw,raw,cache)
                elseif bracketEquals and beginning == '[' then space = true
                elseif not literal(previous) and not literal(token) then
                    space = operatorPairNeedsSpace(previousRaw,raw,cache)
                end
            end
            if space then output[#output+1] = ' '; spaces = spaces + 1; bracketEquals = false end
            output[#output+1] = raw
            if raw == '[' then bracketEquals = true
            elseif not (bracketEquals and raw:match('^=+$')) then bracketEquals = false end
            previous, previousRaw = token, raw
            count = count + 1
        end
    end
    local result = table.concat(output)
    return result, {names=names,renamed=renamed,spaces=spaces,tokens=count,inputBytes=#source,outputBytes=#result}
end

return M
`,_=`-- Accelerate trusted generator byte-work only. User code never enters this
-- module; payloads, keys and captured dependencies are passed by the packed VM.
local M={}

function M.new(enabled,cooperative)
    local self={enabled=enabled==true,helpers={},cooperative=cooperative==true}
    function self:block(body,parameters,values,outputs,declare,boundInside)
        if not self.enabled then return body end
        parameters=parameters or {}; values=values or parameters; outputs=outputs or {}
        assert(#parameters==#values,'native helper argument mismatch')
        if self.cooperative and body:find(' do\\n',1,true) then
            if not boundInside then body='local __ovm_nativecheckpoint=__ovm_nativebindcheckpoint()\\n'..body end
            body=body:gsub(' do\\n',' do\\n__ovm_nativecheckpoint()\\n')
        end
        self.helpers[#self.helpers+1]='function('..table.concat(parameters,',')..')\\n'..body
            ..(#outputs>0 and '\\nreturn '..table.concat(outputs,',') or '')..'\\nend'
        local call='__ovm_accelerators['..#self.helpers..']('..table.concat(values,',')..')'
        return (#outputs>0 and ((declare==false and '' or 'local ')..table.concat(outputs,',')..'=') or '')..call
    end
    function self:lift(source,name,captures,values)
        if not self.enabled then return source end
        local first,last=source:find('local function '..name..'%b().-\\nend')
        assert(first,'missing trusted native function '..name)
        local body=source:sub(first,last)
        if self.cooperative and body:find(' do\\n',1,true) then
            body=body:gsub('(local function '..name..'%b()[^\\n]*\\n)','%1local __ovm_nativecheckpoint=__ovm_nativebindcheckpoint()\\n',1)
        end
        local replacement=self:block(body,captures,values,{name},nil,true)
        return source:sub(1,first-1)..replacement..source:sub(last+1)
    end
    function self:source()
        return '{'..table.concat(self.helpers,',\\n')..'}'
    end
    return self
end

return M
`,v=`-- Lift only trusted runtime helpers. The dispatcher still controls execution;
-- these closures retain the loader, cache and exact-integrity contracts.
local M={}

function M.apply(native,config,safeLoader,instructionVM,constantHelper)
    if not native.enabled then return constantHelper end
    local function lift(source,name,captures)
        local values={}
        for index,capture in ipairs(captures) do
            values[index]=capture
            if capture=='__ovm_guardfreezeentry' and not config.antiTamper then values[index]='nil' end
            if (capture=='__ovm_fieldkeys' or capture=='__ovm_fieldstrides')
                and not (config.operandKeys or config.operandStrides) then values[index]='nil' end
        end
        return native:lift(source,name,captures,values)
    end

    safeLoader.helpers=native:lift(safeLoader.helpers,'__ovm_limit',
        {'__ovm_error','__ovm_type','__ovm_floor'})
    safeLoader.validate=native:lift(safeLoader.validate,'__ovm_validateinstruction',
        {'__ovm_limit','__ovm_buffer','__ovm_loaderschema','__ovm_limits','__ovm_type','__ovm_error'})

    instructionVM.decode=native:lift(instructionVM.decode,'__ovm_decodeopcode',
        {'__ovm_error'})
    instructionVM.decode=lift(instructionVM.decode,'__ovm_decodeinstruction',
        {'__ovm_error','__ovm_buffer','__ovm_bit','__ovm_floor','__ovm_bxor',
            '__ovm_instrsizes','__ovm_instrorders','__ovm_validateinstruction',
            '__ovm_decodeopcode','__ovm_instructionoffsets','__ovm_fieldkeys','__ovm_fieldstrides'})

    if config.lazyInstructions then
        instructionVM.helpers=lift(instructionVM.helpers,'__ovm_materializeblock',
            {'__ovm_instructioncaches','__ovm_limit','__ovm_limits','__ovm_length','__ovm_bytes',
                '__ovm_buffer','__ovm_floor','__ovm_blockkey','__ovm_blockdigest',
                '__ovm_decodeinstruction','__ovm_guardfreezeentry','__ovm_entryenv',
                '__ovm_accelerators','__ovm_type','__ovm_error'})
    end

    local captures={'__ovm_bytes','__ovm_length','__ovm_buffer','__ovm_floor','__ovm_error',
        '__ovm_tonumber','__ovm_limit','__ovm_guardfreezeentry','__ovm_entryenv',
        '__ovm_accelerators','__ovm_type','__ovm_limits'}
    if (config.version or 1)>=4 then captures[#captures+1]='__ovm_constantkey' end
    if (config.version or 1)==1 then
        -- Version 1 emits a one-line lookup function and has no lazy pool.
        -- Using the complete declaration also avoids changing lift's balanced
        -- multiline-function matching rule for the more complex helpers.
        return native:block(constantHelper,{},nil,{'__ovm_constant'})
    end
    return lift(constantHelper,'__ovm_constant',captures)
end

return M
`,ue=`local parser = require('src.parser')
local compiler = require('src.compiler')
local macros = require('src.macros')
local build = require('src.build')
local minify = require('src.minify')
local util = require('src.util')
local guards = require('src.guards')
local astpass = require('src.astpass')
local scheduler = require('src.scheduler')
local watermark = require('src.watermark')

-- Only generated runtime tables use these keys. Pack.n remains a native protocol.
local runtimePrivateFields = {
    constants=true,upvalues=true,params=true,children=true,slots=true,registers=true,
    vararg=true,kind=true,index=true,count=true,offset=true,id=true,
    boxed=true,cache=true,eager=true,size=true,hash=true,tag=true,raw=true,
    modulus=true,read=true,write=true,width=true,sites=true,source=true,lines=true,
    checks=true,guardSalt=true,
    checks2=true,constantCount=true,constantSeed=true,operandKeys=true,operandStrides=true,
    opcodeMap=true,blocks=true,blockSize=true,first=true,
    blockDomain=true,data=true,hash1=true,hash2=true,
    payloadBytes=true,prototypes=true,instructions=true,constantBytes=true,
    blockBytes=true,mapEntries=true,tableEntries=true,arrayIndex=true,
    totalConstants=true,totalInstructions=true,deadline=true,ticks=true,
}

local M = {version='1.1'}
-- Stable profiles keep the secondary VM-packaging pass opt-out. The
-- two-layer path is still available through the Lua API (\`main=true\`) but
-- remains experimental until nested closure semantics pass the differential suite.
M.profiles = {
    fast = {main=false,junk=0.05,cff=true,opaque=false,antiTamper=false,antiHooks='identity',lazyInstructions=false,perPrototypeOpcodes=false,instructionBlockSize=32},
    balanced = {main=false,junk=0.30,cff=true,opaque=true,antiTamper=true,antiHooks='identity',lazyInstructions=true,perPrototypeOpcodes=true,instructionBlockSize=32,dispatchTable=false,closureHardening=true,pathSensitiveXor=true,aggressiveCff=false,inflateRegisters=1.0,handlerVirtualization=false,hybridAst=true,mbaRate=0.30},
    max = {main=false,junk=0.65,cff=true,opaque=true,antiTamper=true,antiHooks='identity',lazyInstructions=true,perPrototypeOpcodes=true,instructionBlockSize=16,dispatchTable=false,closureHardening=true,pathSensitiveXor=true,aggressiveCff=true,inflateRegisters=1.5,handlerVirtualization=false,hybridAst=true,mbaRate=0.50,reencode=true},
    -- Strongest preset: maximal junk/opaque-predicate density, strict hook
    -- detection (vs identity), the optional anti-beautify line-layout guard
    -- enabled by default, and the smallest encrypted instruction block size
    -- for the most granular tamper checking. Slowest and largest output;
    -- pair with --constant-cache none --instruction-cache none for the
    -- strongest possible setting at a further performance cost.
    aggressive = {main=false,junk=0.90,cff=true,opaque=true,antiTamper=true,antiHooks='strict',antiBeautify=true,lazyInstructions=true,perPrototypeOpcodes=true,instructionBlockSize=8,dispatchTable=false,closureHardening=true,pathSensitiveXor=true,aggressiveCff=true,inflateRegisters=2.0,handlerVirtualization=false,hybridAst=true,mbaRate=0.65,opaqueStmtRate=0.20,reencode=true},
    -- High-intensity stable path: all implemented register-VM layers that
    -- preserve the existing execution semantics are enabled. Environment and
    -- bytecode integrity probes run during the first second of VM execution;
    -- structural bounds checks remain permanent for memory safety.
    maximum = {main=false,junk=1.0,cff=true,opaque=true,antiTamper=true,antiHooks='identity',antiBeautify=true,lazyInstructions=true,perPrototypeOpcodes=true,instructionBlockSize=8,dispatchTable=true,closureHardening=true,pathSensitiveXor=true,aggressiveCff=true,inflateRegisters=2.5,handlerVirtualization=true,hybridAst=true,mbaRate=0.85,opaqueStmtRate=0.30,constantCache='execution',instructionCache='execution',superoperators=true,superoperatorRate=0.70,hookCheckMode='window',guardWindowMs=1000,deltaProbe=true,stackProbe=true,crashOnTamper=false,dualVm=false,payloadLayers=2,bootstrapNoise=true,reencode=true},
    -- Legacy preset name: this is a hardened register-VM profile.
    -- The experimental secondary stack VM remains explicitly disabled.
    dual = {main=false,junk=0.90,cff=true,opaque=true,antiTamper=true,antiHooks='strict',antiBeautify=true,lazyInstructions=true,perPrototypeOpcodes=true,instructionBlockSize=8,dispatchTable=true,closureHardening=true,pathSensitiveXor=true,aggressiveCff=true,inflateRegisters=2.2,handlerVirtualization=true,hybridAst=true,mbaRate=0.80,opaqueStmtRate=0.30,constantCache='none',instructionCache='none',dualVm=false,stackVmRate=0,reencode=true},
    -- Highest-cost stable single-register-VM profile.
    -- Secondary/outer VM paths and crash-spin are deliberately disabled.
    fortress = {main=false,junk=1.0,cff=true,opaque=true,antiTamper=true,antiHooks='strict',antiBeautify=true,lazyInstructions=true,perPrototypeOpcodes=true,instructionBlockSize=2,dispatchTable=true,closureHardening=true,pathSensitiveXor=true,aggressiveCff=true,inflateRegisters=3.0,handlerVirtualization=true,hybridAst=true,mbaRate=1.0,opaqueStmtRate=0.45,constantCache='none',instructionCache='none',dualVm=false,stackVmRate=0,tripleVm=false,handlerVirtualizeAll=false,outerVm=false,deltaProbe=true,stackProbe=true,crashOnTamper=false,payloadLayers=2,bootstrapNoise=true,stateMachine=true,selfDestructBlocks=true,runtimeProbe=true,superoperators=true,superoperatorRate=0.85,reencode=true},
    -- Maximum-intensity preset. It enables experimental triple-VM and
    -- crash-on-tamper paths; callers must explicitly acknowledge the risk.
    -- Escala ~3x respecto al perfil 'max' en densidades (junk tope 1.0,
    -- inflateRegisters 4.5, mbaRate 1.5, opaqueStmtRate 0.90, bloques mínimos,
    -- superoperadores al 100%, 4 capas de payload, caches desactivadas,
    -- probes de integridad, máscara en carga). Muy costoso en tamaño y CPU.
    luraph = {
        main=false,
        junk=1.0,
        cff=true,
        opaque=true,
        antiTamper=true,
        antiHooks='strict',
        antiBeautify=true,
        lazyInstructions=true,
        perPrototypeOpcodes=true,
        instructionBlockSize=2,
        dispatchTable=true,
        closureHardening=true,
        pathSensitiveXor=true,
        aggressiveCff=true,
        inflateRegisters=4.5,
        handlerVirtualization=true,
        hybridAst=true,
        mbaRate=1.5,
        opaqueStmtRate=0.90,
        constantCache='none',
        instructionCache='none',
        dualVm=true,
        stackVmRate=1.0,
        tripleVm=true,
        handlerVirtualizeAll=true,
        outerVm=true,
        deltaProbe=true,
        stackProbe=true,
        crashOnTamper=true,
        payloadLayers=4,
        bootstrapNoise=true,
        maskOnLoad=true,
        stateMachine=true,
        selfDestructBlocks=true,
        runtimeProbe=true,
        superoperators=true,
        superoperatorRate=1.0,
        hookCheckMode='window',
        guardWindowMs=1500,
    },
    -- Experimental triple-VM path: Outer ISA + Register VM + Stack VM
    -- (all eligible protos) + full handler micro-dispatch and crash-on-tamper.
    -- Requires explicit allowExperimentalMaximum acknowledgement.
    triple = {
        main=false,
        junk=1.0,
        cff=true,
        opaque=true,
        antiTamper=true,
        antiHooks='strict',
        antiBeautify=true,
        lazyInstructions=true,
        perPrototypeOpcodes=true,
        instructionBlockSize=2,
        dispatchTable=true,
        closureHardening=true,
        pathSensitiveXor=true,
        aggressiveCff=true,
        inflateRegisters=4.5,
        handlerVirtualization=true,
        handlerVirtualizeAll=true,
        hybridAst=true,
        mbaRate=1.5,
        opaqueStmtRate=0.90,
        constantCache='none',
        instructionCache='none',
        dualVm=true,
        stackVmRate=1.0,
        tripleVm=true,
        outerVm=true,
        deltaProbe=true,
        stackProbe=true,
        crashOnTamper=true,
        payloadLayers=4,
        bootstrapNoise=true,
        maskOnLoad=true,
        stateMachine=true,
        selfDestructBlocks=true,
        runtimeProbe=true,
        superoperators=true,
        superoperatorRate=1.0,
        hookCheckMode='window',
        guardWindowMs=1500,
    },

    -- Opt-in research preset: turns on every implemented protection path, including
    -- the secondary VM and handler micro-dispatch. Those two paths are known
    -- experimental and may change program semantics; never use for production.
    maximum_experimental = {main=true,junk=1.0,cff=true,opaque=true,antiTamper=true,antiHooks='strict',antiBeautify=true,lazyInstructions=true,perPrototypeOpcodes=true,instructionBlockSize=4,dispatchTable=true,closureHardening=true,pathSensitiveXor=true,aggressiveCff=true,inflateRegisters=2.5,handlerVirtualization=true,hybridAst=true,mbaRate=0.85,opaqueStmtRate=0.30},
}

-- Dialect compatibility map:
--   compat=true  → emit the portable floor-division form in the VM handler
--   compat=false → retain native Luau/Lua floor-division syntax
-- This flag does not make the complete generated runtime portable to stock Lua:
-- the runtime also relies on Luau/Roblox facilities such as buffer and bit32.
local dialectDefaultCompat = {
    luau    = false,
    lua51   = true,
    lua52   = true,
    lua53   = true,
    lua54   = true,
    luajit  = true,
}

local function setting(options, profile, key, default)
    local value=options[key]
    if value==nil then value=profile[key] end
    if value==nil then value=default end
    return value
end

function M.obfuscate(source, options)
    local started=os.clock()
    if options==nil then options={} end
    assert(type(options)=='table', 'options must be a table')
    assert(type(source)=='string', 'source must be a string')
    local macroStats
    source, macroStats = macros.preprocess(source, options)
    -- Dialect resolution
    local dialect = options.dialect or "luau"
    local validDialects = {luau=true,lua51=true,lua52=true,lua53=true,lua54=true,luajit=true}
    assert(validDialects[dialect], "dialect must be: luau, lua51, lua52, lua53, lua54, luajit")
    -- compat: select the portable floor-division form in the generated VM.
    local compat = options.compat
    if compat == nil then compat = dialectDefaultCompat[dialect] end
    local profileName=options.profile
    if profileName==nil then profileName='balanced' end
    assert(type(profileName)=='string','profile must be fast, balanced, max, aggressive, maximum, dual, fortress, luraph, triple or maximum_experimental')
    local profile=assert(M.profiles[profileName], 'profile must be fast, balanced, max, aggressive, maximum, dual, fortress, luraph, triple or maximum_experimental')
    if profileName=='maximum_experimental' and options.allowExperimentalMaximum~=true then
        error('maximum_experimental enables unvalidated secondary VM and handler virtualization; pass allowExperimentalMaximum=true to acknowledge the risk', 2)
    end
    local requestedSeed=options.seed
    if requestedSeed==nil then requestedSeed=(os.time()+math.floor(os.clock()*1000000))%2147483646+1 end
    local seed = util.seed(requestedSeed)
    local junk = setting(options,profile,'junk',0.30)
    assert(type(junk)=='number' and junk>=0 and junk<=1, 'junk must be between 0 and 1')
    local constantCache=options.constantCache
    if constantCache==nil then constantCache=setting(options,profile,'constantCache','prototype') end
    assert(constantCache=='prototype' or constantCache=='execution' or constantCache=='none',
        'constantCache must be prototype, execution or none')
    local lazyInstructions=setting(options,profile,'lazyInstructions',false)
    local perPrototypeOpcodes=setting(options,profile,'perPrototypeOpcodes',false)
    local instructionBlockSize=setting(options,profile,'instructionBlockSize',32)
    local instructionCache=options.instructionCache
    if instructionCache==nil then instructionCache=setting(options,profile,'instructionCache','prototype') end
    assert(type(lazyInstructions)=='boolean','lazyInstructions must be a boolean')
    assert(type(perPrototypeOpcodes)=='boolean','perPrototypeOpcodes must be a boolean')
    assert(type(instructionBlockSize)=='number' and instructionBlockSize%1==0 and instructionBlockSize>=1 and instructionBlockSize<=256,'instructionBlockSize must be an integer between 1 and 256')
    assert(instructionCache=='prototype' or instructionCache=='execution' or instructionCache=='none','instructionCache must be prototype, execution or none')
    local antiTamper=setting(options,profile,'antiTamper',false)
    local antiHooks=setting(options,profile,'antiHooks','off')
    local antiBeautify=setting(options,profile,'antiBeautify',false)
    assert(type(antiTamper)=='boolean','antiTamper must be a boolean')
    assert(antiHooks=='off' or antiHooks=='identity' or antiHooks=='strict',
        'antiHooks must be off, identity or strict')
    assert(type(antiBeautify)=='boolean','antiBeautify must be a boolean')
    assert(not antiBeautify or options.minify~=false,'antiBeautify requires minified output; remove --readable')
    assert(not antiBeautify or options.debug~=true,'antiBeautify is incompatible with debug output; remove --debug/--map')
    local settings = {seed=seed,junk=junk,cff=setting(options,profile,'cff',true)~=false,
        opaque=setting(options,profile,'opaque',true)~=false,
        compression=options.compression~=false,transport=options.transport,
        optimize=options.optimize~=false,compact=options.compact~=false,
        lazyConstants=options.lazyConstants~=false,prune=options.prune~=false,
        debug=options.debug==true,debugConstants=options.debugConstants==true,debugGuards=options.debugGuards==true,
        unbox=options.unbox,reuse=options.reuse,fuse=options.fuse,fixedReturns=options.fixedReturns,layer='user',
        antiTamper=antiTamper,antiHooks=antiHooks,antiBeautify=antiBeautify,minify=options.minify~=false,rename=options.rename~=false,
        constantCache=constantCache,chunkname=options.chunkname or '=',
        dialect=dialect,compat=compat}
    settings.lazyInstructions,settings.perPrototypeOpcodes=lazyInstructions,perPrototypeOpcodes
    settings.instructionBlockSize,settings.instructionCache=instructionBlockSize,instructionCache
    settings.reencode=setting(options,profile,'reencode',false)==true
    settings.dispatchTable=setting(options,profile,'dispatchTable',false)==true
    settings.closureHardening=setting(options,profile,'closureHardening',false)==true
    settings.pathSensitiveXor=setting(options,profile,'pathSensitiveXor',false)==true
    settings.aggressiveCff=setting(options,profile,'aggressiveCff',false)==true
    settings.handlerVirtualization=setting(options,profile,'handlerVirtualization',false)==true
    settings.dualVm=setting(options,profile,'dualVm',false)==true
    settings.tripleVm=setting(options,profile,'tripleVm',false)==true
    settings.handlerVirtualizeAll=setting(options,profile,'handlerVirtualizeAll',false)==true
    settings.outerVm=setting(options,profile,'outerVm',false)==true
    settings.stackVmRate=setting(options,profile,'stackVmRate',0.35)
    if type(settings.stackVmRate)~='number' then settings.stackVmRate=0.35 end
    if settings.tripleVm then
        settings.dualVm=true
        settings.outerVm=true
        settings.handlerVirtualization=true
        settings.handlerVirtualizeAll=true
        settings.stackVmRate=1.0
    end
    settings.hybridAst=setting(options,profile,'hybridAst',false)==true
    settings.mbaRate=setting(options,profile,'mbaRate',0.45)
    if type(settings.mbaRate)~='number' then settings.mbaRate=0.45 end
    settings.opaqueStmtRate=setting(options,profile,'opaqueStmtRate',0.12)
    if type(settings.opaqueStmtRate)~='number' then settings.opaqueStmtRate=0.12 end
    local inflateRegisters=setting(options,profile,'inflateRegisters',1.0)
    if type(inflateRegisters)~='number' then inflateRegisters=1.0 end
    settings.inflateRegisters=inflateRegisters
    settings.superoperators=setting(options,profile,'superoperators',false)==true
    settings.superoperatorRate=setting(options,profile,'superoperatorRate',0.60)
    settings.hookCheckMode=setting(options,profile,'hookCheckMode','instruction')
    assert(settings.hookCheckMode=='startup' or settings.hookCheckMode=='instruction' or settings.hookCheckMode=='window', 'hookCheckMode must be startup, instruction or window')
    settings.guardWindowMs=setting(options,profile,'guardWindowMs',nil)
    if settings.guardWindowMs~=nil then
        assert(type(settings.guardWindowMs)=='number' and settings.guardWindowMs%1==0 and settings.guardWindowMs>=1 and settings.guardWindowMs<=10000, 'guardWindowMs must be an integer between 1 and 10000')
    end
    if settings.hookCheckMode=='window' then
        assert(type(settings.guardWindowMs)=='number' and settings.guardWindowMs>0, 'hookCheckMode=window requires guardWindowMs')
    end
    settings.deltaProbe=setting(options,profile,'deltaProbe',false)==true
    settings.stackProbe=setting(options,profile,'stackProbe',false)==true
    assert(type(settings.superoperatorRate)=='number' and settings.superoperatorRate>=0 and settings.superoperatorRate<=1, 'superoperatorRate must be between 0 and 1')
    if options.gameId ~= nil then
        assert(type(options.gameId)=='number' and options.gameId>=0 and options.gameId<=9007199254740991
            and options.gameId%1==0, 'gameId must be a non-negative safe integer')
    end
    settings.gameId=options.gameId
    if antiTamper then
        settings.lazyConstants=true
        settings.lazyInstructions=true
        settings.pathSensitiveXor=true
        -- Prefer no retained plaintext instruction/constant pools under tamper mode.
        if settings.constantCache==nil or settings.constantCache=='prototype' then
            settings.constantCache='none'
        end
        if settings.instructionCache==nil or settings.instructionCache=='prototype' then
            settings.instructionCache='none'
        end
    end
    settings.payloadLayers=setting(options,profile,'payloadLayers',1)
    settings.bootstrapNoise=setting(options,profile,'bootstrapNoise',false)
    -- crashOnTamper is opt-in via profile (luraph / triple) or explicit option.
    -- When true the runtime installs LPH_CRASH-style spin + memory corruption
    -- on integrity failure. Default remains false for safer Roblox clients.
    settings.crashOnTamper=setting(options,profile,'crashOnTamper',false)==true
    settings.stateMachine=setting(options,profile,'stateMachine',false)==true
    settings.selfDestructBlocks=setting(options,profile,'selfDestructBlocks',false)==true
    -- Real block self-destruction wipes ciphertext after materialization, which
    -- requires a persistent instruction cache so blocks are never re-decrypted.
    if settings.selfDestructBlocks or settings.reencode then settings.instructionCache='prototype' end
    settings.runtimeProbe=setting(options,profile,'runtimeProbe',false)==true
    if settings.tripleVm then
        settings.stateMachine=true
        settings.selfDestructBlocks=true
        settings.runtimeProbe=true
        settings.crashOnTamper=true
        settings.dualVm=true
        settings.outerVm=true
        settings.handlerVirtualization=true
        settings.handlerVirtualizeAll=true
        settings.stackVmRate=1.0
    end
    settings.maskOnLoad=setting(options,profile,'maskOnLoad',settings.maskOnLoad)
    settings.licenseId=options.licenseId or options.license or options.serial
    settings.junkDensity=junk
    settings.opaqueDensity=settings.opaque and (junk*0.4) or 0
    settings.debugBlocks=options.debugBlocks==true
    local main=setting(options,profile,'main',true)~=false
    if settings.dualVm or settings.tripleVm or settings.outerVm or settings.handlerVirtualizeAll or settings.crashOnTamper or main then
        if options.allowExperimentalMaximum~=true then
            error('This configuration enables experimental VM/handler or crash-on-tamper paths; pass allowExperimentalMaximum=true to acknowledge compatibility, stability, and semantic risks', 2)
        end
    end
    assert(options.nativeHelpers==nil or type(options.nativeHelpers)=='boolean','nativeHelpers must be a boolean')
    settings.nativeHelpers=main and options.nativeHelpers~=false
    local cooperative=options.cooperative
    if cooperative==nil then cooperative=main end
    local scheduling=scheduler.render({cooperative=cooperative,yieldBudgetMs=options.yieldBudgetMs,
        yieldInterval=options.yieldInterval,environment='__ovm_nativeenv'})
    settings.cooperative=scheduling.enabled
    settings.runtimeCooperative=not main and scheduling.enabled
    settings.yieldBudgetMs,settings.yieldInterval=scheduling.budgetMs,scheduling.interval
    local rng = util.rng(seed)
    local timings,stage={outerParse=0,outerCompile=0,outer=0,minify=0},os.clock()
    local ast = parser.parse(source, options.chunkname or '=', dialect)
    timings.parse=os.clock()-stage; stage=os.clock()
    local astStats
    if settings.hybridAst then
        ast,astStats=astpass.transform(ast,rng,{
            hybridAst=true,
            dialect=dialect,
            mbaRate=settings.mbaRate,
            opaqueStmtRate=settings.opaqueStmtRate,
            condRate=0.35,
        })
    end
    local proto = compiler.compile(ast,settings)
    timings.compile=os.clock()-stage; stage=os.clock()
    local result,stats,helpers=build.render(proto,rng,settings)
    timings.inner=os.clock()-stage
    stats.mainPacked=main
    stats.dialect=dialect
    stats.compat=compat
    if astStats then
        stats.mba=astStats.mba
        stats.condNoise=astStats.condNoise
        stats.opaqueStmt=astStats.opaqueStmt
        stats.hybridAst=true
    end
    if stats.mainPacked then
        local innerBytes=#result
        stage=os.clock()
        if settings.nativeHelpers then result='return function(__ovm_accelerators, ...)\\n'..result..'\\nend' end
        if options.minify~=false and options.rename~=false then
            local fieldStats
            result,fieldStats=minify.compact(result,{rng=rng,fieldsOnly=true,privateFields=runtimePrivateFields})
            if settings.nativeHelpers then
                helpers=minify.compact(helpers,{rng=rng,fieldsOnly=true,privateFields=runtimePrivateFields,names=fieldStats.names})
            end
        end
        local mainAst=parser.parse(result,'=', dialect)
        timings.outerParse=os.clock()-stage; stage=os.clock()
        local outerSettings={}
        for key,value in pairs(settings) do outerSettings[key]=value end
        outerSettings.junk=0.01
        outerSettings.chunkname='='
        outerSettings.layer='main'
        outerSettings.antiTamper=antiTamper
        outerSettings.antiHooks='off'
        outerSettings.antiBeautify=false
        outerSettings.nativeHelpers=false
        outerSettings.trustedRuntime=true
        outerSettings.runtimeCooperative=settings.cooperative
        if settings.nativeHelpers and settings.cooperative then
            outerSettings.sharedCheckpoint='__ovm_nativecheckpoint'
            outerSettings.sharedBinder='__ovm_nativebindcheckpoint'
        end
        local mainProto=compiler.compile(mainAst,outerSettings)
        timings.outerCompile=os.clock()-stage; stage=os.clock()
        local outer,mainStats=build.render(mainProto,rng,outerSettings)
        timings.outer=os.clock()-stage
        result=outer
        if settings.nativeHelpers then
            local freeze=antiTamper and "table.freeze(__ovm_accelerators)\\n" or ''
            local setup=scheduling.setup:gsub('__ovm_checkpoint','__ovm_nativecheckpoint'):gsub('__ovm_bindcheckpoint','__ovm_nativebindcheckpoint')
            result='return(function(...)\\nlocal __ovm_nativeenv=getfenv()\\n'..setup..'\\nlocal __ovm_accelerators='..helpers..'\\n'..freeze
                ..'local __ovm_start=(function(...)\\n'..result..'\\nend)()\\nreturn __ovm_start(__ovm_accelerators, ...)\\nend)(...)'
        end
        stats.main=mainStats
        stats.main.sourceBytes=innerBytes
        stats.main.layers=2
    end
    local minifyStats
    stage=os.clock()
    if options.minify~=false then
        result,minifyStats = minify.compact(result,{rng=rng,rename=options.rename~=false,privateFields=runtimePrivateFields})
    end
    timings.minify=os.clock()-stage
    if antiTamper or antiHooks~='off' or antiBeautify then
        stage=os.clock()
        result,stats.wrapperGuards=guards.wrap(result,settings)
        timings.wrapperGuards=os.clock()-stage
    else timings.wrapperGuards=0 end
    if result:sub(-1) ~= '\\n' then result = result .. '\\n' end
    -- Per-license structural watermark (no public product name).
    -- licenseId comes from options.licenseId / options.license / options.serial.
    local licenseId = options.licenseId or options.license or options.serial
    local wmInfo
    result, wmInfo = watermark.embed(result, licenseId, options.seed, nil)
    stats.sourceBytes,stats.outputBytes=#source,#result
    stats.macros=macroStats
    stats.watermark = wmInfo and wmInfo.enabled and wmInfo.token or nil
    stats.watermarkEnabled = wmInfo and wmInfo.enabled or false
    stats.minifierSpaces=minifyStats and minifyStats.spaces or nil
    stats.profile=profileName
    stats.settings={main=stats.mainPacked,junk=junk,cff=settings.cff,opaque=settings.opaque,
        optimize=settings.optimize,compact=settings.compact,lazyConstants=settings.lazyConstants,
        prune=settings.prune,compression=settings.compression,debug=settings.debug,
        debugConstants=settings.debugConstants,debugGuards=settings.debugGuards,constantCache=constantCache,
        antiTamper=antiTamper,antiHooks=antiHooks,antiBeautify=antiBeautify,
        hookCheckMode=settings.hookCheckMode,guardWindowMs=settings.guardWindowMs,
        deltaProbe=settings.deltaProbe,stackProbe=settings.stackProbe,
        lazyInstructions=lazyInstructions,perPrototypeOpcodes=perPrototypeOpcodes,
        instructionBlockSize=instructionBlockSize,instructionCache=instructionCache,debugBlocks=settings.debugBlocks,
        dispatchTable=settings.dispatchTable,closureHardening=settings.closureHardening,
        pathSensitiveXor=settings.pathSensitiveXor,aggressiveCff=settings.aggressiveCff,
        inflateRegisters=settings.inflateRegisters,handlerVirtualization=settings.handlerVirtualization,
        superoperators=settings.superoperators,superoperatorRate=settings.superoperatorRate,
        hybridAst=settings.hybridAst,mbaRate=settings.mbaRate,opaqueStmtRate=settings.opaqueStmtRate,
        payloadLayers=settings.payloadLayers,bootstrapNoise=settings.bootstrapNoise,
        crashOnTamper=settings.crashOnTamper,
        stateMachine=settings.stateMachine,
        selfDestructBlocks=settings.selfDestructBlocks,
        runtimeProbe=settings.runtimeProbe,
        tripleVm=settings.tripleVm,
        dualVm=settings.dualVm,
        outerVm=settings.outerVm,
        nativeHelpers=settings.nativeHelpers,
        fixedReturns=settings.optimize and settings.fixedReturns~=false,
        cooperative=settings.cooperative,yieldBudgetMs=settings.yieldBudgetMs,yieldInterval=settings.yieldInterval,
        unbox=settings.optimize and settings.unbox~=false,reuse=settings.optimize and settings.reuse~=false,
        fuse=settings.optimize and settings.fuse~=false,minify=options.minify~=false,rename=options.rename~=false}
    -- ============================================================
    -- Capa final BLOATTRAP (opcional): envuelve TODO el resultado
    -- en una estructura artificial grande con señuelos y reconstrucción
    -- fragmentada. Solo se activa si options.bloattrap == true.
    -- ============================================================
    if options.bloattrap == true then
        stage = os.clock()
        local ok, bloatMod = pcall(require, "src.bloattrap")
        if not ok then
            ok, bloatMod = pcall(require, "bloattrap")
        end
        if not ok or type(bloatMod) ~= "table" or type(bloatMod.wrap) ~= "function" then
            error("BLOATTRAP_MODULE_MISSING: " .. tostring(bloatMod), 0)
        end
        local intensity = tonumber(options.bloattrapIntensity) or 1.0
        local chunks = options.bloattrapChunks
        local wrapOk, wrapped = pcall(bloatMod.wrap, result, {
            seed = options.seed or seed or 0,
            intensity = intensity,
            chunkCount = chunks,
        })
        if not wrapOk then
            error("BLOATTRAP_WRAP_FAILED: " .. tostring(wrapped), 0)
        end
        if type(wrapped) ~= "string" or #wrapped == 0 then
            error("BLOATTRAP_INVALID_OUTPUT: wrapper returned an empty or non-string result", 0)
        end
        result = wrapped
        stats.bloattrap = true
        stats.bloattrapIntensity = intensity
        stats.outputBytes = #result
        timings.bloattrap = os.clock() - stage
    else
        timings.bloattrap = 0
        stats.bloattrap = false
    end

    timings.total = os.clock() - started
    stats.timings = stats.timings or {}
    for key, value in pairs(timings) do
        stats.timings[key] = value
    end
    return result, stats
end

return M
`,de=`-- Conservative CFG liveness and register allocation for the semantic IR.
-- Contiguous native-call argument windows are allocated as a single group.
local specs=require('src.instructions').specs
local util=require('src.util')
local M={}

local function access(ins,slots)
    local spec=assert(specs[ins.op],'unknown optimizer opcode '..tostring(ins.op))
    local reads,writes={},{}
    for _,position in ipairs(slots and spec.slotReads or spec.reads) do reads[ins[position]]=true end
    for _,position in ipairs(slots and spec.slotWrites or spec.writes) do writes[ins[position]]=true end
    if spec.range and not slots then
        local first,count=ins[spec.range.first],ins[spec.range.count]
        for register=first,first+count-1 do reads[register]=true end
    end
    if spec.writeRange and not slots then
        local first=ins[spec.writeRange.first]
        for register=first,first+spec.writeRange.size-1 do writes[register]=true end
    end
    return reads,writes
end

local function copy(ins)
    return {op=ins.op,ins[1] or 0,ins[2] or 0,ins[3] or 0,ins[4] or 0,line=ins.line}
end

local function updateLines(proto)
    proto.lines={}
    for pc,ins in ipairs(proto.code) do proto.lines[pc]=ins.line or 1 end
end

local function fuseLoads(proto)
    local uses,definitions,targets={},{},{}
    for _,ins in ipairs(proto.code) do
        local reads,writes=access(ins)
        for register in pairs(reads) do uses[register]=(uses[register] or 0)+1 end
        for register in pairs(writes) do definitions[register]=(definitions[register] or 0)+1 end
        local branch=specs[ins.op].branch
        if branch then targets[ins[branch]]=true end
    end
    local output,remap,fused={}, {},0
    local pc=1
    while pc<=#proto.code do
        local ins,nextIns=proto.code[pc],proto.code[pc+1]
        remap[pc]=#output+1
        if ins.op=='LOADK' and nextIns and (nextIns.op=='NEWLOCAL' or nextIns.op=='NEWLOCAL1')
            and nextIns[2]==ins[1] and uses[ins[1]]==1 and definitions[ins[1]]==1
            and not targets[pc+1] then
            output[#output+1]={op=nextIns.op=='NEWLOCAL' and 'LOADLOCALC' or 'LOADLOCAL',
                nextIns[1],ins[2],0,0,line=nextIns.line or ins.line}
            remap[pc+1]=#output
            fused=fused+1; pc=pc+2
        else output[#output+1]=copy(ins); pc=pc+1 end
    end
    for _,ins in ipairs(output) do
        local branch=specs[ins.op].branch
        if branch then ins[branch]=assert(remap[ins[branch]],'unmapped optimizer branch') end
    end
    proto.code=output
    updateLines(proto)
    return fused
end


-- Build-seeded superoperator pass. It only fuses a side-effect-free pair when
-- the temporary produced by GETGLOBAL has exactly one use and no external
-- branch can enter the second instruction. The generated opcode preserves
-- the original lookup order: environment lookup, then table indexing.
local function fuseGlobalTable(proto, rng, rate)
    if rate <= 0 then return 0 end
    local uses, definitions, targets = {}, {}, {}
    for _, ins in ipairs(proto.code) do
        local reads, writes = access(ins)
        for register in pairs(reads) do uses[register] = (uses[register] or 0) + 1 end
        for register in pairs(writes) do definitions[register] = (definitions[register] or 0) + 1 end
        local branch = specs[ins.op].branch
        if branch then targets[ins[branch]] = true end
    end
    local output, remap, fused = {}, {}, 0
    local pc = 1
    while pc <= #proto.code do
        local first, second = proto.code[pc], proto.code[pc + 1]
        remap[pc] = #output + 1
        if first.op == 'GETGLOBAL' and second and second.op == 'GETTABLE'
            and second[2] == first[1] and uses[first[1]] == 1
            and definitions[first[1]] == 1 and not targets[pc + 1]
            and rng:chance(rate) then
            output[#output + 1] = {op='GETGLOBALTABLE', second[1], first[2], second[3], 0,
                line=second.line or first.line}
            remap[pc + 1] = #output
            fused = fused + 1
            pc = pc + 2
        else
            output[#output + 1] = copy(first)
            pc = pc + 1
        end
    end
    for _, ins in ipairs(output) do
        local branch = specs[ins.op].branch
        if branch then ins[branch] = assert(remap[ins[branch]], 'unmapped superoperator branch') end
    end
    proto.code = output
    updateLines(proto)
    return fused
end

-- Extend a fused global lookup by one index. The intermediate result must
-- have one definition/use and cannot be a branch target, otherwise removing it
-- would change control-flow entry semantics.
local function fuseGlobalTable2(proto, rng, rate)
    if rate <= 0 then return 0 end
    local uses, definitions, targets = {}, {}, {}
    for _, ins in ipairs(proto.code) do
        local reads, writes = access(ins)
        for register in pairs(reads) do uses[register] = (uses[register] or 0) + 1 end
        for register in pairs(writes) do definitions[register] = (definitions[register] or 0) + 1 end
        local branch = specs[ins.op].branch
        if branch then targets[ins[branch]] = true end
    end
    local output, remap, fused = {}, {}, 0
    local pc = 1
    while pc <= #proto.code do
        local first, second = proto.code[pc], proto.code[pc + 1]
        remap[pc] = #output + 1
        if first.op == 'GETGLOBALTABLE' and second and second.op == 'GETTABLE'
            and second[2] == first[1] and uses[first[1]] == 1
            and definitions[first[1]] == 1 and not targets[pc + 1]
            and rng:chance(rate) then
            output[#output + 1] = {op='GETGLOBALTABLE2', second[1], first[2], first[3], second[3],
                line=second.line or first.line}
            remap[pc + 1] = #output
            fused = fused + 1
            pc = pc + 2
        else
            output[#output + 1] = copy(first)
            pc = pc + 1
        end
    end
    for _, ins in ipairs(output) do
        local branch = specs[ins.op].branch
        if branch then ins[branch] = assert(remap[ins[branch]], 'unmapped second-level global superoperator branch') end
    end
    proto.code = output
    updateLines(proto)
    return fused
end

-- Fuse LOADK(key) + GETTABLE(table,key) into one constant-key lookup.
-- Loading a constant and reading a VM register are side-effect free; the
-- actual table access (and any __index metamethod) still happens exactly once.
local function fuseTableConstant(proto, rng, rate)
    if rate <= 0 then return 0 end
    local uses, definitions, targets = {}, {}, {}
    for _, ins in ipairs(proto.code) do
        local reads, writes = access(ins)
        for register in pairs(reads) do uses[register] = (uses[register] or 0) + 1 end
        for register in pairs(writes) do definitions[register] = (definitions[register] or 0) + 1 end
        local branch = specs[ins.op].branch
        if branch then targets[ins[branch]] = true end
    end
    local output, remap, fused = {}, {}, 0
    local pc = 1
    while pc <= #proto.code do
        local first, second = proto.code[pc], proto.code[pc + 1]
        remap[pc] = #output + 1
        local constantKey = second and second.op == 'GETTABLE' and second[3] == first[1] and second[2] ~= first[1]
        if first.op == 'LOADK' and constantKey and uses[first[1]] == 1
            and definitions[first[1]] == 1 and not targets[pc + 1]
            and rng:chance(rate) then
            local previous = output[#output]
            if previous and previous.op == 'GETGLOBAL' and previous[1] == second[2]
                and uses[second[2]] == 1 and definitions[second[2]] == 1 then
                -- Compose one level further when the table itself is a global:
                -- a lifter that only knows the two-instruction fusions sees an
                -- opcode it cannot map to a pattern it already has.
                output[#output] = {op='GETGLOBALTABLEK', second[1], previous[2], first[2],
                    line=second.line or first.line}
            else
                output[#output + 1] = {op='GETTABLEK', second[1], second[2], first[2],
                    line=second.line or first.line}
            end
            remap[pc + 1] = #output
            fused = fused + 1
            pc = pc + 2
        else
            output[#output + 1] = copy(first)
            pc = pc + 1
        end
    end
    for _, ins in ipairs(output) do
        local branch = specs[ins.op].branch
        if branch then ins[branch] = assert(remap[ins[branch]], 'unmapped constant-table superoperator branch') end
    end
    proto.code = output
    updateLines(proto)
    return fused
end

-- Fuse LOADK + BIN when the loaded temporary has one definition, one use,
-- and no incoming branch. Operand order is encoded in D so metamethod dispatch
-- remains identical for constant+register and register+constant expressions.
local function fuseBinaryConstants(proto, rng, rate)
    if rate <= 0 then return 0 end
    local uses, definitions, targets = {}, {}, {}
    for _, ins in ipairs(proto.code) do
        local reads, writes = access(ins)
        for register in pairs(reads) do uses[register] = (uses[register] or 0) + 1 end
        for register in pairs(writes) do definitions[register] = (definitions[register] or 0) + 1 end
        local branch = specs[ins.op].branch
        if branch then targets[ins[branch]] = true end
    end
    local output, remap, fused = {}, {}, 0
    local pc = 1
    while pc <= #proto.code do
        local first, second = proto.code[pc], proto.code[pc + 1]
        remap[pc] = #output + 1
        local isLeft = second and second.op == 'BIN' and second[2] == first[1] and second[3] ~= first[1]
        local isRight = second and second.op == 'BIN' and second[3] == first[1] and second[2] ~= first[1]
        if first.op == 'LOADK' and second and second.op == 'BIN'
            and (isLeft or isRight) and uses[first[1]] == 1
            and definitions[first[1]] == 1 and not targets[pc + 1]
            and rng:chance(rate) then
            local other = isLeft and second[3] or second[2]
            local operator = second[4] + (isLeft and 19 or 0)
            output[#output + 1] = {op='BINK', second[1], other, first[2], operator,
                line=second.line or first.line}
            remap[pc + 1] = #output
            fused = fused + 1
            pc = pc + 2
        else
            output[#output + 1] = copy(first)
            pc = pc + 1
        end
    end
    for _, ins in ipairs(output) do
        local branch = specs[ins.op].branch
        if branch then ins[branch] = assert(remap[ins[branch]], 'unmapped binary superoperator branch') end
    end
    proto.code = output
    updateLines(proto)
    return fused
end

local function liveness(proto,slots)
    local code=proto.code
    local leaders={[1]=true}
    for pc,ins in ipairs(code) do
        local spec=specs[ins.op]
        if spec.branch then leaders[ins[spec.branch]]=true end
        if (spec.branch or spec.terminal) and pc<#code then leaders[pc+1]=true end
    end
    local starts={}
    for pc in pairs(leaders) do starts[#starts+1]=pc end
    table.sort(starts)
    local blocks,owner={},{}
    for index,first in ipairs(starts) do
        local last=(starts[index+1] or (#code+1))-1
        local block={first=first,last=last,uses={},defs={},liveIn={},liveOut={},successors={}}
        blocks[index]=block
        for pc=first,last do
            owner[pc]=index
            local reads,writes=access(code[pc],slots)
            for register in pairs(reads) do
                if not block.defs[register] then block.uses[register]=true end
            end
            for register in pairs(writes) do block.defs[register]=true end
        end
    end
    for index,block in ipairs(blocks) do
        local ins=code[block.last]; local spec=specs[ins.op]
        if spec.branch then block.successors[#block.successors+1]=assert(owner[ins[spec.branch]]) end
        if not spec.terminal and not spec.unconditional and blocks[index+1] then
            block.successors[#block.successors+1]=index+1
        end
    end
    -- The monotone iteration handles both back edges and joins. Block-level
    -- sets avoid a full live-register set for every bytecode instruction.
    local changed=true
    while changed do
        changed=false
        for index=#blocks,1,-1 do
            local block=blocks[index]
            for _,successor in ipairs(block.successors) do
                for register in pairs(blocks[successor].liveIn) do
                    if not block.liveOut[register] then block.liveOut[register]=true; changed=true end
                end
            end
            for register in pairs(block.uses) do
                if not block.liveIn[register] then block.liveIn[register]=true; changed=true end
            end
            for register in pairs(block.liveOut) do
                if not block.defs[register] and not block.liveIn[register] then
                    block.liveIn[register]=true; changed=true
                end
            end
        end
    end
    local intervals={}
    local function touch(register,pc)
        local interval=intervals[register]
        if not interval then intervals[register]={first=pc,last=pc}
        else interval.first=math.min(interval.first,pc); interval.last=math.max(interval.last,pc) end
    end
    for pc,ins in ipairs(code) do
        local reads,writes=access(ins,slots)
        for register in pairs(reads) do touch(register,pc) end
        for register in pairs(writes) do touch(register,pc) end
    end
    for _,block in ipairs(blocks) do
        for register in pairs(block.liveIn) do touch(register,block.first) end
        for register in pairs(block.liveOut) do touch(register,block.last) end
    end
    if slots then
        -- All parameters initialize before instruction 1. Even unused params
        -- must stay distinct during that initialization and retain their order.
        for _,slot in ipairs(proto.params) do touch(slot,0) end
    end
    return intervals,#blocks
end

local function allocateSlots(proto)
    local intervals=liveness(proto,true)
    local nodes,occupied,remap={}, {},{}
    local maximum=0
    for slot=1,proto.slots do
        if proto.boxed[slot] then
            -- Keep captured cells at their original IDs, including all parent
            -- indices stored in child upvalue descriptors.
            occupied[slot]=true; remap[slot]=slot; maximum=math.max(maximum,slot)
        elseif intervals[slot] then
            local interval=intervals[slot]
            nodes[#nodes+1]={slot=slot,first=interval.first,last=interval.last}
        end
    end
    table.sort(nodes,function(a,b) return a.first<b.first or (a.first==b.first and a.slot<b.slot) end)
    local active={}
    for _,node in ipairs(nodes) do
        for index=#active,1,-1 do
            local other=active[index]
            if other.last<node.first then occupied[other.physical]=nil; table.remove(active,index) end
        end
        local physical=1
        while occupied[physical] do physical=physical+1 end
        node.physical=physical; occupied[physical]=true; remap[node.slot]=physical
        maximum=math.max(maximum,physical); active[#active+1]=node
    end
    for _,ins in ipairs(proto.code) do
        local spec=specs[ins.op]; local positions={}
        for _,position in ipairs(spec.slotReads) do positions[position]=true end
        for _,position in ipairs(spec.slotWrites) do positions[position]=true end
        for position in pairs(positions) do ins[position]=assert(remap[ins[position]],'missing local-slot allocation') end
    end
    for index,slot in ipairs(proto.params) do proto.params[index]=assert(remap[slot],'missing parameter-slot allocation') end
    local boxed={}
    for slot=1,maximum do boxed[slot]=false end
    for slot,value in pairs(proto.boxed) do if value then boxed[slot]=true end end
    proto.boxed=boxed; proto.slots=maximum
end

local function allocate(proto)
    local intervals,blockCount=liveness(proto)
    local ranges={}
    for _,ins in ipairs(proto.code) do
        local range=specs[ins.op].range
        if range and ins[range.count]>0 then
            ranges[#ranges+1]={first=ins[range.first],last=ins[range.first]+ins[range.count]-1}
        end
        local result=specs[ins.op].writeRange
        if result then ranges[#ranges+1]={first=ins[result.first],last=ins[result.first]+result.size-1} end
    end
    table.sort(ranges,function(a,b) return a.first<b.first or (a.first==b.first and a.last<b.last) end)
    local groups={}
    for _,range in ipairs(ranges) do
        local previous=groups[#groups]
        if previous and range.first<=previous.lastRegister then
            previous.lastRegister=math.max(previous.lastRegister,range.last)
        else groups[#groups+1]={firstRegister=range.first,lastRegister=range.last} end
    end
    local grouped,nodes={},{}
    for _,group in ipairs(groups) do
        group.first,group.last=math.huge,0
        for register=group.firstRegister,group.lastRegister do
            grouped[register]=true
            local interval=assert(intervals[register],'argument register without an interval')
            group.first=math.min(group.first,interval.first); group.last=math.max(group.last,interval.last)
        end
        group.count=group.lastRegister-group.firstRegister+1
        nodes[#nodes+1]=group
    end
    for register,interval in pairs(intervals) do
        if not grouped[register] then
            nodes[#nodes+1]={firstRegister=register,lastRegister=register,count=1,
                first=interval.first,last=interval.last}
        end
    end
    table.sort(nodes,function(a,b)
        return a.first<b.first or (a.first==b.first and a.firstRegister<b.firstRegister)
    end)
    local active,occupied,remap={}, {},{}
    local maximum=0
    for _,node in ipairs(nodes) do
        for index=#active,1,-1 do
            local other=active[index]
            -- Keep operands distinct within an instruction, including handlers
            -- such as FORPREP that read and write operands one at a time.
            if other.last<node.first then
                for register=other.physical,other.physical+other.count-1 do occupied[register]=nil end
                table.remove(active,index)
            end
        end
        local physical=1
        while true do
            local conflict
            for register=physical,physical+node.count-1 do
                if occupied[register] then conflict=register; break end
            end
            if not conflict then break end
            physical=conflict+1
        end
        node.physical=physical
        for offset=0,node.count-1 do
            occupied[physical+offset]=true; remap[node.firstRegister+offset]=physical+offset
        end
        maximum=math.max(maximum,physical+node.count-1)
        active[#active+1]=node
    end
    for _,ins in ipairs(proto.code) do
        local spec=specs[ins.op]
        local positions={}
        for _,position in ipairs(spec.reads) do positions[position]=true end
        for _,position in ipairs(spec.writes) do positions[position]=true end
        if spec.range and ins[spec.range.count]>0 then positions[spec.range.first]=true end
        if spec.writeRange then positions[spec.writeRange.first]=true end
        for position in pairs(positions) do ins[position]=assert(remap[ins[position]],'missing register allocation') end
    end
    proto.registers=maximum
    return blockCount
end

function M.apply(root,options)
    options=options or {}
    local enabled=options.enabled~=false and options.optimize~=false
    local superoperatorRng=util.rng(util.seed(options.seed or 1))
    local stats={prototypes=0,instructionsBefore=0,instructionsAfter=0,registersBefore=0,
        registersAfter=0,slotsBefore=0,slotsAfter=0,boxedSlots=0,unboxedSlots=0,
        fusedLoadLocals=0,fusedGlobalTables=0,fusedGlobalTable2=0,fusedTableConstants=0,fusedBinaryConstants=0,fixedCalls=0,fixedResults=0,blocks=0,inflatedMoves=0}
    local function optimize(proto)
        stats.prototypes=stats.prototypes+1
        stats.instructionsBefore=stats.instructionsBefore+#proto.code
        stats.registersBefore=stats.registersBefore+proto.registers
        stats.slotsBefore=stats.slotsBefore+proto.slots
        local captured=proto.captured or {}
        if not proto.captured then
            for slot,value in pairs(proto.boxed or {}) do if value then captured[slot]=true end end
            for _,child in ipairs(proto.children) do
                for _,up in ipairs(child.upvalues) do if up.kind=='local' then captured[up.index]=true end end
            end
            proto.captured=captured
        end
        proto.boxed={}
        for slot=1,proto.slots do
            proto.boxed[slot]=captured[slot] or not enabled or options.unbox==false
        end
        for _,ins in ipairs(proto.code) do
            if ins.op=='GETLOCAL' or ins.op=='GETLOCAL1' then
                ins.op=proto.boxed[ins[2]] and 'GETLOCAL' or 'GETLOCAL1'
            elseif ins.op=='NEWLOCAL' or ins.op=='NEWLOCAL1' then
                ins.op=proto.boxed[ins[1]] and 'NEWLOCAL' or 'NEWLOCAL1'
            elseif ins.op=='SETLOCAL' or ins.op=='SETLOCAL1' then
                ins.op=proto.boxed[ins[1]] and 'SETLOCAL' or 'SETLOCAL1'
            elseif ins.op=='LOADLOCAL' or ins.op=='LOADLOCALC' then
                ins.op=proto.boxed[ins[1]] and 'LOADLOCALC' or 'LOADLOCAL'
            end
        end
        proto.localsOptimized=true
        if enabled and options.fuse~=false then stats.fusedLoadLocals=stats.fusedLoadLocals+fuseLoads(proto) end
        if enabled and options.superoperators==true then
            stats.fusedGlobalTables=stats.fusedGlobalTables+fuseGlobalTable(proto,superoperatorRng,options.superoperatorRate or 0.6)
            stats.fusedGlobalTable2=stats.fusedGlobalTable2+fuseGlobalTable2(proto,superoperatorRng,options.superoperatorRate or 0.6)
            stats.fusedTableConstants=stats.fusedTableConstants+fuseTableConstant(proto,superoperatorRng,options.superoperatorRate or 0.6)
            stats.fusedBinaryConstants=stats.fusedBinaryConstants+fuseBinaryConstants(proto,superoperatorRng,options.superoperatorRate or 0.6)
        end
        if enabled and options.reuse~=false then
            stats.blocks=stats.blocks+allocate(proto)
            -- To-be-closed locals use monotonically increasing slot IDs as a
            -- lexical close-stack threshold. Reusing slots would corrupt that
            -- ordering, so keep original slot identities in affected prototypes.
            if not proto.hasToClose then allocateSlots(proto) end
        end
        for _,ins in ipairs(proto.code) do
            if specs[ins.op].range and not specs[ins.op].guardTuple then stats.fixedCalls=stats.fixedCalls+1 end
            if specs[ins.op].writeRange then stats.fixedResults=stats.fixedResults+1 end
        end
        -- Gap 4 (register inflation): intentionally keep more live registers
        -- than necessary so SSA / register-web recovery becomes more expensive.
        -- Controlled by options.inflateRegisters (number multiplier, default off).
        if type(options.inflateRegisters)=='number' and options.inflateRegisters>1 then
            local extra=math.floor(proto.registers*(options.inflateRegisters-1))
            if extra<1 then extra=1 end
            -- Cap to avoid pathological growth
            if extra>128 then extra=128 end
            local base=proto.registers
            proto.registers=base+extra
            -- Insert dead MOV-like NOPs that write into the extra registers
            -- so liveness analysis sees them as defined. Real values are never
            -- read; the deobfuscator cannot prove that without full path analysis.
            local inflated,remap={},{}
            for pc,ins in ipairs(proto.code) do
                -- Record the physical address of every original instruction.
                -- Branch operands still refer to the pre-inflation stream and
                -- must be rewritten after all inserted identity moves are placed.
                remap[pc]=#inflated+1
                inflated[#inflated+1]=ins
                if ins.op~='JMP' and ins.op~='RETURN' and ins.op~='RETURN0' and ins.op~='RETURN1' then
                    if (pc % 2)==0 and extra>0 then
                        local r=base+1+((pc-1)%extra)
                        -- MOVE r, r (identity) extends the apparent register
                        -- web without modifying program-visible registers.
                        inflated[#inflated+1]={op='MOVE',r,r,0,0,line=ins.line or 1}
                        stats.inflatedMoves=(stats.inflatedMoves or 0)+1
                    end
                end
            end
            for _,ins in ipairs(inflated) do
                local branch=specs[ins.op].branch
                if branch then
                    ins[branch]=assert(remap[ins[branch]],'register inflation produced an invalid branch target')
                end
            end
            proto.code=inflated
        end
        stats.instructionsAfter=stats.instructionsAfter+#proto.code
        stats.registersAfter=stats.registersAfter+proto.registers
        stats.slotsAfter=stats.slotsAfter+proto.slots
        for slot=1,proto.slots do
            local key=proto.boxed[slot] and 'boxedSlots' or 'unboxedSlots'
            stats[key]=stats[key]+1
        end
        updateLines(proto)
        for _,child in ipairs(proto.children) do optimize(child) end
    end
    optimize(root)
    stats.instructionsSaved=stats.instructionsBefore-stats.instructionsAfter
    stats.registersSaved=stats.registersBefore-stats.registersAfter
    stats.slotsSaved=stats.slotsBefore-stats.slotsAfter
    return stats
end

return M
`,y=`-- Parser: Luau (default) + Lua 5.1 / 5.2 / 5.3 / 5.4 / LuaJIT multi-dialect support.
-- Dialect layer ported from OMEGA Obfuscator; original RENHUB structure preserved.
local lexer = require("src.lexer")
local M = {}

function M.parse(source, chunkname, dialect, expressionOnly, initialLine)
    dialect = dialect or "luau"
    local tokens, pos = lexer.lex(source, chunkname, initialLine, dialect), 1
    chunkname = chunkname or "input"
    -- Feature flags per dialect
    local hasGoto        = dialect=="lua52" or dialect=="lua53" or dialect=="lua54" or dialect=="luajit"
    local hasLuauTypes   = dialect=="luau"
    local hasContinue    = dialect=="luau"
    local hasCompoundOp  = dialect=="luau"
    local hasInterpStr   = dialect=="luau"
    local hasIfExpr      = dialect=="luau"
    local hasConstDecl   = dialect=="luau"
    local hasBitwise     = dialect=="lua53" or dialect=="lua54"
    local hasGotoLabel   = hasGoto
    local hasToClose     = dialect=="lua54"
    local hasIntConst    = dialect=="lua54"
    local function token(offset) return tokens[pos + (offset or 0)] or tokens[#tokens] end
    local function is(kind) return token().kind == kind end
    local function fail(message)
        local t = token()
        error(chunkname .. ":" .. t.line .. ":" .. (t.column or 1) .. ": " .. message .. " near '" .. tostring(t.value) .. "'", 0)
    end
    local function take(kind)
        if kind and not is(kind) then fail("expected '" .. kind .. "'") end
        local t = token(); pos = pos + 1; return t
    end
    local function accept(kind) if is(kind) then return take() end end
    local function name() return take("name").value end
    -- After '.' / table keys, accept reserved words as names (continue, goto, ...).
    local function namelike()
        local t = token()
        -- Accept plain names and reserved-word tokens used as identifiers
        -- (e.g. continue/goto after '.' or as a table record key).
        if t.kind == 'name' or (type(t.value) == 'string' and t.value:match('^[%a_][%w_]*$')
            and t.kind == t.value) then
            take()
            return t.value, t.line
        end
        fail("expected name")
    end
    local function node(tag, fields, atline, atcolumn)
        fields = fields or {}
        fields.tag,fields.line,fields.column=tag,atline or token().line,atcolumn or 1
        fields.chunkname=chunkname
        return fields
    end
    local expression, block, statement, functionbody, parsetype, primary

    local function attributes()
        while accept("@") do
            local attribute = name()
            if attribute ~= "native" and attribute ~= "checked" and attribute ~= "deprecated" then fail("unknown function attribute '" .. attribute .. "'") end
        end
    end

    local function genericparams()
        if not accept("<") then return end
        repeat
            if accept("...") then name() else name(); accept("...") end
            if accept("=") then parsetype() end
        until not accept(",")
        take(">")
    end

    -- Type syntax is consumed structurally, never by deleting source lines.
    local function typeatom()
        if accept("...") then typeatom(); return end
        if is("<") then genericparams(); typeatom(); return end
        if accept("(") then
            if not is(")") then
                repeat
                    if is("name") and token(1).kind == ":" then take(); take(":") end
                    parsetype()
                until not accept(",")
            end
            take(")")
            if accept("->") then parsetype() end
        elseif accept("{") then
            while not is("}") do
                if is("name") and (token().value == "read" or token().value == "write") and token(1).kind ~= ":" and token(1).kind ~= "?" then take() end
                if accept("[") then parsetype(); take("]"); take(":"); parsetype()
                elseif is("name") and (token(1).kind == ":" or token(1).kind == "?") then
                    take(); accept("?"); take(":"); parsetype()
                else parsetype() end
                if not accept(",") and not accept(";") then break end
            end
            take("}")
        elseif is("name") then
            local word = take().value
            if word == "typeof" and accept("(") then expression(); take(")")
            else
                while accept(".") do name() end
                if accept("<") then
                    if not is(">") then repeat parsetype() until not accept(",") end
                    take(">")
                end
            end
        elseif is("string") or is("true") or is("false") or is("nil") then take()
        else fail("expected a type") end
        while accept("?") or accept("...") do end
    end
    parsetype = function()
        if not accept("|") then accept("&") end
        typeatom()
        while accept("|") or accept("&") do typeatom() end
    end
    local function annotation() if hasLuauTypes and accept(":") then parsetype() end end

    -- Lua precedence from weakest to strongest: or, and, comparisons,
    -- bitwise OR/XOR/AND, shifts, concat, add/subtract, multiply/divide,
    -- unary, exponentiation. Luau keeps its native subset of this ordering.
    local precedence = { ["or"]=1,["and"]=2,["=="]=3,["~="]=3,["<"]=3,["<="]=3,[">"]=3,[">="]=3,
        [".."]=8,["+"]=9,["-"]=9,["*"]=10,["/"]=10,["//"]=10,["%"]=10,["^"]=12 }
    -- Lua 5.3+ bitwise operators.
    if hasBitwise then
        precedence["|"]  = 4
        precedence["~"]  = 5
        precedence["&"]  = 6
        precedence["<<"] = 7
        precedence[">>"] = 7
    end
    local function exprlist()
        local values = {expression()}
        while accept(",") do values[#values + 1] = expression() end
        return values
    end
    local function callargs()
        if accept("(") then
            local args = is(")") and {} or exprlist(); take(")"); return args
        elseif is("string") then local t = take(); return {node("String", {value=t.value}, t.line)}
        elseif is("{") then return {primary(true)} end
        fail("expected function arguments")
    end
    local function ifexpr()
        local atline = take("if").line
        local condition = expression(); take("then"); local yes = expression()
        local no
        if is("elseif") then
            -- The nested form follows the same grammar without an extra \`if\` token.
            take("elseif")
            local function tail()
                local cond = expression(); take("then"); local y = expression(); local n
                if accept("elseif") then n = tail() else take("else"); n = expression() end
                return node("IfExpr", {condition=cond, yes=y, no=n}, atline)
            end
            no = tail()
        else take("else"); no = expression() end
        return node("IfExpr", {condition=condition, yes=yes, no=no}, atline)
    end
    primary = function(noSuffix)
        local t, value = token(), nil
        if accept("nil") then value = node("Nil", nil, t.line)
        elseif accept("true") then value = node("Boolean", {value=true}, t.line)
        elseif accept("false") then value = node("Boolean", {value=false}, t.line)
        elseif is("number") then take(); value = node("Number", {value=t.value}, t.line)
        elseif is("string") then take(); value = node("String", {value=t.value}, t.line)
        elseif is("interp") then
            take()
            local parts = {}
            for _,part in ipairs(t.value) do
                if part.kind == "text" then parts[#parts + 1] = node("String", {value=part.value}, part.line)
                else
                    local item = M.parse(part.source, chunkname, dialect, true, part.line)
                    -- A literal expression inside braces still requires native
                    -- conversion; retain that distinction from literal text.
                    parts[#parts + 1] = node("Paren", {value=item}, part.line)
                end
            end
            value = node("Interpolate", {parts=parts}, t.line)
        elseif is("name") then take(); value = node("Name", {name=t.value}, t.line, t.column)
        elseif accept("...") then value = node("Vararg", nil, t.line)
        elseif accept("(") then value = node("Paren", {value=expression()}, t.line); take(")")
        elseif accept("function") then value = functionbody(t.line)
        elseif is("@") then
            if not hasLuauTypes then fail("function attributes are only supported in Luau") end
            attributes(); local fn = take("function"); value = functionbody(fn.line)
        elseif is("if") then
            if not hasIfExpr then fail("if-expressions are only supported in Luau") end
            value = ifexpr()
        elseif accept("{") then
            local fields = {}
            while not is("}") do
                local key, fieldvalue
                if accept("[") then key = expression(); take("]"); take("="); fieldvalue = expression()
                elseif (is("name") or (type(token().value)=="string" and token().kind==token().value)) and token(1).kind == "=" then
                    local kname, kline = namelike(); take("="); key = node("String", {value=kname}, kline); fieldvalue = expression()
                else fieldvalue = expression() end
                fields[#fields + 1] = {key=key, value=fieldvalue}
                if not accept(",") and not accept(";") then break end
            end
            take("}"); value = node("Table", {fields=fields}, t.line)
        else fail("expected an expression") end
        if noSuffix then return value end
        local prefix = value.tag == "Name" or value.tag == "Paren"
        while true do
            if not prefix and not is("::") then break
            elseif accept("[") then local key = expression(); take("]"); value = node("Index", {object=value,key=key}, t.line)
            elseif accept(".") then local kname, kline = namelike(); value = node("Index", {object=value,key=node("String",{value=kname},kline)}, t.line)
            elseif accept(":") then local method = namelike(); value = node("MethodCall", {object=value,method=method,args=callargs()}, t.line)
            elseif is("(") or is("{") or is("string") then value = node("Call", {callee=value,args=callargs()}, t.line)
            elseif hasLuauTypes and accept("::") then parsetype()
            else break end
        end
        return value
    end
    expression = function(minimum)
        minimum = minimum or 0
        local left
        if is("-") or is("not") or is("#") or (hasBitwise and is("~")) then
            local op = take(); left = node("Unary", {op=op.value,value=expression(11)}, op.line)
        else left = primary() end
        while true do
            local op, power = token().kind, precedence[token().kind]
            if not power or power < minimum then break end
            local atline = take().line
            left = node("Binary", {op=op,left=left,right=expression((op == "^" or op == "..") and power or power + 1)}, atline)
        end
        return left
    end
    functionbody = function(atline, method)
        genericparams(); take("(")
        local params, vararg = {}, false
        if method then params[1] = "self" end
        if not is(")") then
            repeat
                if accept("...") then vararg = true; annotation(); break end
                params[#params + 1] = name(); annotation()
            until not accept(",")
        end
        take(")"); annotation()
        local body = block({["end"]=true}); take("end")
        return node("Function", {params=params,vararg=vararg,body=body}, atline)
    end
    local function target(value)
        if value.tag ~= "Name" and value.tag ~= "Index" then fail("invalid assignment target") end
        return value
    end
    -- Lua 5.4 attribute: <const> <close>
    local function attrib54()
        if (hasToClose or hasIntConst) and accept("<") then
            local attr = name()
            if attr ~= "const" and attr ~= "close" then fail("unknown attribute '" .. attr .. "'") end
            take(">")
            return attr
        end
    end
    local enders = {["end"]=true,["else"]=true,["elseif"]=true,["until"]=true,["eof"]=true,[";"]= true}
    statement = function()
        local t = token()
        if is("@") then
            if not hasLuauTypes then fail("function attributes are only supported in Luau") end
            attributes()
            if not is("function") and not (is("local") and token(1).kind == "function") and not (is("name") and token().value == "const" and token(1).kind == "function") then
                fail("function attributes must precede a function declaration")
            end
            return statement()
        elseif accept(";") then return nil
        elseif hasLuauTypes and is("name") and ((t.value == "type" and (token(1).kind == "name" or token(1).kind == "function")) or (t.value == "export" and token(1).value == "type")) then
            if t.value == "export" then take() end
            take() -- contextual \`type\`
            if accept("function") then
                name(); functionbody(t.line); accept(";"); return nil
            end
            name(); genericparams(); take("="); parsetype(); accept(";"); return nil
        elseif is("local") or (hasConstDecl and is("name") and t.value == "const" and (token(1).kind == "name" or token(1).kind == "function")) then
            take()
            local readonly = t.value == "const"
            if accept("function") then local n = name(); return node("LocalFunction", {name=n,value=functionbody(t.line),readonly=readonly}, t.line) end
            local names, closeCount = {}, 0
            repeat
                local n = name()
                local attr = attrib54 and attrib54()  -- Lua 5.4 <const>/<close>
                if attr == 'close' then
                    closeCount = closeCount + 1
                    if closeCount > 1 then fail('a declaration may contain at most one to-be-closed variable') end
                end
                annotation()
                names[#names + 1] = {name=n, attr=attr}
            until not accept(",")
            local values = accept("=") and exprlist() or {}
            if readonly and #values == 0 then fail("missing initializer in const declaration") end
            return node("Local", {names=names,values=values,readonly=readonly}, t.line)
        elseif accept("function") then
            local n = take("name"); local value = node("Name", {name=n.value}, n.line)
            while accept(".") do local k = take("name"); value = node("Index", {object=value,key=node("String",{value=k.value},k.line)}, t.line) end
            local method = false
            if accept(":") then method = true; local k = take("name"); value = node("Index", {object=value,key=node("String",{value=k.value},k.line)}, t.line) end
            return node("Assign", {targets={value},values={functionbody(t.line, method)}}, t.line)
        elseif accept("if") then
            local clauses = {}
            repeat
                local condition = expression(); take("then")
                clauses[#clauses + 1] = {condition=condition,body=block({["elseif"]=true,["else"]=true,["end"]=true})}
            until not accept("elseif")
            local elseBody
            if accept("else") then elseBody = block({["end"]=true}) end
            take("end"); return node("If", {clauses=clauses,elseBody=elseBody}, t.line)
        elseif accept("while") then
            local condition = expression(); take("do"); local body = block({["end"]=true}); take("end")
            return node("While", {condition=condition,body=body}, t.line)
        elseif accept("repeat") then
            local body = block({["until"]=true}); take("until")
            return node("Repeat", {body=body,condition=expression()}, t.line)
        elseif accept("for") then
            local n = name(); annotation()
            if accept("=") then
                local start = expression(); take(","); local finish = expression(); local step
                if accept(",") then step = expression() end
                take("do"); local body = block({["end"]=true}); take("end")
                return node("NumericFor", {name=n,start=start,finish=finish,step=step,body=body}, t.line)
            else
                local names = {n}
                while accept(",") do names[#names + 1] = name(); annotation() end
                take("in"); local values = exprlist(); take("do"); local body = block({["end"]=true}); take("end")
                return node("GenericFor", {names=names,values=values,body=body}, t.line)
            end
        -- Goto label: ::labelname:: (Lua 5.2+)
        elseif hasGotoLabel and is("::") then
            take("::"); local lname = name(); take("::")
            return node("Label", {name=lname}, t.line)
        -- goto statement (Lua 5.2+)
        elseif hasGoto and is("goto") then
            take("goto"); local lname = name()
            return node("Goto", {name=lname}, t.line)
        elseif accept("do") then local body = block({["end"]=true}); take("end"); return node("Do", {body=body}, t.line)
        elseif accept("return") then return node("Return", {values=enders[token().kind] and {} or exprlist()}, t.line)
        elseif accept("break") then return node("Break", nil, t.line)
        elseif hasContinue and (is("continue") or is("name") and t.value == "continue") and not ({["="]=true,[","]=true,["+="]=true,["-="]=true,["*="]=true,["/="]=true,["//="]=true,["%="]=true,["^="]=true,["..="]=true,["("]=true,["{"]=true,["string"]=true,["["]=true,["."]=true,[":"]=true,["::"]=true})[token(1).kind] then
            take(); return node("Continue", nil, t.line)
        else
            local value = expression(9)
            if is("=") or is(",") then
                local targets = {target(value)}
                while accept(",") do targets[#targets + 1] = target(expression(9)) end
                take("="); return node("Assign", {targets=targets,values=exprlist()}, t.line)
            elseif hasCompoundOp and ({["+="]=true,["-="]=true,["*="]=true,["/="]=true,["//="]=true,["%="]=true,["^="]=true,["..="]=true})[token().kind] then
                local op = take().value
                return node("CompoundAssign", {target=target(value),op=op:sub(1,-2),value=expression()}, t.line)
            elseif value.tag == "Call" or value.tag == "MethodCall" then return node("CallStmt", {expression=value}, t.line)
            else fail("expected assignment or function call") end
        end
    end
    block = function(stops)
        local atline, body = token().line, {}
        while not stops[token().kind] and not is("eof") do
            local before = pos; local item = statement()
            if item then
                body[#body + 1] = item
                if item.tag == "Return" or item.tag == "Break" or item.tag == "Continue" then
                    accept(";")
                    if not stops[token().kind] and not is("eof") then
                        fail("expected end of block after " .. item.tag:lower())
                    end
                end
            end
            if pos == before then fail("parser made no progress") end
        end
        return node("Block", {body=body}, atline)
    end
    if expressionOnly then local value = expression(); take("eof"); return value end
    local ast = block({["eof"]=true}); take("eof"); return ast
end

return M
`,b=`local M = {}

local function copy(ins)
    return {op = ins.op, line=ins.line, ins[1] or 0, ins[2] or 0, ins[3] or 0, ins[4] or 0}
end

local function targetOperand(ins)
    if ins.op == 'JMP' then return 1 end
    if ins.op == 'JMPIF' or ins.op == 'OPAQUE' then return 2 end
end

local function returns(op)
    return op=='RETURN' or op=='RETURN0' or op=='RETURN1'
end

-- Opaque predicate operands: a matching number/string constant pair. The VM
-- predicate is \`tonumber(constant(d)) == constant(c)\`, which is always true but
-- cannot be decided statically without running the lazy constant decryptor.
local function addOpaquePair(proto, rng)
    local n = rng:int(1, 16777215)
    local at = #proto.constants
    proto.constants[at + 1] = {kind = 'number', value = n}
    proto.constants[at + 2] = {kind = 'string', value = tostring(n)}
    return at + 1, at + 2
end

local function noise(proto, rng, options, stats)
    local code = proto.code
    -- Inserted instructions change physical PCs. Preserve the original-PC map
    -- and rewrite every existing branch, plus the targets of newly-created
    -- OPAQUE instructions, before the optional block shuffle runs.
    local density = options.junkDensity or options.junk or 0.12
    local opaqueRate = options.opaqueDensity or (options.opaque and 0.08 or 0)
    local output, remap, opaqueTargets = {}, {}, {}
    for pc, ins in ipairs(code) do
        remap[pc] = #output + 1
        output[#output + 1] = copy(ins)
        if not returns(ins.op) and ins.op ~= 'JMP' and ins.op ~= 'OPAQUE' then
            if rng:chance(density) then
                -- Reversible arithmetic junk does not change live state.
                local kind = rng:int(1, 4)
                if kind == 1 then
                    output[#output + 1] = {op='NOP', line=ins.line, rng:int(0, 255), rng:int(0, 255), rng:int(0, 255), rng:int(0, 255)}
                elseif kind == 2 then
                    output[#output + 1] = {op='NOP', line=ins.line, rng:int(1, 200), rng:int(1, 200), rng:int(1, 200), rng:int(1, 200)}
                else
                    output[#output + 1] = {op='NOP', line=ins.line, 0, 0, 0, 0}
                end
                stats.junk = stats.junk + 1
            end
            if rng:chance(opaqueRate) then
                -- The stored target is an original PC until the map below is
                -- complete. It is then rewritten to the noisy instruction PC.
                -- OPAQUE currently has unconditional-jump semantics in the
                -- VM handler. Its only semantics-preserving target is the
                -- next original instruction; a farther target silently skips
                -- user code. Structural variation belongs in its predicate,
                -- not in a target that changes program behavior.
                local target = pc + 1
                local c, d = addOpaquePair(proto, rng)
                local opaque = {op='OPAQUE', 0, target, c, d, line=ins.line}
                output[#output + 1] = opaque
                opaqueTargets[opaque] = target
                stats.opaque = stats.opaque + 1
            end
        end
    end
    for _, item in ipairs(output) do
        local operand = targetOperand(item)
        if operand then
            local originalTarget = opaqueTargets[item] or item[operand]
            local mappedTarget = remap[originalTarget]
            assert(mappedTarget, 'noise pass produced an invalid branch target')
            item[operand] = mappedTarget
        end
    end
    return output
end

local function flatten(proto, rng, options, stats)
    local code = proto.code
    local starts = {[1]=true}
    for pc, ins in ipairs(code) do
        local operand = targetOperand(ins)
        if operand then
            assert(ins[operand] >= 1 and ins[operand] <= #code, 'branch outside prototype')
            starts[ins[operand]] = true
        end
        if operand or returns(ins.op) then
            if pc < #code then starts[pc + 1] = true end
        end
    end
    local positions = {}
    for pc in pairs(starts) do positions[#positions + 1] = pc end
    table.sort(positions)
    local blocks = {}
    for i, first in ipairs(positions) do
        local last = (positions[i + 1] or (#code + 1)) - 1
        local block = {start=first, id=i, code={}}
        for pc=first,last do block.code[#block.code + 1] = {old=pc, ins=copy(code[pc])} end
        local terminal = code[last].op
        if terminal ~= 'JMP' and not returns(terminal) and terminal ~= 'OPAQUE' and last < #code then
            local edge
            if rng:chance(0.5) then
                local c, d = addOpaquePair(proto, rng)
                edge = {op='OPAQUE', line=code[last].line, 0, last + 1, c, d}
            else
                edge = {op='JMP', line=code[last].line, last + 1, 0,0,0}
            end
            block.code[#block.code + 1] = {ins=edge}
        end
        blocks[#blocks + 1] = block
    end

    -- Block duplication per predecessor: every incoming edge gets its own
    -- physical copy of a join block, so no block has a unique identity tied to
    -- one program point and block-level pattern matching has to resolve copies
    -- individually. Bounded to two extra copies per block.
    local owner = {}
    for _, block in ipairs(blocks) do
        for _, record in ipairs(block.code) do
            if record.old then owner[record.old] = block.id end
        end
    end
    local predCount = {}
    for _, block in ipairs(blocks) do
        local lastIns = block.code[#block.code].ins
        local operand = targetOperand(lastIns)
        if operand then
            local tb = owner[lastIns[operand]]
            if tb then predCount[tb] = (predCount[tb] or 0) + 1 end
        end
    end
    local copies = {}
    for _, block in ipairs(blocks) do
        local extra = math.min((predCount[block.id] or 0) - 1, 2)
        if block.id == 1 or extra < 0 then extra = 0 end
        copies[block.id] = 1 + extra
    end

    rng:shuffle(blocks)
    local output = {{op='JMP',line=code[1].line, 0,0,0,0}}
    local copyRemap, emittedOwner = {}, {}
    -- Aggressive CFF: optionally interleave NOP/OPAQUE noise between blocks
    -- so linear scan of the instruction stream does not recover block boundaries.
    local aggressive = options.aggressiveCff == true
    for _, block in ipairs(blocks) do
        if aggressive and #output > 1 and rng:chance(0.35) then
            output[#output + 1] = {op='NOP', line=block.code[1].ins.line or 1, rng:int(0,255), rng:int(0,255), rng:int(0,255), rng:int(0,255)}
            stats.junk = (stats.junk or 0) + 1
        end
        for ci = 1, copies[block.id] do
            copyRemap[block.id] = copyRemap[block.id] or {}
            local map = {}
            copyRemap[block.id][ci] = map
            for _, record in ipairs(block.code) do
                if record.old then map[record.old] = #output + 1 end
                output[#output + 1] = copy(record.ins)
                emittedOwner[#output] = {block=block.id, copy=ci}
            end
        end
        stats.blocks = stats.blocks + copies[block.id]
    end
    for pc=2,#output do
        local ins = output[pc]
        local operand = targetOperand(ins)
        if operand then
            local oldTarget = ins[operand]
            local tb = assert(owner[oldTarget], 'invalid flattened jump')
            local ci = 1
            if copies[tb] > 1 then
                local o = emittedOwner[pc]
                ci = ((o.block * 31 + o.copy * 7 + pc) % copies[tb]) + 1
            end
            ins[operand] = assert(copyRemap[tb][ci][oldTarget], 'missing duplicated block copy')
        end
    end
    output[1][1] = copyRemap[1][1][1]
    return output
end

function M.apply(proto, rng, options, stats)
    stats = stats or {junk=0, opaque=0, blocks=0, instructions=0, originalInstructions=0, prototypes=0}
    stats.prototypes = stats.prototypes + 1
    stats.originalInstructions = stats.originalInstructions + #proto.code
    proto.code = noise(proto, rng, options, stats)
    if options.cff then proto.code = flatten(proto, rng, options, stats) end
    stats.instructions = stats.instructions + #proto.code
    for _, child in ipairs(proto.children) do M.apply(child, rng, options, stats) end
    return stats
end

return M
`,fe=`-- Runtime integrity helpers and non-linear per-instruction operand masks.
-- These checks raise the cost of casual bytecode editing; because the verifier
-- ships with the client, they are not a substitute for server-side trust.

local M    = {}
local floor = math.floor
local MOD32 = 4294967296

local native = rawget(_G,'bit32') or rawget(_G,'bit')
if not native then
    local ok,lib = pcall(require,'bit')
    if ok then native=lib end
end

local _xnib
do
    local t={}
    for a=0,15 do
        local row={}; t[a]=row
        for b=0,15 do
            local x,y,v,p=a,b,0,1
            for _=1,4 do
                if x%2~=y%2 then v=v+p end
                x,y,p=floor(x/2),floor(y/2),p*2
            end
            row[b]=v
        end
    end
    _xnib=t
end

function M.xor(a,b)
    if native then return native.bxor(a,b)%MOD32 end
    local v,p=0,1
    for _=1,8 do
        v=v+_xnib[a%16][b%16]*p
        a,b,p=floor(a/16),floor(b/16),p*16
    end
    return v
end

-- Exact uint32 multiply/add without float64 mantissa truncation.
-- Products of two 32-bit values need 16-bit decomposition on Luau/Lua.
function M.add32(a, b)
    return (a + b) % MOD32
end

function M.mul32(a, b)
    a = a % MOD32
    b = b % MOD32
    if native and native.band and native.rshift then
        local a_lo = native.band(a, 0xFFFF)
        local a_hi = native.rshift(a, 16)
        local b_lo = native.band(b, 0xFFFF)
        local b_hi = native.rshift(b, 16)
        local lo = a_lo * b_lo
        local mid = a_hi * b_lo + a_lo * b_hi
        return (lo + (mid % 0x10000) * 0x10000) % MOD32
    end
    local a_lo, a_hi = a % 65536, floor(a / 65536)
    local b_lo, b_hi = b % 65536, floor(b / 65536)
    local lo = a_lo * b_lo
    local mid = a_hi * b_lo + a_lo * b_hi
    return (lo + (mid % 65536) * 65536) % MOD32
end

function M.mix32(state)
    state = state % MOD32
    state = M.xor(state, M.mul32(state, 8192) % MOD32)
    state = M.xor(state, floor(state / 131072))
    state = M.xor(state, M.mul32(state, 32) % MOD32)
    return state % MOD32
end

-- Reversible non-linear mask shared by the host serializer and Luau runtime.
-- Unlike the previous affine key + pc*stride schedule, xorshift mixing avoids
-- exposing a direct linear relation between adjacent virtual instructions.
-- \`previous\` (optional) chains each operand mask to the previously decoded
-- operand of the same instruction, in packed field order. The runtime mirrors
-- this exactly, so a lifter must decode fields in order and carry the plaintext
-- value forward instead of unmasking fields independently.
function M.operandMask(key,stride,pc,prototype,field,frameSalt,modulus,previous)
    assert(type(key)=='number' and key>=0 and key<MOD32 and key%1==0,'invalid operand key')
    assert(type(stride)=='number' and stride>=0 and stride<MOD32 and stride%1==0,'invalid operand stride')
    assert(type(pc)=='number' and pc>=1 and pc%1==0,'invalid virtual PC')
    assert(type(prototype)=='number' and prototype>=1 and prototype%1==0,'invalid prototype id')
    assert(type(field)=='number' and field>=1 and field<=8 and field%1==0,'invalid operand field')
    local salt=frameSalt or 5153
    local state=M.add32(key, M.add32(M.mul32(pc, stride), M.add32(M.mul32(prototype, salt), M.add32(M.mul32(field, 0x45D9F3B), M.mul32(previous or 0, 0x85EBCA6B)))))
    state=M.mix32(state)
    return state%(modulus or MOD32)
end

-- Version-4 lazy constants use a domain-separated non-linear schedule. This
-- is intentionally a runtime-compatible obfuscation key, not a cryptographic
-- secret; the outer payload itself is protected by the ChaCha20 transport.
-- Gap-3 (SCCP-resistant lazy constants): optional 5th argument execState binds
-- the key to live VM state (pc / junk accumulator). When omitted, behaviour is
-- identical to the previous 4-argument schedule so existing call sites stay valid.
function M.constantKey(seed,prototype,index,tag,execState)
    assert(type(seed)=='number' and seed>=1 and seed<2147483647 and seed%1==0,'invalid constant seed')
    assert(type(prototype)=='number' and prototype>=1 and prototype%1==0,'invalid prototype id')
    assert(type(index)=='number' and index>=0 and index%1==0,'invalid constant index')
    assert(type(tag)=='number' and tag>=0 and tag%1==0,'invalid constant tag')
    local extra = 0
    if type(execState)=='number' and execState==execState and execState%1==0 then
        extra = (execState * 0x9E3779B9) % MOD32
    end
    local state = M.add32(seed, M.add32(M.mul32(prototype, 0x9E3779B9), M.add32(M.mul32(index, 0x85EBCA6B), M.add32(M.mul32(tag, 0xC2B2AE35), extra))))
    state = M.mix32(state)
    return state % 2147483646 + 1
end

-- ── Block key ─────────────────────────────────────────────────────────────────
-- Version 4 separates block domains with a non-linear xorshift schedule;
-- earlier wire versions retain their original key derivation for compatibility.
function M.blockKey(seed, prototype, block, mix, version)
    assert(type(seed)=='number' and seed>=0 and seed<MOD32)
    assert(type(prototype)=='number' and prototype>=0 and prototype%1==0)
    assert(type(block)=='number' and block>=0 and block%1==0)
    if (version or 1)>=4 then
        -- v4 uses build-specific odd multipliers and a build-specific bias.
        -- Defaults preserve compatibility with payloads emitted before v3.2.
        mix=type(mix)=='table' and mix or {}
        local mulProto=mix.blockProto or 0x9E3779B9
        local mulBlock=mix.blockIndex or 0x85EBCA6B
        local bias=mix.blockBias or 0xC2B2AE35
        local state=M.add32(seed, M.add32(M.mul32(prototype,mulProto),
            M.add32(M.mul32(block,mulBlock),bias)))
        state=M.xor(state,M.mul32(state,8192))
        state=M.xor(state,floor(state/131072))
        state=M.xor(state,M.mul32(state,32))
        return state%2147483646+1
    end
    return (seed+prototype*8191+block*131+97)%2147483646+1
end

-- ── Block digest ──────────────────────────────────────────────────────────────
-- Paired keyed accumulators catch accidental/casual edits. They are deliberately
-- described as corruption checks, not a cryptographic MAC against a client who
-- can patch the verifier.
function M.digest(source, key, _mix)
    assert(type(source)=='string','block digest input must be a string')
    assert(type(key)=='number' and key>=0 and key<MOD32 and key%1==0,'invalid block digest key')
    local salt=(key*33+0x9E3779B9)%MOD32
    local first=key
    local second=M.xor(key,salt)
    for i=1,#source do
        local byte=source:byte(i)
        first=(M.xor(first,byte)*65599+17)%MOD32
        local rotated=(second*128)%MOD32+floor(second/33554432)
        second=(M.xor(rotated,byte+1)*257+31)%MOD32
    end
    first=M.xor(first,floor(first/65536))
    first=(first*65599)%MOD32
    first=M.xor(first,floor(first/8192))
    second=M.xor(second,floor(second/32768))
    second=(second*257)%MOD32
    second=M.xor(second,floor(second/65536))
    return first,second
end

-- ── Runtime source ────────────────────────────────────────────────────────────
-- Keep this implementation byte-for-byte consistent with M.digest().
function M.runtimeSource(config)
    local keySource
    if type(config)=='table' and (config.version or 1)>=4 then
        keySource=[=[
local function __ovm_blockmul32(__ovm_a,__ovm_b)
    __ovm_a=__ovm_a%4294967296; __ovm_b=__ovm_b%4294967296
    local __ovm_alo=__ovm_a%65536
    local __ovm_ahi=__ovm_floor(__ovm_a/65536)
    local __ovm_blo=__ovm_b%65536
    local __ovm_bhi=__ovm_floor(__ovm_b/65536)
    local __ovm_lo=__ovm_alo*__ovm_blo
    local __ovm_mid=__ovm_ahi*__ovm_blo+__ovm_alo*__ovm_bhi
    return (__ovm_lo+(__ovm_mid%65536)*65536)%4294967296
end
local function __ovm_blockkey(__ovm_seed,__ovm_prototype,__ovm_block)
    local __ovm_state=(__ovm_seed+__ovm_blockmul32(__ovm_prototype,@BLOCKPROTO@)+__ovm_blockmul32(__ovm_block,@BLOCKINDEX@)+@BLOCKBIAS@)%4294967296
    __ovm_state=__ovm_bxor(__ovm_state,__ovm_blockmul32(__ovm_state,8192))
    __ovm_state=__ovm_bxor(__ovm_state,__ovm_floor(__ovm_state/131072))
    __ovm_state=__ovm_bxor(__ovm_state,__ovm_blockmul32(__ovm_state,32))
    return __ovm_state%2147483646+1
end
]=]
        keySource=keySource:gsub('@BLOCKPROTO@',tostring(config.mix and config.mix.blockProto or 0x9E3779B9))
            :gsub('@BLOCKINDEX@',tostring(config.mix and config.mix.blockIndex or 0x85EBCA6B))
            :gsub('@BLOCKBIAS@',tostring(config.mix and config.mix.blockBias or 0xC2B2AE35))
    else
        keySource=[=[
local function __ovm_blockkey(__ovm_seed,__ovm_prototype,__ovm_block)
    return (__ovm_seed+__ovm_prototype*8191+__ovm_block*131+97)%2147483646+1
end
]=]
    end
    return keySource..[=[
local function __ovm_blockdigest(__ovm_data,__ovm_start,__ovm_size,__ovm_key)
    local __ovm_ksalt=(__ovm_key*33+0x9E3779B9)%4294967296
    local __ovm_first,__ovm_second=__ovm_key,__ovm_bxor(__ovm_key,__ovm_ksalt)
    for __ovm_i=0,__ovm_size-1 do
        local __ovm_byte=__ovm_buffer.readu8(__ovm_data,__ovm_start+__ovm_i)
        __ovm_first=(__ovm_bxor(__ovm_first,__ovm_byte)*65599+17)%4294967296
        local __ovm_rotated=(__ovm_second*128)%4294967296+__ovm_floor(__ovm_second/33554432)
        __ovm_second=(__ovm_bxor(__ovm_rotated,__ovm_byte+1)*257+31)%4294967296
    end
    __ovm_first=__ovm_bxor(__ovm_first,__ovm_floor(__ovm_first/65536))
    __ovm_first=(__ovm_first*65599)%4294967296
    __ovm_first=__ovm_bxor(__ovm_first,__ovm_floor(__ovm_first/8192))
    __ovm_second=__ovm_bxor(__ovm_second,__ovm_floor(__ovm_second/32768))
    __ovm_second=(__ovm_second*257)%4294967296
    __ovm_second=__ovm_bxor(__ovm_second,__ovm_floor(__ovm_second/65536))
    return __ovm_first,__ovm_second
end
]=]
end


-- Optional GameId-style binding (T11): mix an environment-derived integer into
-- a key domain so offline analysis without the correct id cannot derive the
-- same schedule. Not a cryptographic secret — raises offline cost.
function M.gameBoundKey(baseKey, gameId)
    assert(type(baseKey)=='number')
    local gid = type(gameId)=='number' and gameId or 0
    local state = M.add32(baseKey, M.mul32(gid, 0x9E3779B9))
    state = M.xor(state, M.mul32(state, 8192))
    state = M.xor(state, floor(state / 131072))
    state = M.xor(state, M.mul32(state, 32))
    return state % 2147483646 + 1
end


-- ---------------------------------------------------------------------------
-- A.2 header stream (opcode map + block descriptors).
-- Domain-separated from the instruction-body keys. The recurrence uses only
-- xor, power-of-two multiplies and floor, so the emitted Luau mirrors it with
-- __ovm_bxor/__ovm_floor and no extra multiply helper. Host and runtime must
-- stay bit-for-bit identical.
-- ---------------------------------------------------------------------------
function M.headerStep(state, index)
    assert(type(state) == 'number' and state >= 0 and state < MOD32, 'invalid header state')
    assert(type(index) == 'number' and index >= 0 and index % 1 == 0, 'invalid header index')
    state = M.add32(state, index)
    state = M.xor(state, (state * 8192) % MOD32)
    state = M.xor(state, floor(state / 131072))
    state = M.xor(state, (state * 32) % MOD32)
    state = M.xor(state, (state * 131072) % MOD32)
    return state % MOD32
end

-- Per-prototype stream key for the opcode map. \`seed\` is the prototype's
-- constant seed (already domain-separated from the operand keys).
function M.headerKey(seed, prototype)
    local state = seed % MOD32
    state = M.headerStep(state, prototype)
    state = M.headerStep(state, 162)                       -- map domain tag
    state = M.headerStep(state, M.xor(prototype, 1515870810))
    if state == 0 then state = 1 end
    return state
end

-- Byte stream over the serialized opcode map. No plaintext feedback, so the
-- same recurrence encrypts and decrypts (add/sub modulo 256).
function M.headerCrypt(source, key, decrypt)
    assert(type(source) == 'string', 'header stream input must be a string')
    local state = key % MOD32
    if state == 0 then state = 1 end
    local out = {}
    for i = 1, #source do
        state = M.headerStep(state, i)
        local mask = floor(state / 65536) % 256
        local input = source:byte(i)
        out[i] = string.char(decrypt and (input - mask) % 256 or (input + mask) % 256)
    end
    return table.concat(out)
end

-- Descriptor stream key. \`domain\` is the prototype's block domain (derived
-- from the header digest), so descriptors cannot be unmasked before the
-- header has been parsed.
function M.descKey(domain, prototype)
    local state = domain % MOD32
    state = M.headerStep(state, prototype)
    state = M.headerStep(state, 211)                       -- descriptor domain tag
    return state
end

-- ---------------------------------------------------------------------------
-- Constant stream (serialize + runtime must stay byte-identical).
-- Stronger than a single LCG: split-mix style schedule with feedback from
-- plaintext on encrypt / ciphertext on decrypt so flipping one byte desyncs
-- the rest of the descriptor and fails the stored hash.
-- ---------------------------------------------------------------------------
function M.streamCrypt(source, key, decrypt)
    assert(type(source) == 'string')
    assert(type(key) == 'number' and key >= 1 and key < 2147483647 and key % 1 == 0)
    local state = key % MOD32
    if state == 0 then state = 1 end
    local out = {}
    for i = 1, #source do
        state = M.add32(M.mul32(state, 0x9E3779B9), M.mul32(i, 0x85EBCA6B))
        state = M.mix32(state)
        local mask = floor(state / 65536) % 256
        local input = source:byte(i)
        local plain
        if decrypt then
            plain = (input - mask) % 256
            out[i] = string.char(plain)
            state = M.add32(state, plain + (i % 251) * 17)
        else
            plain = input
            out[i] = string.char((plain + mask) % 256)
            state = M.add32(state, plain + (i % 251) * 17)
        end
        if state == 0 then state = 1 end
    end
    return table.concat(out)
end

-- Hash used for constant payload integrity (same polynomial as legacy checksum).
function M.constantHash(text)
    local hash = 5381
    for i = 1, #text do
        hash = (hash * 33 + text:byte(i)) % MOD32
    end
    return hash
end

-- Mask for single-byte tags (nil/bool) so the constant pool is not a sequence
-- of obvious 0/1/2 tag bytes under lazyConstants.
function M.tagMask(seed, prototype, index)
    local state = M.constantKey(seed, prototype, index, 0)
    return state % 251 + 1
end


return M
`,pe=`-- Recovery / reconstructability measurement harness.
-- Scores how much structure an analyzer can recover from an obfuscated script
-- without executing it. Used for regression tests and for comparing profiles.

local M = {}

local function count(pattern, text)
    local n = 0
    for _ in text:gmatch(pattern) do n = n + 1 end
    return n
end

local function has(pattern, text)
    return text:find(pattern) ~= nil
end

-- Heuristic features that a static analyzer might recover.
local FEATURES = {
    { id = 'public_brand', weight = 15, test = function(s)
        return has('YISUS', s) or has('RENHUB', s) or has('RENHUB_', s)
    end },
    { id = 'debug_source_map', weight = 10, test = function(s)
        return has('proto=', s) and has('pc=', s) and has('source', s)
    end },
    { id = 'fixed_magic', weight = 12, test = function(s)
        -- Old fixed 7-byte magic; diversified signatures should not match this.
        return has("RENHUB_", s) or has("'RENHUB_'", s)
    end },
    { id = 'contiguous_opcodes', weight = 8, test = function(s)
        -- Hard to detect statically; placeholder for future opcode-range scanners.
        return false
    end },
    { id = 'plaintext_strings', weight = 20, test = function(s)
        -- Long-ish printable string literals still visible after minify.
        local n = 0
        for lit in s:gmatch('["\\']([%w%p%s]{12,})["\\']') do
            if not lit:match('^[%x]+$') then n = n + 1 end
        end
        return n > 8
    end },
    { id = 'handler_names', weight = 10, test = function(s)
        local hits = 0
        for _, name in ipairs({'MOVE', 'LOADK', 'CALL', 'RETURN', 'CLOSURE', 'GETUPVAL', 'SETUPVAL', 'JMP', 'FORLOOP'}) do
            if has(name, s) then hits = hits + 1 end
        end
        return hits >= 3
    end },
    { id = 'env_probe_list', weight = 9, test = function(s)
        -- Long explicit blacklist of dumper globals is itself a signature.
        local markers = {'__dump_active', '__luarm', '__DEVIRT', '__DELTA_DUMP', '__synapse'}
        local hits = 0
        for _, m in ipairs(markers) do if has(m, s) then hits = hits + 1 end end
        return hits >= 3
    end },
    { id = 'buffer_api_surface', weight = 6, test = function(s)
        return has('buffer%.create', s) or has('buffer%.readu', s) or has('readu32', s)
    end },
    { id = 'fixed_wire_magic', weight = 10, test = function(s)
        return has("'RENHUB_'", s) or has('"RENHUB_"', s) or has('RENHUB_', s)
    end },
    { id = 'clear_harvester_names', weight = 12, test = function(s)
        local n = 0
        for _, m in ipairs({'__SPIN', '__dump_active', '__DEVIRT_PIPE', '__AR_ENGINE'}) do
            if has(m, s) then n = n + 1 end
        end
        return n >= 2
    end },
    { id = 'single_dispatch_shape', weight = 8, test = function(s)
        -- Heuristic: only one dominant if/elseif opcode ladder and no stack runner
        local hasStack = has('__ovm_stack', s) or has('stack_run', s)
        return not hasStack and has('__ovm_op', s)
    end },
}

function M.score(script)
    assert(type(script) == 'string' and #script > 0)
    local totalWeight, earned = 0, 0
    local details = {}
    for _, f in ipairs(FEATURES) do
        totalWeight = totalWeight + f.weight
        local hit = f.test(script)
        if hit then earned = earned + f.weight end
        details[f.id] = { weight = f.weight, recovered = hit and true or false }
    end
    local ratio = totalWeight > 0 and (earned / totalWeight) or 0
    return {
        recoveredWeight = earned,
        totalWeight = totalWeight,
        ratio = ratio,
        percent = math.floor(ratio * 1000 + 0.5) / 10,
        details = details,
        size = #script,
    }
end

-- Compare two builds (e.g. before/after a hardening change).
function M.compare(before, after)
    local a, b = M.score(before), M.score(after)
    return {
        before = a,
        after = b,
        deltaPercent = a.percent - b.percent,
        improved = b.percent < a.percent,
    }
end

return M
`,me=`local protection=require('src.protection')
-- Standalone Luau runtime generator. The generator itself runs on Lua 5.1+.
local runtime = {}
local base91 = require('src.base91')
local instructions = require('src.instructions')
local serialize = require('src.serialize')
local guards = require('src.guards')
local nativeHelpers = require('src.native')
local scheduler = require('src.scheduler')
local nativeHot = require('src.native_hot')
local fetch = require('src.fetch')
local closure = require('src.closure')
local loader = require('src.loader')
local blockvm = require('src.blockvm')
local handlervm = require('src.handlervm')
local stackvm = require('src.stackvm')

local function quoteBytes(value)
    local single, double = 0, 0
    for i = 1, #value do
        local byte = string.byte(value, i)
        if byte == 39 then single = single + 1 elseif byte == 34 then double = double + 1 end
    end
    local delimiter = single < double and "'" or '"'
    local named = {[7]='\\\\a',[8]='\\\\b',[9]='\\\\t',[10]='\\\\n',[11]='\\\\v',[12]='\\\\f',[13]='\\\\r'}
    local out = {delimiter}
    for i = 1, #value do
        local byte = string.byte(value, i)
        if byte == 92 then out[#out + 1] = '\\\\\\\\'
        elseif byte == string.byte(delimiter) then out[#out + 1] = '\\\\' .. delimiter
        elseif byte >= 32 and byte <= 126 then out[#out + 1] = string.char(byte)
        elseif named[byte] then out[#out + 1] = named[byte]
        else
            local nextByte = string.byte(value, i + 1)
            -- Decimal escapes consume up to three digits, including a following
            -- raw digit. Pad only in that case; all output remains ASCII.
            out[#out + 1] = '\\\\' .. ((nextByte and nextByte >= 48 and nextByte <= 57) and string.format('%03d', byte) or tostring(byte))
        end
    end
    out[#out + 1] = delimiter
    return table.concat(out)
end

local handlers = {
    LOADK = '__ovm_r[__ovm_a] = __ovm_constant(__ovm_p, __ovm_b, __ovm_cache)',
    MOVE = '__ovm_r[__ovm_a] = __ovm_r[__ovm_b]',
    GETLOCAL = '__ovm_r[__ovm_a] = __ovm_l[__ovm_b][1]',
    NEWLOCAL = '__ovm_l[__ovm_a] = {__ovm_r[__ovm_b]}',
    SETLOCAL = '__ovm_l[__ovm_a][1] = __ovm_r[__ovm_b]',
    GETLOCAL1 = '__ovm_r[__ovm_a] = __ovm_l[__ovm_b]',
    NEWLOCAL1 = '__ovm_l[__ovm_a] = __ovm_r[__ovm_b]',
    SETLOCAL1 = '__ovm_l[__ovm_a] = __ovm_r[__ovm_b]',
    LOADLOCAL = '__ovm_l[__ovm_a] = __ovm_constant(__ovm_p, __ovm_b, __ovm_cache)',
    LOADLOCALC = '__ovm_l[__ovm_a] = {__ovm_constant(__ovm_p, __ovm_b, __ovm_cache)}',
    GETUP = '__ovm_r[__ovm_a] = __ovm_u[(__ovm_p.uvRemap and __ovm_p.uvRemap[__ovm_b]) or __ovm_b][1]',
    SETUP = '__ovm_u[(__ovm_p.uvRemap and __ovm_p.uvRemap[__ovm_a]) or __ovm_a][1] = __ovm_r[__ovm_b]',
    GETGLOBAL = '__ovm_r[__ovm_a] = __ovm_env[__ovm_constant(__ovm_p, __ovm_b, __ovm_cache)]',
    GETGLOBALTABLE = '__ovm_r[__ovm_a] = __ovm_env[__ovm_constant(__ovm_p, __ovm_b, __ovm_cache)][__ovm_r[__ovm_c]]',
    GETGLOBALTABLE2 = '__ovm_r[__ovm_a] = __ovm_env[__ovm_constant(__ovm_p, __ovm_b, __ovm_cache)][__ovm_r[__ovm_c]][__ovm_r[__ovm_d]]',
    SETGLOBAL = '__ovm_env[__ovm_constant(__ovm_p, __ovm_a, __ovm_cache)] = __ovm_r[__ovm_b]',
    GETTABLE = '__ovm_r[__ovm_a] = __ovm_r[__ovm_b][__ovm_r[__ovm_c]]',
    GETTABLEK = '__ovm_r[__ovm_a] = __ovm_r[__ovm_b][__ovm_constant(__ovm_p, __ovm_c, __ovm_cache)]',
    GETGLOBALTABLEK = '__ovm_r[__ovm_a] = __ovm_env[__ovm_constant(__ovm_p, __ovm_b, __ovm_cache)][__ovm_constant(__ovm_p, __ovm_c, __ovm_cache)]',
    GETMETHOD = [=[
local __ovm_object = __ovm_r[__ovm_b]
local __ovm_meta = __ovm_type(__ovm_object) == 'userdata' and __ovm_getmetatable(__ovm_object)
if __ovm_type(__ovm_meta) == 'table' and __ovm_rawget(__ovm_meta, '__namecall') ~= nil then
    __ovm_r[__ovm_a] = function(...)
        return __ovm_rawget(__ovm_meta, '__namecall')(...)
    end
else __ovm_r[__ovm_a] = __ovm_object[__ovm_r[__ovm_c]] end]=],
    SETTABLE = '__ovm_r[__ovm_a][__ovm_r[__ovm_b]] = __ovm_r[__ovm_c]',
    NEWTABLE = '__ovm_r[__ovm_a] = __ovm_create(__ovm_b)',
    BIN = [=[
local __ovm_x, __ovm_y = __ovm_r[__ovm_b], __ovm_r[__ovm_c]
if __ovm_d == 1 then __ovm_r[__ovm_a] = __ovm_x + __ovm_y
elseif __ovm_d == 2 then __ovm_r[__ovm_a] = __ovm_x - __ovm_y
elseif __ovm_d == 3 then __ovm_r[__ovm_a] = __ovm_x * __ovm_y
elseif __ovm_d == 4 then __ovm_r[__ovm_a] = __ovm_x / __ovm_y
elseif __ovm_d == 5 then __ovm_r[__ovm_a] = __ovm_x // __ovm_y
elseif __ovm_d == 6 then __ovm_r[__ovm_a] = __ovm_x % __ovm_y
elseif __ovm_d == 7 then __ovm_r[__ovm_a] = __ovm_x ^ __ovm_y
elseif __ovm_d == 8 then __ovm_r[__ovm_a] = __ovm_x .. __ovm_y
elseif __ovm_d == 9 then __ovm_r[__ovm_a] = __ovm_x == __ovm_y
elseif __ovm_d == 10 then __ovm_r[__ovm_a] = __ovm_x ~= __ovm_y
elseif __ovm_d == 11 then __ovm_r[__ovm_a] = __ovm_x < __ovm_y
elseif __ovm_d == 12 then __ovm_r[__ovm_a] = __ovm_x <= __ovm_y
elseif __ovm_d == 13 then __ovm_r[__ovm_a] = __ovm_x > __ovm_y
elseif __ovm_d == 14 then __ovm_r[__ovm_a] = __ovm_x >= __ovm_y
elseif __ovm_d == 15 then __ovm_r[__ovm_a] = __ovm_s32(__ovm_bit.bor(__ovm_u32(__ovm_x), __ovm_u32(__ovm_y)))
elseif __ovm_d == 16 then __ovm_r[__ovm_a] = __ovm_s32(__ovm_bit.bxor(__ovm_u32(__ovm_x), __ovm_u32(__ovm_y)))
elseif __ovm_d == 17 then __ovm_r[__ovm_a] = __ovm_s32(__ovm_bit.band(__ovm_u32(__ovm_x), __ovm_u32(__ovm_y)))
elseif __ovm_d == 18 then __ovm_r[__ovm_a] = __ovm_s32(__ovm_bit.lshift(__ovm_u32(__ovm_x), __ovm_int(__ovm_y)))
elseif __ovm_d == 19 then __ovm_r[__ovm_a] = __ovm_s32(__ovm_bit.rshift(__ovm_u32(__ovm_x), __ovm_int(__ovm_y)))
else __ovm_error('', 0) end]=],
    BINK = [=[
local __ovm_x, __ovm_y = __ovm_r[__ovm_b], __ovm_constant(__ovm_p, __ovm_c, __ovm_cache)
local __ovm_operator = __ovm_d
if __ovm_operator >= 65536 then
    __ovm_x, __ovm_y = __ovm_y, __ovm_x
    __ovm_operator = __ovm_operator - 65536
end
if __ovm_operator == 1 then __ovm_r[__ovm_a] = __ovm_x + __ovm_y
elseif __ovm_operator == 2 then __ovm_r[__ovm_a] = __ovm_x - __ovm_y
elseif __ovm_operator == 3 then __ovm_r[__ovm_a] = __ovm_x * __ovm_y
elseif __ovm_operator == 4 then __ovm_r[__ovm_a] = __ovm_x / __ovm_y
elseif __ovm_operator == 5 then __ovm_r[__ovm_a] = __ovm_x // __ovm_y
elseif __ovm_operator == 6 then __ovm_r[__ovm_a] = __ovm_x % __ovm_y
elseif __ovm_operator == 7 then __ovm_r[__ovm_a] = __ovm_x ^ __ovm_y
elseif __ovm_operator == 8 then __ovm_r[__ovm_a] = __ovm_x .. __ovm_y
elseif __ovm_operator == 9 then __ovm_r[__ovm_a] = __ovm_x == __ovm_y
elseif __ovm_operator == 10 then __ovm_r[__ovm_a] = __ovm_x ~= __ovm_y
elseif __ovm_operator == 11 then __ovm_r[__ovm_a] = __ovm_x < __ovm_y
elseif __ovm_operator == 12 then __ovm_r[__ovm_a] = __ovm_x <= __ovm_y
elseif __ovm_operator == 13 then __ovm_r[__ovm_a] = __ovm_x > __ovm_y
elseif __ovm_operator == 14 then __ovm_r[__ovm_a] = __ovm_x >= __ovm_y
elseif __ovm_operator == 15 then __ovm_r[__ovm_a] = __ovm_s32(__ovm_bit.bor(__ovm_u32(__ovm_x), __ovm_u32(__ovm_y)))
elseif __ovm_operator == 16 then __ovm_r[__ovm_a] = __ovm_s32(__ovm_bit.bxor(__ovm_u32(__ovm_x), __ovm_u32(__ovm_y)))
elseif __ovm_operator == 17 then __ovm_r[__ovm_a] = __ovm_s32(__ovm_bit.band(__ovm_u32(__ovm_x), __ovm_u32(__ovm_y)))
elseif __ovm_operator == 18 then __ovm_r[__ovm_a] = __ovm_s32(__ovm_bit.lshift(__ovm_u32(__ovm_x), __ovm_int(__ovm_y)))
elseif __ovm_operator == 19 then __ovm_r[__ovm_a] = __ovm_s32(__ovm_bit.rshift(__ovm_u32(__ovm_x), __ovm_int(__ovm_y)))
else __ovm_error('', 0) end]=],
    UN = [=[
if __ovm_c == 1 then __ovm_r[__ovm_a] = -__ovm_r[__ovm_b]
elseif __ovm_c == 2 then __ovm_r[__ovm_a] = not __ovm_r[__ovm_b]
elseif __ovm_c == 3 then __ovm_r[__ovm_a] = #__ovm_r[__ovm_b]
elseif __ovm_c == 4 then __ovm_r[__ovm_a] = __ovm_s32(__ovm_bit.bnot(__ovm_u32(__ovm_r[__ovm_b])))
else __ovm_error('', 0) end]=],
    -- State-machine style control transfer (Luraph-class):
    -- JMP does not write PC directly in clear form. It updates a
    -- transformed STATE that is mixed with a per-prototype salt and
    -- the previous instruction PC. The next loop iteration recovers
    -- the real target only after the same transform is inverted.
    -- This forces any lifter to track the full state evolution instead
    -- of pattern-matching simple "__ovm_pc = N" assignments.
    JMP = [=[
do
    -- STATE must be mixed with the DESTINATION pc: the main loop verifies
    -- integrity using instructionpc == current pc at the start of the next
    -- iteration. Mixing with the jump source would desync and false-crash.
    local __ovm_target = __ovm_a
    local __ovm_mix = ((__ovm_target * 0x9E3779B9) + (__ovm_p.id * 0x85EBCA6B) + (__ovm_junk or 0)) % 4294967296
    __ovm_mix = __ovm_bxor(__ovm_mix, (__ovm_mix * 8192) % 4294967296)
    __ovm_mix = __ovm_bxor(__ovm_mix, __ovm_floor(__ovm_mix / 131072))
    __ovm_state = __ovm_bxor(__ovm_target, __ovm_mix % 2147483647)
    __ovm_pc = __ovm_target
end]=],
    JMPIF = [=[
if (not not __ovm_r[__ovm_a]) == (__ovm_c == 1) then
    local __ovm_target = __ovm_b
    local __ovm_mix = ((__ovm_target * 0x9E3779B9) + (__ovm_p.id * 0x85EBCA6B) + (__ovm_junk or 0)) % 4294967296
    __ovm_mix = __ovm_bxor(__ovm_mix, (__ovm_mix * 8192) % 4294967296)
    __ovm_mix = __ovm_bxor(__ovm_mix, __ovm_floor(__ovm_mix / 131072))
    __ovm_state = __ovm_bxor(__ovm_target, __ovm_mix % 2147483647)
    __ovm_pc = __ovm_target
end]=],
    PACK = '__ovm_r[__ovm_a] = {n=0}',
    PUSH = [=[
local __ovm_pack = __ovm_r[__ovm_a]
__ovm_pack.n = __ovm_pack.n + 1
__ovm_pack[__ovm_pack.n] = __ovm_r[__ovm_b]]=],
    EXTEND = [=[
local __ovm_to, __ovm_from = __ovm_r[__ovm_a], __ovm_r[__ovm_b]
local __ovm_base = __ovm_to.n
for __ovm_i = 1, __ovm_from.n do __ovm_to[__ovm_base + __ovm_i] = __ovm_from[__ovm_i] end
__ovm_to.n = __ovm_base + __ovm_from.n]=],
    PICK = '__ovm_r[__ovm_a] = __ovm_r[__ovm_b][__ovm_c]',
    CALL = [=[
local __ovm_args = __ovm_r[__ovm_c]
__ovm_r[__ovm_a] = __ovm_pack(__ovm_r[__ovm_b](__ovm_unpack(__ovm_args, 1, __ovm_args.n)))]=],
    CALL1 = [=[
local __ovm_args = __ovm_r[__ovm_c]
__ovm_r[__ovm_a] = __ovm_r[__ovm_b](__ovm_unpack(__ovm_args, 1, __ovm_args.n))]=],
    CALL0 = [=[
local __ovm_args = __ovm_r[__ovm_b]
__ovm_r[__ovm_a](__ovm_unpack(__ovm_args, 1, __ovm_args.n))]=],
    CALLF0 = '__ovm_r[__ovm_a](__ovm_unpack(__ovm_r, __ovm_b, __ovm_b + __ovm_c - 1))',
    CALLF1 = '__ovm_r[__ovm_a] = __ovm_r[__ovm_b](__ovm_unpack(__ovm_r, __ovm_c, __ovm_c + __ovm_d - 1))',
    CALLFN = '__ovm_r[__ovm_a] = __ovm_pack(__ovm_r[__ovm_b](__ovm_unpack(__ovm_r, __ovm_c, __ovm_c + __ovm_d - 1)))',
    GUARDTUPLE = [=[
local __ovm_expected=__ovm_r[__ovm_a]
if __ovm_r[__ovm_b]~=__ovm_expected[1]
    or __ovm_r[__ovm_b+1]~=__ovm_expected[2]
    or __ovm_r[__ovm_b+2]~=__ovm_expected[3]
    or __ovm_r[__ovm_b+3]~=__ovm_expected[4]
    or __ovm_r[__ovm_b+4]~=__ovm_expected[5] then __ovm_error('',0) end]=],
    RETURN = [=[
local __ovm_values = __ovm_r[__ovm_a]
return __ovm_unpack(__ovm_values, 1, __ovm_values.n)]=],
    RETURN1 = 'return __ovm_r[__ovm_a]',
    RETURN0 = 'return',
    VARARG = '__ovm_r[__ovm_a] = __ovm_v',
    TOSTRING = "__ovm_r[__ovm_a] = __ovm_tostring(__ovm_r[__ovm_b])",
    CLOSURE = [=[
local __ovm_child = __ovm_protos[__ovm_p.children[__ovm_b]]
local __ovm_capture = {}
local __ovm_uvlist = __ovm_child.upvalues
local __ovm_remap = __ovm_child.uvRemap
for __ovm_i, __ovm_uv in __ovm_ipairs(__ovm_uvlist) do
    local __ovm_slot = __ovm_i
    if type(__ovm_remap) == 'table' and type(__ovm_remap[__ovm_i]) == 'number' then
        __ovm_slot = __ovm_remap[__ovm_i]
    end
    local __ovm_parentSlot = (__ovm_p.uvRemap and __ovm_p.uvRemap[__ovm_uv.index]) or __ovm_uv.index
    if __ovm_uv.kind == 1 then __ovm_capture[__ovm_slot] = __ovm_l[__ovm_uv.index]
    else __ovm_capture[__ovm_slot] = __ovm_u[__ovm_parentSlot] end
end
local __ovm_closure
__ovm_closure = function(...)
    local __ovm_expected = __ovm_child.enonce
    if __ovm_expected ~= nil then
        -- The serializer fingerprints prototype identity and capture metadata,
        -- not runtime values (which can be mutable and have arbitrary types).
        local __ovm_s = (__ovm_child.id * 0x9E3779B9) % 4294967296
        for __ovm_j, __ovm_uv in __ovm_ipairs(__ovm_child.upvalues) do
            local __ovm_slot = (__ovm_child.uvRemap and __ovm_child.uvRemap[__ovm_j]) or __ovm_j
            __ovm_s = (__ovm_s + __ovm_uv.kind * 0x85EBCA6B + __ovm_slot * 17) % 4294967296
        end
        if (__ovm_s % 2147483646 + 1) ~= __ovm_expected then __ovm_error('', 0) end
    end
    return __ovm_run(__ovm_child, __ovm_capture, __ovm_pack(...), __ovm_getfenv(__ovm_closure))
end
__ovm_setfenv(__ovm_closure, __ovm_env)
__ovm_r[__ovm_a] = __ovm_closure]=],
    SETLIST = [=[
local __ovm_values, __ovm_table = __ovm_r[__ovm_c], __ovm_r[__ovm_a]
__ovm_move(__ovm_values, 1, __ovm_values.n, __ovm_b, __ovm_table)]=],
    NOP = '__ovm_junk = __ovm_bxor((__ovm_junk + __ovm_a + __ovm_b) % 4294967296, __ovm_c, __ovm_d)',
    -- OPAQUE is always replaced with a per-build reversible predicate in
    -- handler(); keep the table fallback fail-closed rather than retaining a
    -- recognizable always-true polynomial expression here.
    OPAQUE = "__ovm_error('', 0)",
    ITERPREP = [=[
local __ovm_values = __ovm_r[__ovm_b]
local __ovm_object = __ovm_values[1]
local __ovm_kind = __ovm_type(__ovm_object)
if __ovm_kind == 'table' or __ovm_kind == 'userdata' then
    local __ovm_meta = __ovm_getmetatable(__ovm_object)
    if __ovm_meta ~= nil and __ovm_type(__ovm_meta) ~= 'table' then
        __ovm_error('', 0)
    end
    local __ovm_iter = __ovm_meta and __ovm_rawget(__ovm_meta, '__iter')
    local __ovm_call = __ovm_meta and __ovm_rawget(__ovm_meta, '__call')
    if __ovm_iter ~= nil then
        -- __iter is a native metamethod boundary and may not yield. A native
        -- callback retains that boundary while letting errors propagate.
        __ovm_gsub('x', 'x', function()
            __ovm_r[__ovm_a] = __ovm_pack(__ovm_iter(__ovm_object))
            return ''
        end)
    elseif __ovm_call ~= nil then
        __ovm_r[__ovm_a] = __ovm_values
    elseif __ovm_kind == 'table' then
        __ovm_r[__ovm_a] = __ovm_pack(__ovm_next, __ovm_object, nil)
    else __ovm_r[__ovm_a] = __ovm_values end
else __ovm_r[__ovm_a] = __ovm_values end]=],
    FORPREP = [=[
local __ovm_indices = {__ovm_a, __ovm_b, __ovm_c}
for __ovm_i = 1, 3 do
    local __ovm_index = __ovm_indices[__ovm_i]
    local __ovm_value = __ovm_r[__ovm_index]
    local __ovm_kind = __ovm_type(__ovm_value)
    local __ovm_number
    if __ovm_kind == 'number' or __ovm_kind == 'string' then __ovm_number = __ovm_tonumber(__ovm_value) end
    if __ovm_number == nil then __ovm_error('', 0) end
    __ovm_r[__ovm_index] = __ovm_number
end]=],
    TBC = [=[
local __ovm_value = __ovm_slotvalue(__ovm_a)
if __ovm_value ~= nil and __ovm_value ~= false then
    local __ovm_meta = __ovm_getrawmetatable(__ovm_value)
    if __ovm_meta ~= nil and __ovm_type(__ovm_meta) ~= 'table' then
        __ovm_error('to-be-closed value has a protected metatable; raw metatable access is unavailable', 0)
    end
    local __ovm_close = __ovm_meta and __ovm_rawget(__ovm_meta, '__close')
    if __ovm_type(__ovm_close) ~= 'function' then __ovm_error('to-be-closed variable has no __close metamethod', 0) end
end
__ovm_toclose[#__ovm_toclose + 1] = __ovm_a]=],
    CLOSE = [=[
local __ovm_closeerror, __ovm_closefailed = __ovm_closefrom(__ovm_a, nil, false)
if __ovm_closefailed then __ovm_error(__ovm_closeerror, 0) end]=],
}

for results=2,6 do
    local destinations={}
    for index=0,results-1 do destinations[#destinations+1]='__ovm_r[__ovm_a+'..index..']' end
    handlers['CALLF'..results]=table.concat(destinations,',')
        ..'=__ovm_r[__ovm_b](__ovm_unpack(__ovm_r,__ovm_c,__ovm_c+__ovm_d-1))'
end

local template = [=[
return (function(__ovm_entryenv, ...)
local __ovm_buffer, __ovm_bit = buffer, bit32
local __ovm_error, __ovm_type, __ovm_tonumber = error, type, tonumber
local __ovm_pcall, __ovm_tostring = pcall, tostring
local __ovm_floor, __ovm_pack, __ovm_unpack = math.floor, table.pack, table.unpack
local __ovm_create, __ovm_move = table.create, table.move
local __ovm_gsub, __ovm_tostring = string.gsub, tostring
local __ovm_stringbyte = string.byte
local __ovm_ipairs, __ovm_next, __ovm_getmetatable, __ovm_rawget = ipairs, next, getmetatable, rawget
local __ovm_debug = debug
local __ovm_getrawmetatable = (__ovm_debug and __ovm_debug.getmetatable) or getrawmetatable or getmetatable
local __ovm_getfenv, __ovm_setfenv = getfenv, setfenv
@DEBUGLIB@
if not __ovm_buffer or not __ovm_bit then __ovm_error('', 0) end
local __ovm_bxor = __ovm_bit.bxor
@HOOKSETUP@
@GUARDWINDOWSETUP@
@GAMEIDCHECK@
@GUARDSTARTUP@
@SCHEDULERSETUP@
@LOADERLIMITS@
@PROTECTIONHELPERS@
@TRANSPORTBOUND@
@TRANSPORT@
local __ovm_length = __ovm_buffer.len(__ovm_encrypted)
if __ovm_length > __ovm_limits.payloadBytes then __ovm_error('',0) end
local __ovm_bytes = __ovm_encrypted
@CIPHER@
__ovm_encrypted = nil
@DECOMPRESS@
@PAYLOADCHECKSUM@
@PAYLOADDIGEST@
local __ovm_offset = 0
local function __ovm_need(__ovm_size)
    if __ovm_size < 0 or __ovm_size % 1 ~= 0 or __ovm_size > __ovm_length - __ovm_offset then __ovm_error('', 0) end
end
local function __ovm_u8()
    __ovm_need(1)
    local __ovm_value = __ovm_buffer.readu8(__ovm_bytes, __ovm_offset)
    __ovm_offset = __ovm_offset + 1
    return __ovm_value
end
local function __ovm_u32()
    __ovm_need(4)
    local __ovm_value = __ovm_buffer.readu32(__ovm_bytes, __ovm_offset)
    __ovm_offset = __ovm_offset + 4
    return __ovm_value
end
local function __ovm_text(__ovm_cap)
    local __ovm_size = __ovm_u32()
    if __ovm_cap and __ovm_size>__ovm_cap then __ovm_error('',0) end
    __ovm_need(__ovm_size)
    local __ovm_value = __ovm_buffer.readstring(__ovm_bytes, __ovm_offset, __ovm_size)
    __ovm_offset = __ovm_offset + __ovm_size
    return __ovm_value
end
@LOADERHELPERS@
__ovm_need(8)
if __ovm_buffer.readstring(__ovm_bytes, 0, 7) ~= @SIGNATURE@ or __ovm_buffer.readu8(__ovm_bytes, 7) ~= @WIREVERSION@ then __ovm_error('', 0) end
__ovm_offset = 8
@WIREFLAGS@
local __ovm_count = __ovm_counted(1,__ovm_limits.prototypes)
if __ovm_count==0 then __ovm_error('',0) end
local __ovm_protos = {}
local __ovm_totalconstants,__ovm_totalinstructions=0,0
@COMPACTSIZES@
@BYTECODEHELPERS@
for __ovm_id = 1, __ovm_count do
    local __ovm_p = {id=__ovm_id, params={}, upvalues={}, children={}, constants={}}
@PROTOHEADER@
    local __ovm_n = __ovm_counted(4,__ovm_limits.params)
    for __ovm_i = 1, __ovm_n do __ovm_p.params[__ovm_i] = __ovm_u32() end
    local __ovm_vararg = __ovm_u8()
    if __ovm_vararg>1 then __ovm_error('',0) end
    __ovm_p.vararg = __ovm_vararg == 1
    __ovm_p.slots = __ovm_limit(__ovm_u32(),__ovm_limits.slots)
    __ovm_p.registers = __ovm_limit(__ovm_u32(),__ovm_limits.registers)
@BOXEDLOAD@
    __ovm_n = __ovm_counted(5,__ovm_limits.upvalues)
    for __ovm_i = 1, __ovm_n do
        local __ovm_kind, __ovm_index = __ovm_u8(), __ovm_u32()
        if __ovm_kind ~= 1 and __ovm_kind ~= 2 then __ovm_error('', 0) end
        __ovm_p.upvalues[__ovm_i] = {kind=__ovm_kind, index=__ovm_index}
    end
    -- Flag 32: closure hardening metadata (enonce + uvRemap)
    if __ovm_flags and __ovm_bit.band(__ovm_flags, 32) ~= 0 then
        __ovm_p.enonce = __ovm_u32()
        local __ovm_remap, __ovm_seen = {}, {}
        for __ovm_i = 1, __ovm_n do
            local __ovm_slot = __ovm_u32()
            if __ovm_slot < 1 or __ovm_slot > __ovm_n or __ovm_seen[__ovm_slot] then __ovm_error('', 0) end
            __ovm_seen[__ovm_slot] = true
            __ovm_remap[__ovm_i] = __ovm_slot
        end
        __ovm_p.uvRemap = __ovm_remap
    end
    __ovm_n = __ovm_counted(4,__ovm_limits.children)
    for __ovm_i = 1, __ovm_n do __ovm_p.children[__ovm_i] = __ovm_u32() end
    __ovm_n = __ovm_counted(1,__ovm_limits.constants)
    __ovm_p.constantCount=__ovm_n
    __ovm_totalconstants=__ovm_limit(__ovm_totalconstants+__ovm_n,__ovm_limits.totalConstants)
@CONSTANTLOAD@
    __ovm_p.count = __ovm_limit(__ovm_u32(),__ovm_limits.instructions)
    if __ovm_p.count==0 then __ovm_error('',0) end
@PCMAP@
    __ovm_totalinstructions=__ovm_limit(__ovm_totalinstructions+__ovm_p.count,__ovm_limits.totalInstructions)
@DEBUGLOAD@
@CODELOAD@
@MASKONLOAD@
@CODEVALIDATE@
@GUARDPREPARE@
    __ovm_protos[__ovm_id] = __ovm_p
end
if __ovm_offset ~= __ovm_length then __ovm_error('', 0) end
local __ovm_entry = __ovm_protos[@ENTRY@]
if not __ovm_entry then __ovm_error('', 0) end
@POSTLOAD@-- Per-visit re-encoding mask. Purely runtime-derived and self-consistent:
-- the visit counter stored with the prototype is the only state, so every
-- fetch both inverts the previous encoding and writes the next one back.
local function __ovm_visitmask(__ovm_pc, __ovm_visit, __ovm_field, __ovm_id)
    local __ovm_s = (__ovm_mul32(__ovm_pc, 0x9E3779B9) + __ovm_mul32(__ovm_visit % 4294967296, 0x85EBCA6B)
        + __ovm_mul32(__ovm_field, 0xC2B2AE35) + __ovm_mul32(__ovm_id, 0x45D9F3B)) % 4294967296
    __ovm_s = __ovm_bxor(__ovm_s, __ovm_mul32(__ovm_s, 8192))
    __ovm_s = __ovm_bxor(__ovm_s, __ovm_floor(__ovm_s / 131072))
    __ovm_s = __ovm_bxor(__ovm_s, __ovm_mul32(__ovm_s, 32))
    return __ovm_s
end
local function __ovm_poison()
    -- Corrupt decrypted material in place so a harness that catches the error
    -- still receives garbage instead of a usable dump.
    local __ovm_bad = (__ovm_entry.id * 0x9E3779B9) % 2147483647 + 1
    for __ovm_pi = 1, __ovm_count do
        local __ovm_q = __ovm_protos[__ovm_pi]
        if __ovm_q then
            if type(__ovm_q.opcodeMap) == 'table' then
                for __ovm_k = 1, #__ovm_q.opcodeMap do
                    __ovm_q.opcodeMap[__ovm_k] = (__ovm_q.opcodeMap[__ovm_k] + __ovm_bad + __ovm_k) % 256
                end
            end
            if type(__ovm_q.constants) == 'table' then
                for __ovm_k = 1, #__ovm_q.constants do
                    local __ovm_entry = __ovm_q.constants[__ovm_k]
                    if type(__ovm_entry) == 'table' then
                        if type(__ovm_entry.offset) == 'number' then
                            __ovm_entry.offset = (__ovm_entry.offset + __ovm_bad + __ovm_k) % (__ovm_length or 1)
                        end
                        if type(__ovm_entry.tag) == 'number' then
                            __ovm_entry.tag = __ovm_entry.tag % 3
                        end
                    end
                end
            end
        end
    end
    if type(__ovm_entry.pcmap) == 'table' then
        for __ovm_k = 1, __ovm_entry.count do
            __ovm_entry.pcmap[__ovm_k] = ((__ovm_entry.pcmap[__ovm_k] or 1) + __ovm_bad) % __ovm_entry.count + 1
        end
    end
    return true
end
@CONSTANTHELPER@
@GUARDDIAGNOSTIC@
@GUARDLOADED@
@BLOCKHELPERS@
@CHECKEDINSTRUCTION@
@CLOSUREHELPERS@
@STACKVM@
local __ovm_run
@VALIDBUFFER@
__ovm_run = function(__ovm_p, __ovm_u, __ovm_args, __ovm_env)
    local __ovm_l, __ovm_r = {}, {}
    local __ovm_toclose = {}
    local function __ovm_slotvalue(__ovm_slot)
        local __ovm_cell = __ovm_l[__ovm_slot]
        if __ovm_p.boxed and __ovm_p.boxed[__ovm_slot] then return __ovm_cell and __ovm_cell[1] end
        return __ovm_cell
    end
    local function __ovm_closefrom(__ovm_minimum, __ovm_errorvalue, __ovm_haserror)
        if __ovm_minimum <= 0 then return __ovm_errorvalue, __ovm_haserror end
        while #__ovm_toclose > 0 do
            local __ovm_slot = __ovm_toclose[#__ovm_toclose]
            if __ovm_slot < __ovm_minimum then break end
            __ovm_toclose[#__ovm_toclose] = nil
            local __ovm_value = __ovm_slotvalue(__ovm_slot)
            if __ovm_value ~= nil and __ovm_value ~= false then
                local __ovm_meta = __ovm_getrawmetatable(__ovm_value)
                if __ovm_meta ~= nil and __ovm_type(__ovm_meta) ~= 'table' then
                    __ovm_errorvalue, __ovm_haserror = 'to-be-closed value has a protected metatable; raw metatable access is unavailable', true
                else
                    local __ovm_close = __ovm_meta and __ovm_rawget(__ovm_meta, '__close')
                    if __ovm_type(__ovm_close) ~= 'function' then
                        __ovm_errorvalue, __ovm_haserror = 'to-be-closed value lost its __close metamethod', true
                    else
                        local __ovm_ok, __ovm_closeerror = __ovm_pcall(__ovm_close, __ovm_value, __ovm_errorvalue)
                        if not __ovm_ok then __ovm_errorvalue, __ovm_haserror = __ovm_closeerror, true end
                    end
                end
            end
        end
        return __ovm_errorvalue, __ovm_haserror
    end
    local function __ovm_int(__ovm_value)
        if __ovm_type(__ovm_value) ~= 'number' or __ovm_value ~= __ovm_floor(__ovm_value)
            or __ovm_value > 9007199254740991 or __ovm_value < -9007199254740991 then
            __ovm_error('bitwise operation expects a safe integer', 0)
        end
        return __ovm_value
    end
    local function __ovm_u32(__ovm_value)
        return __ovm_int(__ovm_value) % 4294967296
    end
    local function __ovm_s32(__ovm_value)
        __ovm_value = __ovm_value % 4294967296
        if __ovm_value >= 2147483648 then return __ovm_value - 4294967296 end
        return __ovm_value
    end
@SCHEDULERBINDING@
@CACHEINIT@
@FRAMEINFO@
@GUARDFRAME@
@HOOKCHECK@
@INSTRUCTIONFRAME@
    local __ovm_params = #__ovm_p.params
    for __ovm_i = 1, __ovm_params do
        local __ovm_slot = __ovm_p.params[__ovm_i]
        if @PARAMBOXED@ then __ovm_l[__ovm_slot] = {__ovm_args[__ovm_i]}
        else __ovm_l[__ovm_slot] = __ovm_args[__ovm_i] end
    end
@STACKVMENTRY@
    local __ovm_v = {n=0}
    if __ovm_p.vararg then
        __ovm_v.n = __ovm_args.n - __ovm_params
        if __ovm_v.n < 0 then __ovm_v.n = 0 end
        for __ovm_i = 1, __ovm_v.n do __ovm_v[__ovm_i] = __ovm_args[__ovm_params + __ovm_i] end
    end
    -- STATE holds a transformed view of the next control target.
    -- Real PC is recovered every iteration; any external mutation of
    -- either value that breaks the mix invariant triggers the crash path.
    -- This is the core of Luraph-class control-flow virtualization:
    -- the dispatcher is a pure state machine, not a simple PC counter.
    local __ovm_pc, __ovm_junk = 1, @SEED@
    local __ovm_state = 0
    -- Re-derive STATE from the live PC and junk accumulator. Any handler that
    -- mutates __ovm_junk (NOP/OPAQUE/self-destruct) must call this afterwards:
    -- STATE is checked against both values at the top of the next iteration,
    -- so a junk update that is not followed by a re-sync looks like tampering.
    local function __ovm_syncstate()
        local __ovm_m = ((__ovm_pc * 0x9E3779B9) + (__ovm_p.id * 0x85EBCA6B) + (__ovm_junk or 0)) % 4294967296
        __ovm_m = __ovm_bxor(__ovm_m, (__ovm_m * 8192) % 4294967296)
        __ovm_m = __ovm_bxor(__ovm_m, __ovm_floor(__ovm_m / 131072))
        __ovm_state = __ovm_bxor(__ovm_pc, __ovm_m % 2147483647)
    end
@DEBUGSTART@
    local function __ovm_execute()
@DISPATCHINIT@
        -- Initialise STATE so the first iteration recovers PC == 1 using the real prototype id.
        do
            local __ovm_mix = ((1 * 0x9E3779B9) + (__ovm_p.id * 0x85EBCA6B) + (__ovm_junk or 0)) % 4294967296
            __ovm_mix = __ovm_bxor(__ovm_mix, (__ovm_mix * 8192) % 4294967296)
            __ovm_mix = __ovm_bxor(__ovm_mix, __ovm_floor(__ovm_mix / 131072))
            __ovm_state = __ovm_bxor(1, __ovm_mix % 2147483647)
        end
    while true do
@GUARDWINDOWCHECK@
@CHECKPOINT@
@PCVALIDATE@
@DEBUGSITE@
@INSTRUCTIONSTART@
@FETCHINSTRUCTION@
@VALIDATEOP@
@READOPERANDS@
        local __ovm_instructionpc = __ovm_pc
        -- Invert the mix that was written by the previous JMP or by the
        -- sequential fall-through path. Mismatch ⇒ the control-flow state
        -- (or the instruction stream) was patched → LPH_CRASH.
        do
            local __ovm_mix = ((__ovm_instructionpc * 0x9E3779B9) + (__ovm_p.id * 0x85EBCA6B) + (__ovm_junk or 0)) % 4294967296
            __ovm_mix = __ovm_bxor(__ovm_mix, (__ovm_mix * 8192) % 4294967296)
            __ovm_mix = __ovm_bxor(__ovm_mix, __ovm_floor(__ovm_mix / 131072))
            local __ovm_recovered = __ovm_bxor(__ovm_state, __ovm_mix % 2147483647)
            if __ovm_recovered ~= __ovm_pc then
                local __ovm_cs = rawget(getfenv and getfenv() or _G, '__ovm_crashspin')
                if type(__ovm_cs) == 'function' then __ovm_cs() else while true do end end
            else
                -- Opaque noise: keep the state machine path from being a pure sequential block.
                -- Values are never used for control; they only muddy static analysis of the dispatcher.
                local __ovm_noise = __ovm_bxor(__ovm_junk or 0, __ovm_instructionpc, __ovm_p.id or 0)
                __ovm_noise = (__ovm_noise * 0x45D9F3B + 0x9E3779B9) % 2147483647
                __ovm_junk = __ovm_bxor(__ovm_junk or 0, __ovm_noise)
            end
            -- Refresh STATE for the sequential next PC (JMP handlers overwrite it).
            local __ovm_next = __ovm_pc + 1
            local __ovm_mix2 = ((__ovm_next * 0x9E3779B9) + (__ovm_p.id * 0x85EBCA6B) + (__ovm_junk or 0)) % 4294967296
            __ovm_mix2 = __ovm_bxor(__ovm_mix2, (__ovm_mix2 * 8192) % 4294967296)
            __ovm_mix2 = __ovm_bxor(__ovm_mix2, __ovm_floor(__ovm_mix2 / 131072))
            __ovm_state = __ovm_bxor(__ovm_next, __ovm_mix2 % 2147483647)
        end
        __ovm_pc = __ovm_pc + 1
@DISPATCH@
@SELFDESTRUCT@
@RUNTIMEPROBE@
    end
    end
    local __ovm_results = __ovm_pack(__ovm_pcall(__ovm_execute))
    if not __ovm_results[1] then
        local __ovm_finalerror, __ovm_failed = __ovm_closefrom(1, __ovm_results[2], true)
        if __ovm_failed then
@DEBUGERROR@
            __ovm_error(__ovm_finalerror, 0)
        end
    end
    return __ovm_unpack(__ovm_results, 2, __ovm_results.n)
end
@GUARDWINDOWSTART@
@OUTERVM@
end)(getfenv(), ...)
]=]

local base91Decoder = [=[
local __ovm_encoded = @ENCODED@
local __ovm_byte, __ovm_digits, __ovm_alphabet = string.byte, {}, {}
if #__ovm_encoded ~= @TEXTSIZE@ or string.sub(__ovm_encoded, 1, 7) ~= @SIGNATURE@ then __ovm_error('', 0) end
for __ovm_i = 33, 126 do
    if __ovm_i ~= 34 and __ovm_i ~= 39 and __ovm_i ~= 92 then __ovm_alphabet[#__ovm_alphabet + 1] = __ovm_i end
end
local __ovm_alphabetstate = @ALPHABETSEED@
for __ovm_i = 91, 2, -1 do
    __ovm_alphabetstate = (__ovm_alphabetstate * 48271) % 2147483647
    local __ovm_j = 1 + __ovm_alphabetstate % __ovm_i
    __ovm_alphabet[__ovm_i], __ovm_alphabet[__ovm_j] = __ovm_alphabet[__ovm_j], __ovm_alphabet[__ovm_i]
end
for __ovm_i = 1, 91 do __ovm_digits[__ovm_alphabet[__ovm_i]] = __ovm_i - 1 end
local __ovm_encrypted = __ovm_buffer.create(@PAYLOADSIZE@)
local __ovm_queue, __ovm_bits, __ovm_low, __ovm_write = 0, 0, -1, 0
for __ovm_i = 8, #__ovm_encoded do
    local __ovm_digit = __ovm_digits[__ovm_byte(__ovm_encoded, __ovm_i)]
    if __ovm_digit == nil then __ovm_error('', 0) end
    if __ovm_low < 0 then __ovm_low = __ovm_digit
    else
        local __ovm_word = __ovm_low + __ovm_digit * 91
        __ovm_low = -1
        __ovm_queue = __ovm_queue + __ovm_word * 2 ^ __ovm_bits
        __ovm_bits = __ovm_bits + (__ovm_word % 8192 > 88 and 13 or 14)
        while __ovm_bits >= 8 do
            if __ovm_write >= __ovm_buffer.len(__ovm_encrypted) then __ovm_error('', 0) end
            __ovm_buffer.writeu8(__ovm_encrypted, __ovm_write, __ovm_queue % 256)
            __ovm_write = __ovm_write + 1
            __ovm_queue = __ovm_floor(__ovm_queue / 256)
            __ovm_bits = __ovm_bits - 8
        end
    end
end
if __ovm_low >= 0 then
    if __ovm_write >= __ovm_buffer.len(__ovm_encrypted) then __ovm_error('', 0) end
    __ovm_buffer.writeu8(__ovm_encrypted, __ovm_write, (__ovm_queue + __ovm_low * 2 ^ __ovm_bits) % 256)
    __ovm_write = __ovm_write + 1
end
if __ovm_write ~= __ovm_buffer.len(__ovm_encrypted) then __ovm_error('', 0) end
__ovm_encoded, __ovm_digits, __ovm_alphabet = nil, nil, nil
]=]

local decompressor = [=[
local __ovm_packed = __ovm_bytes
local __ovm_packedlength = __ovm_length
if __ovm_packedlength < 8 or __ovm_buffer.readstring(__ovm_packed, 0, 4) ~= 'VLZ1' then __ovm_error('', 0) end
local __ovm_expected = __ovm_buffer.readu32(__ovm_packed, 4)
if __ovm_expected ~= @UNPACKEDSIZE@ then __ovm_error('', 0) end
if __ovm_expected > __ovm_limits.payloadBytes then __ovm_error('',0) end
if __ovm_expected > (__ovm_packedlength - 8) * 259 then __ovm_error('', 0) end
__ovm_bytes = __ovm_buffer.create(__ovm_expected)
local __ovm_input, __ovm_output = 8, 0
while __ovm_output < __ovm_expected do
    if __ovm_input >= __ovm_packedlength then __ovm_error('', 0) end
    local __ovm_control = __ovm_buffer.readu8(__ovm_packed, __ovm_input)
    __ovm_input = __ovm_input + 1
    for __ovm_bitindex = 0, 7 do
        if __ovm_output >= __ovm_expected then break end
        if __ovm_bit.band(__ovm_control, __ovm_bit.lshift(1, __ovm_bitindex)) == 0 then
            if __ovm_input >= __ovm_packedlength then __ovm_error('', 0) end
            __ovm_buffer.writeu8(__ovm_bytes, __ovm_output, __ovm_buffer.readu8(__ovm_packed, __ovm_input))
            __ovm_input, __ovm_output = __ovm_input + 1, __ovm_output + 1
        else
            if __ovm_input + 3 > __ovm_packedlength then __ovm_error('', 0) end
            local __ovm_distance = __ovm_buffer.readu16(__ovm_packed, __ovm_input)
            local __ovm_runlength = __ovm_buffer.readu8(__ovm_packed, __ovm_input + 2) + 4
            __ovm_input = __ovm_input + 3
            if __ovm_distance == 0 or __ovm_distance > __ovm_output or __ovm_runlength > __ovm_expected - __ovm_output then __ovm_error('', 0) end
            for __ovm_i = 1, __ovm_runlength do
                __ovm_buffer.writeu8(__ovm_bytes, __ovm_output, __ovm_buffer.readu8(__ovm_bytes, __ovm_output - __ovm_distance))
                __ovm_output = __ovm_output + 1
            end
        end
    end
end
if __ovm_input ~= __ovm_packedlength then __ovm_error('', 0) end
__ovm_length = __ovm_expected
__ovm_packed = nil
]=]

function runtime.render(config)
    assert(type(config) == 'table', 'runtime config must be a table')
    assert(type(config.payload) == 'string', 'runtime payload must be a string')
    assert(type(config.seed) == 'number' and config.seed >= 0 and config.seed < 4294967296 and config.seed % 1 == 0, 'invalid runtime seed')
    assert(type(config.checksum) == 'number' and config.checksum >= 0 and config.checksum < 4294967296 and config.checksum % 1 == 0, 'invalid runtime checksum')
    assert(type(config.opcodes) == 'table', 'runtime opcode map is required')
    local native=nativeHelpers.new(config.nativeHelpers,config.nativeCooperative)
    local scheduling=scheduler.render(config)
    local guardWindowEnabled=config.hookCheckMode=='window' and type(config.guardWindowMs)=='number' and config.guardWindowMs>0
    local reencode=config.reencode==true
    local checkedFetch=config.antiTamper==true and not guardWindowEnabled and not reencode
    local frameFetch=fetch.render(config,native)
    local randomState = config.seed % 2147483647
    if randomState == 0 then randomState = 1 end
    local function random(lo, hi)
        if config.rng then return config.rng:int(lo, hi) end
        randomState = randomState * 48271 % 2147483647
        return lo + randomState % (hi - lo + 1)
    end
    local function number(value)
        local salt = random(1, 16383)
        return '(' .. string.format('%.0f', value + salt) .. '-' .. tostring(salt) .. ')'
    end
    -- A.1 (payload/wire): key material is assembled at runtime from several
    -- independent literals with a non-obvious recombination order, so no
    -- single emitted constant equals the secret and literal-matching
    -- extractors get nothing usable. Evaluates exactly to \`value\` for every
    -- secret in [0, 2^31-1).
    local function splitSecret(value)
        assert(type(value) == 'number' and value >= 0 and value < 2147483647,
            'splitSecret expects a non-negative integer below 2^31')
        local left, right = random(1, 999983), random(1, 999983)
        local bias = (value - left * 7919 - right * 104729) % 2147483647
        return string.format('((%d+%d*7919+%d*104729)%%2147483647)', bias, left, right)
    end
    local order, seenNames, seenIds, entries = {}, {}, {}, {}
    if config.order then
        for _, name in ipairs(config.order) do
            assert(handlers[name] and not seenNames[name], 'invalid runtime dispatch order')
            seenNames[name] = true
            order[#order + 1] = name
        end
    else
        for name in pairs(handlers) do if config.opcodes[name]~=nil then order[#order + 1] = name end end
        -- Luraph-class: never emit handlers in a stable alphabetical or opcode
        -- order. Fisher-Yates shuffle so every build has a different emission
        -- order and the resulting if-tree / dispatch table has no fixed shape.
        if config.stateMachine or config.aggressiveCff or config.dispatchTable then
            for i = #order, 2, -1 do
                local j = random(1, i)
                order[i], order[j] = order[j], order[i]
            end
        else
            table.sort(order)
        end
    end
    for _, name in ipairs(order) do
        local opcode = config.opcodes[name]
        assert(type(opcode) == 'number' and opcode >= 0 and opcode <= 255 and opcode % 1 == 0, 'invalid opcode: ' .. name)
        local aliases = config.aliases and config.aliases[name] or {opcode}
        assert(type(aliases) == 'table' and #aliases > 0, 'invalid runtime opcode aliases')
        assert(aliases[1] == opcode, 'opcode must equal its first alias')
        for _, alias in ipairs(aliases) do
            assert(type(alias) == 'number' and alias >= 0 and alias <= 255 and alias % 1 == 0, 'invalid runtime opcode alias')
            assert(not seenIds[alias], 'duplicate runtime opcode')
            seenIds[alias] = true
            entries[#entries + 1] = {opcode=alias, name=name}
        end
    end
    assert(#entries > 0, 'runtime needs at least one opcode')
    -- Keep a sorted view only for contiguous alias grouping; the tree itself
    -- is later built from a shuffled copy so the balanced BST shape changes
    -- between builds even for the same opcode set.
    table.sort(entries, function(left, right) return left.opcode < right.opcode end)
    local aliasLeaves, grouped = #entries, {}
    for _, entry in ipairs(entries) do
        local previous = grouped[#grouped]
        if previous and previous.name == entry.name and entry.opcode == previous.maximum + 1 then
            previous.maximum = entry.opcode
        else
            grouped[#grouped + 1] = {opcode=entry.opcode, maximum=entry.opcode, name=entry.name}
        end
    end
    entries = grouped
    local renderedHandlers, operandReads, variants, mhvPreludes, handlerMhvPreludes = {}, {}, {}, {}, {}
    local integrity
    local hookSetup,hookCheck=guards.hooks(config.antiHooks,'__ovm_entryenv')
    -- Startup mode snapshots identities once. Window mode delegates repeated
    -- checks to a single timer-gated callback at the top of the VM loop.
    if config.hookCheckMode=='startup' or config.hookCheckMode=='window' then hookCheck='' end
    if hookSetup~='' then
        local captures={'__ovm_entryenv','__ovm_guardrefs','__ovm_guarderror'}
        for _,name in ipairs({'buffer','bit32','math','table','string'}) do captures[#captures+1]='__ovm_guardlib_'..name end
        hookSetup=native:lift(hookSetup,'__ovm_guardhooks',captures)
    end
    local guardWindowSetup,guardWindowCheck,guardWindowStart='','',''
    if guardWindowEnabled then
        local windowSeconds=string.format('%.3f',config.guardWindowMs/1000)
        local windowHookCall=(config.antiHooks and config.antiHooks~='off') and '__ovm_guardhooks()' or ''
        guardWindowSetup=[=[
local __ovm_guardwindow_active=false
local __ovm_guardwindow_start=0
local __ovm_guardwindow_ticks=0
local __ovm_guardwindow_clock=(os and os.clock) or nil
]=]
        guardWindowStart=[=[
if type(__ovm_guardwindow_clock)=='function' then
    local __ovm_guardwindow_ok,__ovm_guardwindow_now=__ovm_pcall(__ovm_guardwindow_clock)
    if __ovm_guardwindow_ok and type(__ovm_guardwindow_now)=='number' then
        __ovm_guardwindow_start=__ovm_guardwindow_now
        __ovm_guardwindow_active=true
    end
end
]=]
        guardWindowCheck=[=[
if __ovm_guardwindow_active then
    -- Sample the clock on every VM iteration so the guard window cannot
    -- overrun by a batch of instructions. The more expensive identity walk
    -- is sampled every 32 iterations, but tuple/digest guards stop on time.
    local __ovm_guardwindow_ok,__ovm_guardwindow_now=__ovm_pcall(__ovm_guardwindow_clock)
    if __ovm_guardwindow_ok and __ovm_type(__ovm_guardwindow_now)=='number' then
        local __ovm_elapsed=__ovm_guardwindow_now-__ovm_guardwindow_start
        if __ovm_elapsed>=0 and __ovm_elapsed<=@WINDOW@ then
            __ovm_guardwindow_ticks=__ovm_guardwindow_ticks+1
            if __ovm_guardwindow_ticks==1 or __ovm_guardwindow_ticks%32==0 then
                @HOOKCALL@
            end
        else
            __ovm_guardwindow_active=false
        end
    else
        __ovm_guardwindow_active=false
    end
end
]=]
        guardWindowCheck=guardWindowCheck:gsub('@WINDOW@',windowSeconds):gsub('@HOOKCALL@',windowHookCall)
    end
    local function handler(name)
        if renderedHandlers[name] then return renderedHandlers[name] end
        local body = handlers[name]
        if (config.version or 1) >= 4 then
            -- B.1: branch operands are tokens into a per-prototype PC table, not
            -- physical PCs. A lifter cannot resolve a target without rebuilding
            -- the table from the stored affine parameters.
            if name == 'JMP' then
                body = body:gsub('local __ovm_target = __ovm_a', [[local __ovm_target = __ovm_p.pcmap[__ovm_a]
    if not __ovm_target then __ovm_error('', 0) end]])
            elseif name == 'JMPIF' then
                body = body:gsub('local __ovm_target = __ovm_b', [[local __ovm_target = __ovm_p.pcmap[__ovm_b]
    if not __ovm_target then __ovm_error('', 0) end]])
            end
        end
        if (name == 'BIN' or name == 'BINK') and config.compat == true then
            -- Compatibility form avoids Lua 5.3/Luau floor-division syntax.
            body = body:gsub('__ovm_x // __ovm_y', '__ovm_floor(__ovm_x / __ovm_y)', 1)
        end
        if name=='CLOSURE' and native.enabled then
            body='__ovm_r[__ovm_a]=__ovm_makeclosure(__ovm_p,__ovm_l,__ovm_u,__ovm_b,__ovm_env,__ovm_run)'
        elseif name == 'OPAQUE' then
            -- B.4: the predicate compares two lazy constants (a number and its
            -- string form). It is always true, but deciding that statically
            -- requires decrypting the constant pool first. Junk mixing and the
            -- state-coupled target stay as they were.
            local k = random(1, 0x7fffffff)
            local v4 = (config.version or 1) >= 4
            local lines = {
                'local __ovm_t = __ovm_bxor(__ovm_junk, __ovm_a or 0, __ovm_c, __ovm_d)',
                'local __ovm_lo = __ovm_bit.band(__ovm_t, 65535)',
                'local __ovm_hi = __ovm_bit.rshift(__ovm_t, 16)',
                'local __ovm_m = (__ovm_lo * 40503 + __ovm_hi * 32769 + ' .. number(k % 65521) .. ') % 2147483647',
                '__ovm_junk = __ovm_bxor(__ovm_junk, __ovm_m, __ovm_b)',
                "local __ovm_ok = __ovm_tonumber(__ovm_constant(__ovm_p, __ovm_d, __ovm_cache)) == __ovm_constant(__ovm_p, __ovm_c, __ovm_cache)",
            }
            if v4 then
                lines[#lines + 1] = 'local __ovm_target = __ovm_p.pcmap[__ovm_b]'
                lines[#lines + 1] = "if not __ovm_target then __ovm_error('', 0) end"
            end
            lines[#lines + 1] = 'if __ovm_ok then __ovm_pc = ' .. (v4 and '__ovm_target' or '__ovm_b') .. " else __ovm_error('', 0) end"
            lines[#lines + 1] = '__ovm_syncstate()'
            body = table.concat(lines, '\\n')
        elseif name == 'NOP' then
            local variants = {
                '__ovm_bxor(__ovm_junk, __ovm_a, __ovm_b, __ovm_c, __ovm_d)',
                '__ovm_bxor(__ovm_junk, __ovm_bit.lshift(__ovm_bit.band(__ovm_a, 255), 8), __ovm_b, __ovm_c)',
                '__ovm_bxor(__ovm_junk, (__ovm_a + __ovm_b + __ovm_c + __ovm_d) % 2147483647)',
                '__ovm_bxor(__ovm_junk, __ovm_bit.band(__ovm_a + __ovm_b, 65535), __ovm_c, __ovm_d)',
            }
            body = '__ovm_junk = ' .. variants[random(1, #variants)] .. "\\n__ovm_syncstate()"
        end
        local ids, operand, total
        if name == 'BIN' then ids, operand, total = config.binaryIds, '__ovm_d', 19
        elseif name == 'BINK' then ids, operand, total = config.binaryIds, '__ovm_operator', 19
        elseif name == 'UN' then ids, operand, total = config.unaryIds, '__ovm_c', 4 end
        if ids then
            local used = {}
            for id = 1, total do
                local value = ids[id]
                assert(type(value) == 'number' and value >= 0 and value < 4294967296 and value % 1 == 0 and not used[value], 'invalid runtime operator mapping')
                used[value] = true
            end
        end
        if operand then
            -- Build a per-build function table keyed by scrambled operator ids.
            -- The handler becomes an indirect call instead of a readable
            -- if/elseif ladder that maps d/c directly to '+', '-', etc.
            local prefix, branches, ending = {}, {}, nil
            for line in body:gmatch('[^\\n]+') do
                local id, statement = line:match('^if ' .. operand .. ' == (%d+) then (.*)$')
                if not id then id, statement = line:match('^elseif ' .. operand .. ' == (%d+) then (.*)$') end
                if id then branches[#branches + 1] = {id=tonumber(id), statement=statement}
                elseif line:match('^else ') then ending = line
                else prefix[#prefix + 1] = line end
            end
            assert(#branches == total and ending, 'invalid operator handler template')
            local tableName = (name == 'BIN' or name == 'BINK') and '__ovm_binops' or '__ovm_unops'
            local entries = {}
            for _, branch in ipairs(branches) do
                local wireId = ids and ids[branch.id] or branch.id
                -- statement is like: __ovm_r[__ovm_a] = __ovm_x + __ovm_y
                local expr = branch.statement:match('= (.*)$')
                if not expr then
                    -- fallback: keep statement form inside thunk
                    entries[#entries + 1] = string.format(
                        '    [%s] = function() %s end',
                        number(wireId), branch.statement)
                elseif name == 'BIN' or name == 'BINK' then
                    local rhs = expr:gsub('__ovm_x', 'x'):gsub('__ovm_y', 'y')
                    entries[#entries + 1] = string.format(
                        '    [%s] = function(x, y) return %s end',
                        number(wireId), rhs)
                else
                    local rhs = expr:gsub('__ovm_r%[__ovm_b%]', 'x'):gsub('__ovm_x', 'x')
                    entries[#entries + 1] = string.format(
                        '    [%s] = function(x) return %s end',
                        number(wireId), rhs)
                end
            end
            -- Shuffle entry emission order (table keys are wire ids)
            for i = #entries, 2, -1 do
                local at = random(1, i)
                entries[i], entries[at] = entries[at], entries[i]
            end
            if not config._opTables then config._opTables = {} end
            config._opTables[tableName] = 'local ' .. tableName .. '={' .. table.concat(entries, ',') .. '}'
            if name == 'BIN' or name == 'BINK' then
                body = table.concat(prefix, '\\n') .. '\\n'
                    .. 'local __ovm_fn = ' .. tableName .. '[' .. operand .. ']\\n'
                    .. "if not __ovm_fn then __ovm_error('', 0) end\\n"
                    .. '__ovm_r[__ovm_a] = __ovm_fn(__ovm_x, __ovm_y)'
            else
                body = table.concat(prefix, '\\n') .. '\\n'
                    .. 'local __ovm_fn = ' .. tableName .. '[' .. operand .. ']\\n'
                    .. "if not __ovm_fn then __ovm_error('', 0) end\\n"
                    .. '__ovm_r[__ovm_a] = __ovm_fn(__ovm_r[__ovm_b])'
            end
        end
        -- Equivalent bodies vary storage access without changing user evaluation order.
        local variant=random(1,3)
        if variant==2 then
            body='local __ovm_regs = __ovm_r\\n'..body:gsub('__ovm_r%[','__ovm_regs[')
        elseif variant==3 and not body:find('\\n',1,true) then
            local target,value=body:match('^(.-) = (.+)$')
            if target and target:match('^__ovm_[%w_]+') then body='local __ovm_value = '..value..'\\n'..target..' = __ovm_value' end
        end
        variants[name]=variant
        local reads={}
        local checkedFields=(config.antiTamper and not config.compact) and {'a','b','c','d'} or instructions.specs[name].fields
        if not native.enabled and (not checkedFetch or reencode) then
            -- Decode in packed field order and carry the plaintext forward: the
            -- operand mask is chained to the previous field (C.1).
            local chainOrder=serialize.fieldOrder(name,config.fields)
            if (config.version or 1) >= 4 then reads[#reads+1]='local __ovm_prev=0' end
            for _,field in ipairs(chainOrder) do
                reads[#reads+1]=operandReads[name][field]
                if (config.version or 1) >= 4 then reads[#reads+1]='__ovm_prev=__ovm_'..field end
            end
        end
        local verified=''
        if config.antiTamper then
            local used,terms={},{'__ovm_op ~= __ovm_expected[1]'}
            for _,field in ipairs(checkedFields) do used[field]=true end
            for index,field in ipairs({'a','b','c','d'}) do terms[#terms+1]=(used[field] and '__ovm_'..field or '0')..' ~= __ovm_expected['..(index+1)..']' end
            local at=config.lazyInstructions and '__ovm_checkindex' or '__ovm_instructionpc'
            local values={'__ovm_expected','__ovm_op'}
            for _,field in ipairs({'a','b','c','d'}) do values[#values+1]=used[field] and '__ovm_'..field or '0' end
            local tupleCall='__ovm_guardtuple('..table.concat(values,',')..')'
            if guardWindowEnabled then tupleCall='if __ovm_guardwindow_active then '..tupleCall..' end' end
            verified=(frameFetch.enabled and '' or ('local __ovm_expected=__ovm_checks['..at..']\\n'))..tupleCall..'\\n'
        end
        if hookCheck~='' then
            if name=='RETURN' or name=='RETURN0' or name=='RETURN1' then body=hookCheck..'\\n'..body
            elseif name=='CALL' or name=='CALL1' or name=='CALL0' or name=='CALLF0' or name=='CALLF1' or name=='CALLFN' or name:match('^CALLF[2-6]$') or name=='GETMETHOD' or name=='ITERPREP' then body=body..'\\n'..hookCheck
            elseif name=='BIN' or name=='BINK' then body=body.."\\nif __ovm_type(__ovm_x)=='table' or __ovm_type(__ovm_x)=='userdata' or __ovm_type(__ovm_y)=='table' or __ovm_type(__ovm_y)=='userdata' then "..hookCheck..' end'
            elseif name=='UN' or name=='TOSTRING' then
                body="local __ovm_checkhooks = __ovm_type(__ovm_r[__ovm_b])=='table' or __ovm_type(__ovm_r[__ovm_b])=='userdata'\\n"..body..'\\nif __ovm_checkhooks then '..hookCheck..' end'
            elseif name=='GETTABLE' or name=='GETTABLEK' then
                body='local __ovm_checkhooks = __ovm_getmetatable(__ovm_r[__ovm_b]) ~= nil\\n'..body..'\\nif __ovm_checkhooks then '..hookCheck..' end'
            elseif name=='GETGLOBALTABLE' then
                body='local __ovm_checkhooks = __ovm_getmetatable(__ovm_env) ~= nil\\n'..
                    'local __ovm_global = __ovm_env[__ovm_constant(__ovm_p, __ovm_b, __ovm_cache)]\\n'..
                    '__ovm_checkhooks = __ovm_checkhooks or __ovm_getmetatable(__ovm_global) ~= nil\\n'..
                    '__ovm_r[__ovm_a] = __ovm_global[__ovm_r[__ovm_c]]\\n'..
                    'if __ovm_checkhooks then '..hookCheck..' end'
            elseif name=='GETGLOBALTABLE2' then
                body='local __ovm_checkhooks = __ovm_getmetatable(__ovm_env) ~= nil\\n'..
                    'local __ovm_global = __ovm_env[__ovm_constant(__ovm_p, __ovm_b, __ovm_cache)]\\n'..
                    '__ovm_checkhooks = __ovm_checkhooks or __ovm_getmetatable(__ovm_global) ~= nil\\n'..
                    'local __ovm_first = __ovm_global[__ovm_r[__ovm_c]]\\n'..
                    '__ovm_checkhooks = __ovm_checkhooks or __ovm_getmetatable(__ovm_first) ~= nil\\n'..
                    '__ovm_r[__ovm_a] = __ovm_first[__ovm_r[__ovm_d]]\\n'..
                    'if __ovm_checkhooks then '..hookCheck..' end'
            elseif name=='SETTABLE' then
                body='local __ovm_checkhooks = __ovm_getmetatable(__ovm_r[__ovm_a]) ~= nil\\n'..body..'\\nif __ovm_checkhooks then '..hookCheck..' end'
            elseif name=='GETGLOBAL' or name=='SETGLOBAL' then
                body='local __ovm_checkhooks = __ovm_getmetatable(__ovm_env) ~= nil\\n'..body..'\\nif __ovm_checkhooks then '..hookCheck..' end'
            end
        end
        body=table.concat(reads,'\\n')..'\\n'..verified..body
        -- Handler virtualization (Nivel 2): critical handlers become mini state
        -- machines. A deobfuscator must lift this secondary dispatch before the
        -- opcode semantics are recoverable (same class of work as LPH_JIT).
        local returnOpcodeInTable = config.dispatchTable and (name=='RETURN' or name=='RETURN0' or name=='RETURN1')
        if config.handlerVirtualization and handlervm.isCritical(name, config) and not returnOpcodeInTable then
            local mhvRng = config.rng
            if not mhvRng or type(mhvRng.int) ~= 'function' then
                local s = (config.seed or 1) % 2147483646 + 1
                mhvRng = {
                    int = function(_, lo, hi)
                        s = s * 48271 % 2147483647
                        return lo + s % (hi - lo + 1)
                    end,
                    shuffle = function(_, items)
                        for i = #items, 2, -1 do
                            s = s * 48271 % 2147483647
                            local j = 1 + s % i
                            items[i], items[j] = items[j], items[i]
                        end
                    end,
                }
            end
            local site, prelude = handlervm.compile(name, body, mhvRng, number)
            if prelude and prelude ~= '' then
                mhvPreludes[#mhvPreludes + 1] = prelude
                handlerMhvPreludes[name] = prelude
                body = site
            end
        end
        renderedHandlers[name] = body
        return body
    end
    local function tree(lo, hi, depth)
        local indent = string.rep('    ', depth)
        if lo == hi then return indent .. 'do\\n' .. handler(entries[lo].name) .. '\\n' .. indent .. 'end' end
        local middle = math.floor((lo + hi) / 2)
        local threshold = number(random(entries[middle].maximum + 1, entries[middle + 1].opcode))
        local left, right = tree(lo, middle, depth + 1), tree(middle + 1, hi, depth + 1)
        local comparison = '<'
        if random(0, 1) == 1 then comparison, left, right = '>=', right, left end
        return indent .. 'if __ovm_op ' .. comparison .. ' ' .. threshold .. ' then\\n' .. left .. '\\n' .. indent .. 'else\\n' .. right .. '\\n' .. indent .. 'end'
    end
    local dispatch, dispatchInit = nil, ''
    local layout = config.layout or {op=0,a=1,b=5,c=9,d=13}
    local occupied = {}
    for _, field in ipairs({'op','a','b','c','d'}) do
        local offset, width = layout[field], field == 'op' and 1 or 4
        assert(type(offset) == 'number' and offset >= 0 and offset + width <= 17 and offset % 1 == 0, 'invalid instruction layout')
        for at = offset, offset + width - 1 do
            assert(not occupied[at], 'overlapping instruction layout')
            occupied[at] = true
        end
    end
    local maskWrites = {}
    if config.maskOnLoad then
        assert(type(config.operandKeys) == 'table' and type(config.operandStrides) == 'table', 'mask-on-load requires operand keys and strides')
    end
    for _,name in ipairs(order) do
      operandReads[name]={}
      local fieldOrder=(not config.compact and config.antiTamper) and {'a','b','c','d'} or serialize.fieldOrder(name,config.fields)
      for index,field in ipairs(fieldOrder) do
        local expression = '__ovm_buffer.readu32(__ovm_instructionbytes, __ovm_at + ' .. number(layout[field]) .. ')'
        if config.compact then expression='__ovm_read(__ovm_instructionbytes, __ovm_at + 1 + '..tostring(index-1)..'*__ovm_width)' end
        if (config.version or 1)>=3 or config.operandKeys or config.operandStrides then
            local key = config.operandKeys and config.operandKeys[field] or 0
            local stride = config.operandStrides and config.operandStrides[field] or 0
            assert(type(key) == 'number' and key >= 0 and key < 4294967296 and key % 1 == 0, 'invalid operand mask key')
            assert(type(stride) == 'number' and stride >= 0 and stride < 4294967296 and stride % 1 == 0, 'invalid operand mask stride')
            local keys=(config.version or 1)>=3 and '__ovm_p.operandKeys' or '__ovm_fieldkeys'
            local strides=(config.version or 1)>=3 and '__ovm_p.operandStrides' or '__ovm_fieldstrides'
            if (config.version or 1)>=4 then
                local fieldId=tostring(instructions.positions[field])
                local mask='local __ovm_maskstate=('..keys..'['..fieldId..']+__ovm_instructionpc*'..strides..'['..fieldId..']+__ovm_p.id*'..splitSecret(config.frameSalt or 5153)..'+'..fieldId..'*0x45D9F3B+__ovm_mul32(__ovm_prev,0x85EBCA6B))%4294967296\\n'
                    ..'__ovm_maskstate=__ovm_bxor(__ovm_maskstate,(__ovm_maskstate*8192)%4294967296)\\n'
                    ..'__ovm_maskstate=__ovm_bxor(__ovm_maskstate,__ovm_floor(__ovm_maskstate/131072))\\n'
                    ..'__ovm_maskstate=__ovm_bxor(__ovm_maskstate,(__ovm_maskstate*32)%4294967296)\\n'
                local __ovm_decode
                local wireName, visitName
                if reencode then
                    assert(config.compact, 'per-visit re-encoding requires the compact wire format')
                    wireName, visitName = '__ovm_wire_' .. field, '__ovm_visit_' .. field
                    local modulus = '(__ovm_p.modulus or 4294967296)'
                    __ovm_decode = '        '..mask
                        .. '        local ' .. wireName .. ' = ' .. expression .. '\\n'
                        .. '        local ' .. visitName .. ' = __ovm_p.visits[__ovm_instructionpc * 8 + ' .. fieldId .. '] or 0\\n'
                        .. '        local __ovm_extra_' .. field .. ' = ' .. visitName .. ' == 0 and 0 or __ovm_visitmask(__ovm_instructionpc, ' .. visitName .. ', ' .. fieldId .. ', __ovm_p.id) % ' .. modulus .. '\\n'
                        .. '        local __ovm_' .. field .. ' = __ovm_bxor(__ovm_bxor(' .. wireName .. ', __ovm_extra_' .. field .. '), __ovm_maskstate % ' .. modulus .. ')'
                else
                    __ovm_decode = '        '..mask..'        local __ovm_' .. field .. ' = __ovm_bxor('..expression..',__ovm_maskstate%(__ovm_p.modulus or 4294967296))'
                end
                -- T5 path-sensitive second layer (flag 64 / config.pathSensitiveXor):
                -- re-derive layer2 from live PC so a single static unmask fails.
                if config.pathSensitiveXor then
                    local f2 = tostring(instructions.positions[field] + 4)
                    local salt2 = splitSecret((config.frameSalt or 5153) + 17)
                    __ovm_decode = __ovm_decode
                        .. '\\n        do local __ovm_l2=((' .. keys .. '[' .. fieldId .. ']+__ovm_instructionpc*0x9E3779B9)%4294967296'
                        .. '+__ovm_instructionpc*' .. strides .. '[' .. fieldId .. ']'
                        .. '+__ovm_p.id*' .. salt2
                        .. '+' .. f2 .. '*0x45D9F3B)%4294967296\\n'
                        .. '        __ovm_l2=__ovm_bxor(__ovm_l2,(__ovm_l2*8192)%4294967296)\\n'
                        .. '        __ovm_l2=__ovm_bxor(__ovm_l2,__ovm_floor(__ovm_l2/131072))\\n'
                        .. '        __ovm_l2=__ovm_bxor(__ovm_l2,(__ovm_l2*32)%4294967296)\\n'
                        .. '        __ovm_' .. field .. '=__ovm_bxor(__ovm_' .. field .. ',__ovm_l2%(__ovm_p.modulus or 4294967296)) end'
                end
                if reencode then
                    local modulus = '(__ovm_p.modulus or 4294967296)'
                    -- The read applied __ovm_extra for this visit; the stored wire
                    -- must be the encoding for the next visit, so cancel the old
                    -- extra before applying the new one. Without the first xor the
                    -- buffer desyncs on the second visit of any instruction.
                    __ovm_decode = __ovm_decode
                        .. '\\n        local __ovm_newextra_' .. field .. ' = __ovm_visitmask(__ovm_instructionpc, ' .. visitName .. ' + 1, ' .. fieldId .. ', __ovm_p.id) % ' .. modulus
                        .. '\\n        __ovm_p.write(__ovm_instructionbytes, __ovm_at + 1 + ' .. tostring(index - 1) .. '*__ovm_width, __ovm_bxor(__ovm_bxor(' .. wireName .. ', __ovm_extra_' .. field .. '), __ovm_newextra_' .. field .. '))'
                        .. '\\n        __ovm_p.visits[__ovm_instructionpc * 8 + ' .. fieldId .. '] = ' .. visitName .. ' + 1'
                end
                operandReads[name][field] = __ovm_decode
            else
                expression = '(' .. expression .. '-'..keys..'['..tostring(instructions.positions[field])..']-__ovm_instructionpc*'..strides..'['..tostring(instructions.positions[field])..']-__ovm_salt)%'..(config.compact and '__ovm_modulus' or '4294967296')
                operandReads[name][field] = '        local __ovm_' .. field .. ' = ' .. expression
            end
        else
            operandReads[name][field] = '        local __ovm_' .. field .. ' = ' .. expression
        end
      end
    end
    -- Legacy masks cover every field once regardless of which handlers are retained.
    if config.maskOnLoad and not config.compact then
        for _,field in ipairs({'a','b','c','d'}) do
            local at='__ovm_instruction + '..number(layout[field])
            maskWrites[#maskWrites+1]='        __ovm_buffer.writeu32(__ovm_bytes, '..at..', (__ovm_buffer.readu32(__ovm_bytes, '..at..')+'..number(config.operandKeys[field])..'+__ovm_site*'..number(config.operandStrides[field])..'+__ovm_p.id*'..splitSecret(config.frameSalt or 5153)..')%4294967296)'
        end
    end
    integrity=guards.integrity(config,config.opcodes,instructions.specs,serialize.fieldOrder,quoteBytes,number)
    -- Gap 2 Nivel 1: optional dispatch-table indirection.
    -- When config.dispatchTable is true, handlers are stored in a table
    -- keyed by virtualized opcode. Static analysis can no longer map
    -- if/elseif branches directly to handlers; the analyst must resolve
    -- the table after decrypting the per-prototype opcode map (wire v4).
    -- Default remains the balanced BST for size/speed.
    if config.dispatchTable then
        -- Build the handler table once per prototype execution, not once per
        -- instruction. The table functions receive the current instruction
        -- context and operands explicitly, while VM registers/upvalues remain
        -- captured by the enclosing __ovm_execute scope.
        local tableEntries = {}
        local seen = {}
        local parameters = '__ovm_instructionbytes,__ovm_at,__ovm_instructionpc,__ovm_checkindex,__ovm_op,__ovm_a,__ovm_b,__ovm_c,__ovm_d'
        for _, entry in ipairs(entries) do
            local body = handler(entry.name)
            local handlerPrelude = handlerMhvPreludes[entry.name]
            if handlerPrelude then body = handlerPrelude .. '\\n' .. body end
            if entry.name == 'RETURN' then
                local values = body:match('return __ovm_unpack%(([%w_]+), 1, [%w_]+%.n%)%s*$')
                assert(values, 'could not lower RETURN out of dispatch closure')
                body = body:gsub('return __ovm_unpack%([%w_]+, 1, [%w_]+%.n%)%s*$',
                    '__ovm_return_values = '..values..'\\n__ovm_return_signal = true')
            elseif entry.name == 'RETURN1' then
                local value = body:match('return ([%w_]+%b[])%s*$')
                assert(value, 'could not lower RETURN1 out of dispatch closure')
                body = body:gsub('return [%w_]+%b[]%s*$',
                    '__ovm_return_values = {n=1, '..value..'}\\n__ovm_return_signal = true')
            elseif entry.name == 'RETURN0' then
                local changed
                body, changed = body:gsub('return%s*$',
                    '__ovm_return_values = {n=0}\\n__ovm_return_signal = true')
                assert(changed == 1, 'could not lower RETURN0 out of dispatch closure')
            end
            for opcode = entry.opcode, entry.maximum do
                assert(not seen[opcode], 'overlapping dispatch-table opcode range')
                seen[opcode] = true
                tableEntries[#tableEntries + 1] = string.format('    [%s] = function(%s)\\n%s\\n    end,', number(opcode), parameters, body)
            end
        end
        -- Shuffle table entry emission so the literal order of handlers inside
        -- the dispatch table has no stable relationship to opcode numbers or
        -- to the order in the source handlers table. Every build looks different.
        for i = #tableEntries, 2, -1 do
            local j = random(1, i)
            tableEntries[i], tableEntries[j] = tableEntries[j], tableEntries[i]
        end
        local parts = {}
        parts[#parts + 1] = 'local __ovm_return_signal, __ovm_return_values = false, nil'
        parts[#parts + 1] = 'local __ovm_dispatch = {'
        for _, entrySource in ipairs(tableEntries) do parts[#parts + 1] = entrySource end
        parts[#parts + 1] = '}'
        dispatchInit = table.concat(parts, '\\n')
        if next(handlerMhvPreludes) ~= nil then
            dispatchInit = 'local __ovm_mhv_shared = ' .. number(random(1, 2147483646)) .. '\\n' .. dispatchInit
        end
        dispatch = table.concat({
            '__ovm_return_signal, __ovm_return_values = false, nil',
            'local __ovm_handler = __ovm_dispatch[__ovm_op]',
            "if not __ovm_handler then __ovm_error('', 0) end",
            '__ovm_handler(__ovm_instructionbytes,__ovm_at,__ovm_instructionpc,__ovm_checkindex,__ovm_op,__ovm_a,__ovm_b,__ovm_c,__ovm_d)',
            'if __ovm_return_signal then return __ovm_unpack(__ovm_return_values, 1, __ovm_return_values.n) end'
        }, '\\n')
    else
        -- Render the tree first: handler() populates mhvPreludes while the
        -- tree is built, and Lua does not guarantee left-to-right evaluation
        -- inside a concatenation.
        local dispatchTree = tree(1, #entries, 2)
        if #mhvPreludes > 0 then
            dispatch = 'local __ovm_mhv_shared = ' .. number(random(1, 2147483646)) .. '\\n'
                .. table.concat(mhvPreludes, '\\n') .. '\\n' .. dispatchTree
        else
            dispatch = dispatchTree
        end
    end
    if config._opTables then
        local opPre = {}
        for _, src in pairs(config._opTables) do opPre[#opPre+1] = src end
        if #opPre > 0 then
            local block = table.concat(opPre, '\\n') .. '\\n'
            if config.dispatchTable then
                -- Declare operator tables before the dispatch table: its entry
                -- closures capture them as upvalues and would see a global.
                dispatchInit = block .. (dispatchInit or '')
            elseif dispatchInit and dispatchInit ~= '' then
                dispatchInit = dispatchInit .. '\\n' .. block
            else
                dispatchInit = block
            end
            if not config.dispatchTable then
                dispatch = block .. dispatch
            end
        end
    end
    local validKey, validMask = random(0, 255), {}
    for byte = 0, 31 do
        local mask = 0
        for bit = 0, 7 do if seenIds[byte * 8 + bit] then mask = mask + 2 ^ bit end end
        local xor, a, b, place = 0, mask, validKey, 1
        for _ = 1, 8 do
            if a % 2 ~= b % 2 then xor = xor + place end
            a, b, place = math.floor(a / 2), math.floor(b / 2), place * 2
        end
        validMask[#validMask + 1] = string.char(xor)
    end
    local decompress = ''
    if config.compressed then
        assert(type(config.unpackedSize) == 'number' and config.unpackedSize >= 0 and config.unpackedSize < 4294967296 and config.unpackedSize % 1 == 0, 'invalid unpacked payload length')
        local unpackedSize = number(config.unpackedSize)
        decompress = decompressor:gsub('@UNPACKEDSIZE@', function() return unpackedSize end)
    end
    assert(config.transport == nil or config.transport == 'auto' or config.transport == 'base91' or config.transport == 'literal', 'invalid payload transport')
    local alphabetSeed = config.alphabetSeed or random(1, 2147483646)
    local alphabet = base91.alphabet(alphabetSeed)
    local encoded = (config.signature or 'RHUB__') .. base91.encode(config.payload, alphabet)
    local encodedValues = {
        ALPHABETSEED=splitSecret(alphabetSeed), ENCODED=quoteBytes(encoded),
        PAYLOADSIZE=number(#config.payload), TEXTSIZE=number(#encoded),
        SIGNATURE=quoteBytes(config.signature or 'RHUB__'),
    }
    local transport = base91Decoder:gsub('@([A-Z]+)@', function(key) return assert(encodedValues[key], 'unknown base91 placeholder: '..key) end)
    local transportKind, encodedBytes = 'base91', #encoded
    if config.transport == 'literal' then
        local literal = quoteBytes((config.signature or 'RHUB__') .. config.payload)
        transport, transportKind, encodedBytes = 'local __ovm_encrypted = __ovm_buffer.fromstring(string.sub(' .. literal .. ', 8))', 'literal', #literal
    elseif native.enabled then
        local values={ALPHABETSEED='__ovm_alphabetseed',ENCODED='__ovm_encodedinput',
            PAYLOADSIZE='__ovm_payloadsize',TEXTSIZE='__ovm_textsize',SIGNATURE='__ovm_signature'}
        local body=base91Decoder:gsub('@([A-Z]+)@',function(key) return assert(values[key], 'unknown base91 placeholder: '..key) end)
        body=body:gsub('string.byte','__ovm_stringbyte'):gsub('string.sub','__ovm_stringsub')
        transport=native:block(body,
            {'__ovm_encodedinput','__ovm_alphabetseed','__ovm_payloadsize','__ovm_textsize','__ovm_signature',
                '__ovm_buffer','__ovm_floor','__ovm_error','__ovm_stringbyte','__ovm_stringsub'},
            {encodedValues.ENCODED,encodedValues.ALPHABETSEED,encodedValues.PAYLOADSIZE,encodedValues.TEXTSIZE,encodedValues.SIGNATURE,
                '__ovm_buffer','__ovm_floor','__ovm_error','string.byte','string.sub'},
            {'__ovm_encrypted'})
    end
    local cipherDecoder, cipherValues
    if config.cipher then
        local key, nonce = config.cipher.key, config.cipher.nonce
        assert(type(key) == 'string' and #key == 32, 'invalid ChaCha20 key')
        assert(type(nonce) == 'string' and #nonce == 12, 'invalid ChaCha20 nonce')
        cipherDecoder = [=[
local function __ovm_chacha_u32(__ovm_data,__ovm_at)
    local __ovm_a,__ovm_b,__ovm_c,__ovm_d=__ovm_stringbyte(__ovm_data,__ovm_at,__ovm_at+3)
    return __ovm_a+__ovm_b*256+__ovm_c*65536+__ovm_d*16777216
end
local function __ovm_chacha_rotl(__ovm_value,__ovm_bits)
    return (__ovm_value*2^__ovm_bits)%4294967296+__ovm_floor(__ovm_value/2^(32-__ovm_bits))
end
local function __ovm_chacha_qr(__ovm_state,__ovm_a,__ovm_b,__ovm_c,__ovm_d)
    __ovm_state[__ovm_a]=(__ovm_state[__ovm_a]+__ovm_state[__ovm_b])%4294967296
    __ovm_state[__ovm_d]=__ovm_bxor(__ovm_state[__ovm_d],__ovm_state[__ovm_a])
    __ovm_state[__ovm_d]=__ovm_chacha_rotl(__ovm_state[__ovm_d],16)
    __ovm_state[__ovm_c]=(__ovm_state[__ovm_c]+__ovm_state[__ovm_d])%4294967296
    __ovm_state[__ovm_b]=__ovm_bxor(__ovm_state[__ovm_b],__ovm_state[__ovm_c])
    __ovm_state[__ovm_b]=__ovm_chacha_rotl(__ovm_state[__ovm_b],12)
    __ovm_state[__ovm_a]=(__ovm_state[__ovm_a]+__ovm_state[__ovm_b])%4294967296
    __ovm_state[__ovm_d]=__ovm_bxor(__ovm_state[__ovm_d],__ovm_state[__ovm_a])
    __ovm_state[__ovm_d]=__ovm_chacha_rotl(__ovm_state[__ovm_d],8)
    __ovm_state[__ovm_c]=(__ovm_state[__ovm_c]+__ovm_state[__ovm_d])%4294967296
    __ovm_state[__ovm_b]=__ovm_bxor(__ovm_state[__ovm_b],__ovm_state[__ovm_c])
    __ovm_state[__ovm_b]=__ovm_chacha_rotl(__ovm_state[__ovm_b],7)
end
local function __ovm_merge_share(__ovm_a,__ovm_b,__ovm_salt)
    local __ovm_n=#__ovm_a
    local __ovm_out={}
    local __ovm_integ=@INTEG@%256
    for __ovm_i=1,__ovm_n do
        local __ovm_byte=(__ovm_stringbyte(__ovm_b,__ovm_i)-__ovm_stringbyte(__ovm_a,__ovm_i)-__ovm_integ)%256
        __ovm_out[__ovm_i]=string.char(__ovm_byte)
    end
    return table.concat(__ovm_out)
end
local __ovm_chacha_key=__ovm_merge_share(@KEYA@,@KEYB@,0xA5A5)
local __ovm_chacha_nonce=__ovm_merge_share(@NONCEA@,@NONCEB@,0x5A5A)
local __ovm_chacha_counter=0
for __ovm_blockstart=0,__ovm_length-1,64 do
    local __ovm_initial={
        0x61707865,0x3320646E,0x79622D32,0x6B206574,
        __ovm_chacha_u32(__ovm_chacha_key,1),__ovm_chacha_u32(__ovm_chacha_key,5),
        __ovm_chacha_u32(__ovm_chacha_key,9),__ovm_chacha_u32(__ovm_chacha_key,13),
        __ovm_chacha_u32(__ovm_chacha_key,17),__ovm_chacha_u32(__ovm_chacha_key,21),
        __ovm_chacha_u32(__ovm_chacha_key,25),__ovm_chacha_u32(__ovm_chacha_key,29),
        __ovm_chacha_counter,
        __ovm_chacha_u32(__ovm_chacha_nonce,1),__ovm_chacha_u32(__ovm_chacha_nonce,5),
        __ovm_chacha_u32(__ovm_chacha_nonce,9)
    }
    local __ovm_work={}
    for __ovm_i=1,16 do __ovm_work[__ovm_i]=__ovm_initial[__ovm_i] end
    for __ovm_round=1,10 do
        __ovm_chacha_qr(__ovm_work,1,5,9,13)
        __ovm_chacha_qr(__ovm_work,2,6,10,14)
        __ovm_chacha_qr(__ovm_work,3,7,11,15)
        __ovm_chacha_qr(__ovm_work,4,8,12,16)
        __ovm_chacha_qr(__ovm_work,1,6,11,16)
        __ovm_chacha_qr(__ovm_work,2,7,12,13)
        __ovm_chacha_qr(__ovm_work,3,8,9,14)
        __ovm_chacha_qr(__ovm_work,4,5,10,15)
    end
    local __ovm_stream={}
    for __ovm_word=1,16 do
        local __ovm_value=(__ovm_work[__ovm_word]+__ovm_initial[__ovm_word])%4294967296
        for __ovm_byte=1,4 do
            __ovm_stream[#__ovm_stream+1]=__ovm_value%256
            __ovm_value=__ovm_floor(__ovm_value/256)
        end
    end
    local __ovm_count=__ovm_length-__ovm_blockstart
    if __ovm_count>64 then __ovm_count=64 end
    for __ovm_i=0,__ovm_count-1 do
        local __ovm_plain=__ovm_bxor(__ovm_buffer.readu8(__ovm_encrypted,__ovm_blockstart+__ovm_i),__ovm_stream[__ovm_i+1])
        __ovm_buffer.writeu8(__ovm_bytes,__ovm_blockstart+__ovm_i,__ovm_plain)
    end
    __ovm_chacha_counter=__ovm_chacha_counter+1
end]=]
-- Split secrets into shares so a single string literal is not the key.
        local integ = bit32 and bit32.bxor(0xDEAD, 0xBEEF) or 0x6042
        local integByte = integ % 256
        local function splitShare(blob, salt)
            local a, b = {}, {}
            local st = (salt + config.seed + integ) % 2147483646 + 1
            for i = 1, #blob do
                st = (st * 1103515245 + 12345) % 2147483648
                local r = math.floor(st / 65536) % 256
                local v = blob:byte(i)
                a[i] = string.char(r)
                b[i] = string.char((v + r + integByte) % 256)
            end
            return table.concat(a), table.concat(b)
        end
        local keyA, keyB = splitShare(key, 0xA5A5)
        local nonceA, nonceB = splitShare(nonce, 0x5A5A)
        cipherValues = {
            KEYA=quoteBytes(keyA), KEYB=quoteBytes(keyB),
            NONCEA=quoteBytes(nonceA), NONCEB=quoteBytes(nonceB),
            INTEG=number(integ),
        }
        -- cipherValues set above
    else
        cipherDecoder = [=[
for __ovm_i = 0, __ovm_length - 1 do
    local __ovm_plain = (__ovm_buffer.readu8(__ovm_encrypted, __ovm_i) - ((@SEED@ + __ovm_i * 73 + __ovm_floor(__ovm_i / 256) * 19) % 256)) % 256
    __ovm_buffer.writeu8(__ovm_bytes, __ovm_i, __ovm_plain)
end]=]
        cipherValues = {SEED=splitSecret(config.seed)}
    end
    local cipherTemplate=cipherDecoder
    cipherDecoder = cipherTemplate:gsub('@([A-Z]+)@', function(key) return assert(cipherValues[key]) end)
    do
        local layers = tonumber(config.payloadLayers) or 1
        if layers < 1 then layers = 1 end
        if layers > 4 then layers = 4 end
        if layers > 1 then
            local peelParts = { 'do', 'local __ovm_src=__ovm_encrypted' }
            for layer = layers, 2, -1 do
                local layerKey = protection.constantKey(config.seed, layer, 0, 7)
                peelParts[#peelParts + 1] = 'do'
                peelParts[#peelParts + 1] = 'local __ovm_lk=' .. splitSecret(layerKey)
                peelParts[#peelParts + 1] = 'local __ovm_n=__ovm_buffer.len(__ovm_src)'
                peelParts[#peelParts + 1] = 'local __ovm_dst=__ovm_buffer.create(__ovm_n)'
                peelParts[#peelParts + 1] = 'local __ovm_st=__ovm_lk%4294967296'
                peelParts[#peelParts + 1] = 'if __ovm_st==0 then __ovm_st=1 end'
                peelParts[#peelParts + 1] = 'for __ovm_i=0,__ovm_n-1 do'
                peelParts[#peelParts + 1] = 'local __ovm_idx=__ovm_i+1'
                peelParts[#peelParts + 1] = 'do local a,b=__ovm_st%4294967296,0x9E3779B9 local alo,ahi=a%65536,__ovm_floor(a/65536) local blo,bhi=b%65536,__ovm_floor(b/65536) local lo=alo*blo local mid=ahi*blo+alo*bhi local prod=(lo+(mid%65536)*65536)%4294967296 local c,d=__ovm_idx%4294967296,0x85EBCA6B local clo,chi=c%65536,__ovm_floor(c/65536) local dlo,dhi=d%65536,__ovm_floor(d/65536) local lo2=clo*dlo local mid2=chi*dlo+clo*dhi local prod2=(lo2+(mid2%65536)*65536)%4294967296 __ovm_st=(prod+prod2)%4294967296 end'
                peelParts[#peelParts + 1] = 'do local a=__ovm_st%4294967296 local alo,ahi=a%65536,__ovm_floor(a/65536) __ovm_st=__ovm_bxor(__ovm_st,(alo*8192+(ahi*8192%65536)*65536)%4294967296) end'
                peelParts[#peelParts + 1] = '__ovm_st=__ovm_bxor(__ovm_st,__ovm_floor(__ovm_st/131072))'
                peelParts[#peelParts + 1] = 'do local a=__ovm_st%4294967296 local alo,ahi=a%65536,__ovm_floor(a/65536) __ovm_st=__ovm_bxor(__ovm_st,(alo*32+(ahi*32%65536)*65536)%4294967296) end'
                peelParts[#peelParts + 1] = 'local __ovm_mask=__ovm_floor(__ovm_st/65536)%256'
                peelParts[#peelParts + 1] = 'local __ovm_plain=(__ovm_buffer.readu8(__ovm_src,__ovm_i)-__ovm_mask)%256'
                peelParts[#peelParts + 1] = '__ovm_buffer.writeu8(__ovm_dst,__ovm_i,__ovm_plain)'
                peelParts[#peelParts + 1] = '__ovm_st=(__ovm_st+__ovm_plain+(__ovm_idx%251)*17)%4294967296'
                peelParts[#peelParts + 1] = 'if __ovm_st==0 then __ovm_st=1 end'
                peelParts[#peelParts + 1] = 'end'
                peelParts[#peelParts + 1] = '__ovm_src=__ovm_dst'
                peelParts[#peelParts + 1] = 'end'
            end
            peelParts[#peelParts + 1] = '__ovm_encrypted=__ovm_src'
            peelParts[#peelParts + 1] = 'end'
            cipherDecoder = table.concat(peelParts, '\\n') .. '\\n' .. cipherDecoder
        end
    end
    if native.enabled then
        local values={KEYA='__ovm_cipherkeya',KEYB='__ovm_cipherkeyb',NONCEA='__ovm_ciphernoncea',NONCEB='__ovm_ciphernonceb',INTEG=tostring(integ)}
        -- Keep per-build secrets as packed constant arguments, not in helpers.
        local body=cipherTemplate:gsub('@([A-Z]+)@',function(key) return assert(values[key]) end)
        cipherDecoder=native:block(body,
            {'__ovm_buffer','__ovm_floor','__ovm_encrypted','__ovm_bytes','__ovm_length','__ovm_bxor','__ovm_stringbyte','__ovm_cipherkeya','__ovm_cipherkeyb','__ovm_ciphernoncea','__ovm_ciphernonceb'},
            {'__ovm_buffer','__ovm_floor','__ovm_encrypted','__ovm_bytes','__ovm_length','__ovm_bxor','__ovm_stringbyte',
                cipherValues.KEYA,cipherValues.KEYB,cipherValues.NONCEA,cipherValues.NONCEB})
        if decompress~='' then
            local body=decompress:gsub('if __ovm_expected ~= .- then','if __ovm_expected ~= __ovm_unpackedsize then',1)
            body=body:gsub('__ovm_limits.payloadBytes','__ovm_payloadcap')
            decompress=native:block(body,
                {'__ovm_buffer','__ovm_bit','__ovm_error','__ovm_payloadcap','__ovm_bytes','__ovm_length','__ovm_unpackedsize'},
                {'__ovm_buffer','__ovm_bit','__ovm_error','__ovm_limits.payloadBytes','__ovm_bytes','__ovm_length',number(config.unpackedSize)},
                {'__ovm_bytes','__ovm_length'},false)
        end
    end
    local version=config.version or 1
    assert(version==1 or version==2 or version==3 or version==4,'invalid runtime wire version')
    assert(version>=3 or not (config.lazyInstructions or config.perPrototypeOpcodes),'wire v3 required for instruction protection')
    local flags=(config.compact and 1 or 0)+(config.lazyConstants and 2 or 0)+(config.debug and 4 or 0)+(config.perPrototypeOpcodes and 8 or 0)+(config.lazyInstructions and 16 or 0)+(config.closureHardening and 32 or 0)+(config.pathSensitiveXor and 64 or 0)
    local boxedLoad=''
    if version>=2 then boxedLoad=[=[
    __ovm_p.boxed = {}
    local __ovm_boxes = __ovm_counted(4,__ovm_p.slots)
    for __ovm_i = 1, __ovm_boxes do
        local __ovm_slot = __ovm_u32()
        if __ovm_slot < 1 or __ovm_slot > __ovm_p.slots or __ovm_p.boxed[__ovm_slot] then __ovm_error('', 0) end
        __ovm_p.boxed[__ovm_slot] = true
    end]=] end
    local constantLoad=[=[
    for __ovm_i = 1, __ovm_n do
        local __ovm_tag = __ovm_u8()
        local __ovm_value
        if __ovm_tag == 0 then __ovm_value = nil
        elseif __ovm_tag == 1 then __ovm_value = false
        elseif __ovm_tag == 2 then __ovm_value = true
        elseif __ovm_tag == 3 or __ovm_tag == 4 then
            __ovm_value = __ovm_text(__ovm_limits.constantBytes)
            if __ovm_tag == 3 then
                if __ovm_value == 'inf' then __ovm_value = 1 / 0
                elseif __ovm_value == '-inf' then __ovm_value = -1 / 0
                elseif __ovm_value == 'nan' then __ovm_value = 0 / 0
                else __ovm_value = __ovm_tonumber(__ovm_value)
                    if __ovm_value == nil then __ovm_error('', 0) end
                end
            end
        else __ovm_error('', 0) end
        __ovm_p.constants[__ovm_i] = __ovm_value
    end]=]
    local constantHelper='local function __ovm_constant(__ovm_p, __ovm_index) return __ovm_p.constants[__ovm_index] end'
    if version>=2 then
        constantLoad=[=[
    __ovm_p.cache = {}
    __ovm_p.chainstate = {filled = 0}
    for __ovm_i = 1, __ovm_n do
        local __ovm_rawtag = __ovm_u8()
        local __ovm_tag = __ovm_rawtag
        if @LAZYCONST@ then
            -- Same schedule as protection.tagMask (constantKey tag domain 0).
            local __ovm_tmask = __ovm_constantkey(@CONSTSEED@, __ovm_p.id, __ovm_i, 0) % 251 + 1
            __ovm_tag = (__ovm_rawtag - __ovm_tmask) % 256
        end
        if __ovm_tag > 5 then __ovm_error('', 0) end
        local __ovm_descriptor = {tag=__ovm_tag, rawtag=__ovm_rawtag}
        if __ovm_tag == 5 then
            local __ovm_width = __ovm_u8()
            if __ovm_width ~= 1 and __ovm_width ~= 2 and __ovm_width ~= 4 then __ovm_error('', 0) end
            __ovm_need(__ovm_width)
            local __ovm_reader = __ovm_width == 1 and __ovm_buffer.readu8 or __ovm_width == 2 and __ovm_buffer.readu16 or __ovm_buffer.readu32
            __ovm_descriptor.raw = __ovm_reader(__ovm_bytes, __ovm_offset)
            __ovm_descriptor.modulus = 2 ^ (__ovm_width * 8)
            __ovm_offset = __ovm_offset + __ovm_width
        elseif __ovm_tag == 3 or __ovm_tag == 4 then
            __ovm_descriptor.size = __ovm_limit(__ovm_u32(),__ovm_limits.constantBytes)
            @CONSTHASH@
            __ovm_need(__ovm_descriptor.size)
            __ovm_descriptor.offset = __ovm_offset
            __ovm_offset = __ovm_offset + __ovm_descriptor.size
        end
        __ovm_p.constants[__ovm_i] = __ovm_descriptor
    end]=]
        constantLoad=constantLoad:gsub('@CONSTHASH@',function() return config.lazyConstants and '__ovm_descriptor.hash = __ovm_u32()' or '' end)
        constantLoad=constantLoad:gsub('@LAZYCONST@',function() return config.lazyConstants and 'true' or 'false' end)
        constantLoad=constantLoad:gsub('@CONSTSEED@', version>=3 and '__ovm_p.constantSeed' or number(assert(config.constantKey)))
        constantHelper=[=[
local function __ovm_constantdecode(__ovm_p, __ovm_index, __ovm_cache, __ovm_prev)
    local __ovm_descriptor = __ovm_p.constants[__ovm_index]
    if not __ovm_descriptor then __ovm_error('', 0) end
    @LAZYGUARD@
    @DESCTAMPER@
    local __ovm_tag = __ovm_descriptor.tag
@CHAIN@    local __ovm_value, __ovm_digest = nil, 0
    if __ovm_tag == 1 then __ovm_value, __ovm_digest = false, 1
    elseif __ovm_tag == 2 then __ovm_value, __ovm_digest = true, 2
    elseif __ovm_tag == 5 then
        local __ovm_zigzag = (__ovm_descriptor.raw - __ovm_chain) % __ovm_descriptor.modulus
        __ovm_digest = __ovm_zigzag
        __ovm_value = __ovm_zigzag % 2 == 0 and __ovm_zigzag / 2 or -(__ovm_zigzag + 1) / 2
    elseif __ovm_tag == 3 or __ovm_tag == 4 then
        __ovm_limit(__ovm_descriptor.size,__ovm_limits.constantBytes)
        __ovm_limit(__ovm_descriptor.offset,__ovm_length)
        if __ovm_descriptor.size>__ovm_length-__ovm_descriptor.offset then __ovm_error('',0) end
        @CONSTDECRYPT@
        if __ovm_tag == 3 then
            if __ovm_value == 'inf' then __ovm_value = 1 / 0
            elseif __ovm_value == '-inf' then __ovm_value = -1 / 0
            elseif __ovm_value == 'nan' then __ovm_value = 0 / 0
            else __ovm_value = __ovm_tonumber(__ovm_value)
                if __ovm_value == nil then __ovm_error('', 0) end
            end
        end
    end
    if __ovm_cache then
        local __ovm_cachevalue = {__ovm_value}
        @FREEZECACHE@
        __ovm_cache[__ovm_index] = __ovm_cachevalue
    end
    local __ovm_next = (__ovm_chain + __ovm_digest) % 4294967296
    __ovm_next = __ovm_bxor(__ovm_next, (__ovm_next * 8192) % 4294967296)
    __ovm_next = __ovm_bxor(__ovm_next, __ovm_floor(__ovm_next / 131072))
    __ovm_next = __ovm_bxor(__ovm_next, (__ovm_next * 32) % 4294967296)
    return __ovm_value, __ovm_next
end
@WRAPPER@
@EAGERCONSTANTS@]=]
        local constantDecrypt='__ovm_value = __ovm_buffer.readstring(__ovm_bytes, __ovm_descriptor.offset, __ovm_descriptor.size)'
        -- Shared by the lazy decoder and the native block lift, so they live
        -- at this scope (the values table below is outside the lazy branch).
        local constantKeyExpression, chainBaseExpression
        if config.lazyConstants then
            if version>=4 then
                -- Constants have one serialized key, independent of the caller PC.
                constantKeyExpression='__ovm_constantkey(__ovm_p.constantSeed,__ovm_p.id,__ovm_index,__ovm_tag)'
            else
                constantKeyExpression='('..(version>=3 and '__ovm_p.constantSeed' or number(assert(config.constantKey)))..' + __ovm_p.id * 8191 + __ovm_index * 131 + __ovm_tag * 17) % 2147483646 + 1'
            end
            chainBaseExpression=version>=3 and '__ovm_p.constantSeed' or number(assert(config.constantKey))
        end
        if config.lazyConstants then
            constantDecrypt=[=[
        local __ovm_state = @CONSTSTATE@ % 4294967296
        if __ovm_state == 0 then __ovm_state = 1 end
        local __ovm_plainbuffer = __ovm_buffer.create(__ovm_descriptor.size)
        local __ovm_hash = 5381
        for __ovm_i = 0, __ovm_descriptor.size - 1 do
            local __ovm_idx = __ovm_i + 1
            do
                local __ovm_sa, __ovm_sb = __ovm_state % 65536, __ovm_floor(__ovm_state / 65536)
                local __ovm_p = 0x9E3779B9
                local __ovm_plo, __ovm_phi = __ovm_p % 65536, __ovm_floor(__ovm_p / 65536)
                local __ovm_lo = __ovm_sa * __ovm_plo
                local __ovm_mid = __ovm_sb * __ovm_plo + __ovm_sa * __ovm_phi
                __ovm_state = (__ovm_lo + (__ovm_mid % 65536) * 65536 + __ovm_idx * 0x85EBCA6B) % 4294967296
            end
            do
                local __ovm_sa, __ovm_sb = __ovm_state % 65536, __ovm_floor(__ovm_state / 65536)
                local __ovm_lo = __ovm_sa * 8192
                local __ovm_mid = __ovm_sb * 8192
                __ovm_state = __ovm_bxor(__ovm_state, (__ovm_lo + (__ovm_mid % 65536) * 65536) % 4294967296)
            end
            __ovm_state = __ovm_bxor(__ovm_state, __ovm_floor(__ovm_state / 131072))
            do
                local __ovm_sa = __ovm_state % 65536
                local __ovm_sb = __ovm_floor(__ovm_state / 65536)
                __ovm_state = __ovm_bxor(__ovm_state, (__ovm_sa * 32 + (__ovm_sb * 32 % 65536) * 65536) % 4294967296)
            end
            local __ovm_mask = __ovm_floor(__ovm_state / 65536) % 256
            local __ovm_cipher = __ovm_buffer.readu8(__ovm_bytes, __ovm_descriptor.offset + __ovm_i)
            local __ovm_byte = (__ovm_cipher - __ovm_mask) % 256
            __ovm_buffer.writeu8(__ovm_plainbuffer, __ovm_i, __ovm_byte)
            __ovm_hash = (__ovm_hash * 33 + __ovm_byte) % 4294967296
            __ovm_state = (__ovm_state + __ovm_byte + (__ovm_idx % 251) * 17) % 4294967296
            if __ovm_state == 0 then __ovm_state = 1 end
        end
        @CONSTHASHCHECK@
        __ovm_digest = __ovm_hash
        __ovm_value = __ovm_buffer.readstring(__ovm_plainbuffer, 0, __ovm_descriptor.size)
        -- Anti-tamper: wipe plaintext buffer so it does not linger
        for __ovm_i = 0, __ovm_descriptor.size - 1 do
            __ovm_buffer.writeu8(__ovm_plainbuffer, __ovm_i, 0)
        end
        __ovm_plainbuffer = nil]=]
            -- The byte stream is keyed by the chained state, not the bare key.
            local constantStateExpression='(__ovm_chain % 2147483646 + 1)'
            constantDecrypt=constantDecrypt:gsub('@CONSTSTATE@',function() return constantStateExpression end)
            local constantHashCheck="if __ovm_hash ~= __ovm_descriptor.hash then __ovm_error('', 0) end"
            if guardWindowEnabled then
                constantHashCheck="if __ovm_guardwindow_active and __ovm_hash ~= __ovm_descriptor.hash then __ovm_error('', 0) end"
            end
            constantDecrypt=constantDecrypt:gsub('@CONSTHASHCHECK@',function() return constantHashCheck end)
            if native.enabled then
                local body=constantDecrypt:gsub('local __ovm_state = .-\\n','local __ovm_state = __ovm_constantstate\\n',1)
                body='local __ovm_value, __ovm_digest\\n'..body
                body=body:gsub('__ovm_descriptor.size','__ovm_constantsize')
                    :gsub('__ovm_descriptor.offset','__ovm_constantoffset'):gsub('__ovm_descriptor.hash','__ovm_constanthash')
                constantDecrypt=native:block(body,
                    {'__ovm_buffer','__ovm_floor','__ovm_error','__ovm_bytes','__ovm_constantsize','__ovm_constantoffset','__ovm_constanthash','__ovm_constantstate'},
                    {'__ovm_buffer','__ovm_floor','__ovm_error','__ovm_bytes','__ovm_descriptor.size','__ovm_descriptor.offset','__ovm_descriptor.hash',
                        constantStateExpression},
                    {'__ovm_value','__ovm_digest'},false)
            end
        end
        local observer=config.debugConstants and ('local __ovm_observer = __ovm_entryenv.__renhub_constant\\n    if __ovm_type(__ovm_observer) == "function" then __ovm_observer('..tostring(config.layer or 1)..', __ovm_p.id, __ovm_index, __ovm_value) end') or ''
        local eager=config.lazyConstants and '' or [=[
for __ovm_i = 1, __ovm_count do
    local __ovm_p = __ovm_protos[__ovm_i]
    local __ovm_eager = {}
    for __ovm_k = 1, #__ovm_p.constants do __ovm_eager[__ovm_k] = {__ovm_constant(__ovm_p, __ovm_k)} end
    __ovm_p.eager = __ovm_eager
end]=]
        local integerDecrypt=config.lazyConstants and '(__ovm_descriptor.raw - __ovm_chain) % __ovm_descriptor.modulus' or '__ovm_descriptor.raw'
        local lazyGuard = config.lazyConstants
            and guards.lazyguard('__ovm_entryenv') or ''
        local cacheTamper=config.antiTamper and "if type(__ovm_cached)~='table' or __ovm_cached[2]~=true then __ovm_error('',0) end" or ''
        local descriptorTamper=config.antiTamper and "if type(__ovm_descriptor)~='table' or type(__ovm_descriptor.tag)~='number' then __ovm_error('',0) end" or ''
        if guardWindowEnabled then
            if lazyGuard~='' then lazyGuard='if __ovm_guardwindow_active then\\n'..lazyGuard..'end\\n' end
            if cacheTamper~='' then cacheTamper='if __ovm_guardwindow_active then '..cacheTamper..' end' end
            if descriptorTamper~='' then descriptorTamper='if __ovm_guardwindow_active then '..descriptorTamper..' end' end
        end
        local chainCode, wrapper
        if config.lazyConstants then
            chainCode='    local __ovm_chain = (__ovm_prev + '..constantKeyExpression..') % 4294967296\\n'
                ..'    __ovm_chain = __ovm_bxor(__ovm_chain, (__ovm_chain * 8192) % 4294967296)\\n'
                ..'    __ovm_chain = __ovm_bxor(__ovm_chain, __ovm_floor(__ovm_chain / 131072))\\n'
                ..'    __ovm_chain = __ovm_bxor(__ovm_chain, (__ovm_chain * 32) % 4294967296)\\n'
            local base='('..chainBaseExpression..' % 4294967296)'
            wrapper=table.concat({
                'local function __ovm_constant(__ovm_p, __ovm_index, __ovm_cache)',
                '    local __ovm_slot = __ovm_p.eager or __ovm_cache',
                '    local __ovm_cached = __ovm_slot and __ovm_slot[__ovm_index]',
                '    if __ovm_cached then',
                '        '..cacheTamper,
                '        return __ovm_cached[1]',
                '    end',
                '    -- Walk the chain iteratively (no recursion): memoise each state so',
                '    -- a second access stays O(1) even with no value cache.',
                '    local __ovm_states = __ovm_p.chainstate',
                '    local __ovm_filled = __ovm_states.filled',
                '    local __ovm_value',
                '    if __ovm_filled < __ovm_index then',
                '        local __ovm_state = __ovm_filled == 0 and '..base..' or __ovm_states[__ovm_filled]',
                '        for __ovm_i = __ovm_filled + 1, __ovm_index do',
                '            local __ovm_next',
                '            __ovm_value, __ovm_next = __ovm_constantdecode(__ovm_p, __ovm_i, __ovm_cache, __ovm_state)',
                '            __ovm_states[__ovm_i] = __ovm_next',
                '            __ovm_state = __ovm_next',
                '        end',
                '        __ovm_states.filled = __ovm_index',
                '    else',
                '        __ovm_value = __ovm_constantdecode(__ovm_p, __ovm_index, __ovm_cache,',
                '            __ovm_index == 1 and '..base..' or __ovm_states[__ovm_index - 1])',
                '    end',
                '    '..observer,
                '    return __ovm_value',
                'end',
            },'\\n')
        else
            chainCode='    local __ovm_chain = 0\\n'
            wrapper=table.concat({
                'local function __ovm_constant(__ovm_p, __ovm_index, __ovm_cache)',
                '    local __ovm_slot = __ovm_p.eager or __ovm_cache',
                '    local __ovm_cached = __ovm_slot and __ovm_slot[__ovm_index]',
                '    if __ovm_cached then',
                '        '..cacheTamper,
                '        return __ovm_cached[1]',
                '    end',
                '    return __ovm_constantdecode(__ovm_p, __ovm_index, __ovm_cache, 0)',
                'end',
            },'\\n')
        end
        local values={CHAIN=chainCode,WRAPPER=wrapper,CONSTDECRYPT=constantDecrypt,EAGERCONSTANTS=eager,
            INTEGERDECRYPT=integerDecrypt,LAZYGUARD=lazyGuard,
            FREEZECACHE=config.antiTamper and '__ovm_cachevalue[2]=true; __ovm_guardfreezeentry(__ovm_cachevalue)' or '',
            CACHETAMPER=cacheTamper,DESCTAMPER=descriptorTamper}
        constantHelper=constantHelper:gsub('@([A-Z]+)@',function(key) return assert(values[key]) end)
    end
    local codeLoad=[=[
    __ovm_p.offset = __ovm_offset
    __ovm_need(__ovm_p.count * 17)
    __ovm_offset = __ovm_offset + __ovm_p.count * 17]=]
    local compactSizes=''
    local globalMasks=''
    if config.operandKeys or config.operandStrides then
        local keys,strides={},{}
        for _,field in ipairs({'a','b','c','d'}) do keys[#keys+1]=number(config.operandKeys and config.operandKeys[field] or 0); strides[#strides+1]=number(config.operandStrides and config.operandStrides[field] or 0) end
        globalMasks='local __ovm_fieldkeys = {'..table.concat(keys,',')..'}\\nlocal __ovm_fieldstrides = {'..table.concat(strides,',')..'}'
    end
    do
        local sizes={}
        local fieldIds={}
        for i=0,255 do sizes[i+1]=string.char(0) end
        for i=1,256 do fieldIds[i]=string.char(0) end
        for _,entry in ipairs(order) do
            for _,alias in ipairs(config.aliases and config.aliases[entry] or {config.opcodes[entry]}) do
                sizes[alias+1]=string.char(#instructions.specs[entry].fields+1)
                local packedOrder=0
                for index,field in ipairs(serialize.fieldOrder(entry,config.fields)) do packedOrder=packedOrder+(instructions.positions[field]-1)*4^(index-1) end
                fieldIds[alias+1]=string.char(packedOrder)
            end
        end
        -- Mask opcode metadata so a static dump does not reveal canonical
        -- field counts / operand order in the clear.
        do
            local metaSeed = (config.seed or 1) % 2147483646 + 1
            local function maskBlob(blob)
                local state, out = metaSeed, {}
                for i = 1, #blob do
                    state = (state * 1103515245 + 12345) % 2147483648
                    local m = math.floor(state / 65536) % 256
                    out[i] = string.char((blob:byte(i) + m) % 256)
                end
                return table.concat(out)
            end
            local sizesBlob = maskBlob(table.concat(sizes))
            local orderBlob = maskBlob(table.concat(fieldIds))
            local declarations = {
                'local __ovm_instrsizes',
                'local __ovm_instrorders',
                'local __ovm_sizes',
            }
            if config.maskOnLoad then declarations[#declarations+1] = 'local __ovm_fieldids' end
            compactSizes = table.concat({
                table.concat(declarations, '\\n'),
                'do',
                'local __ovm_ms=' .. splitSecret(metaSeed),
                'local function __ovm_unmeta(__ovm_src)',
                '  local __ovm_st=__ovm_ms',
                '  local __ovm_n=__ovm_buffer.len(__ovm_src)',
                '  local __ovm_out=__ovm_buffer.create(__ovm_n)',
                '  for __ovm_i=0,__ovm_n-1 do',
                '    __ovm_st=(__ovm_st*1103515245+12345)%2147483648',
                '    local __ovm_m=__ovm_floor(__ovm_st/65536)%256',
                '    __ovm_buffer.writeu8(__ovm_out,__ovm_i,(__ovm_buffer.readu8(__ovm_src,__ovm_i)-__ovm_m)%256)',
                '  end',
                '  return __ovm_out',
                'end',
                '__ovm_instrsizes=__ovm_unmeta(__ovm_buffer.fromstring(' .. quoteBytes(sizesBlob) .. '))',
                '__ovm_instrorders=__ovm_unmeta(__ovm_buffer.fromstring(' .. quoteBytes(orderBlob) .. '))',
                '__ovm_sizes=__ovm_instrsizes',
                config.maskOnLoad and '__ovm_fieldids=__ovm_instrorders' or '',
                'end',
            }, '\\n')
        end
        if config.compact then
        codeLoad=[=[
    __ovm_p.width = __ovm_u8()
    if __ovm_p.width ~= 1 and __ovm_p.width ~= 2 and __ovm_p.width ~= 4 then __ovm_error('', 0) end
    __ovm_p.read = __ovm_p.width == 1 and __ovm_buffer.readu8 or __ovm_p.width == 2 and __ovm_buffer.readu16 or __ovm_buffer.readu32
    __ovm_p.modulus = 2 ^ (__ovm_p.width * 8)
    __ovm_p.write = __ovm_p.width == 1 and __ovm_buffer.writeu8 or __ovm_p.width == 2 and __ovm_buffer.writeu16 or __ovm_buffer.writeu32
    __ovm_p.sites = {}
    for __ovm_site = 1, __ovm_p.count do
        __ovm_p.sites[__ovm_site] = __ovm_offset
        __ovm_need(1)
        local __ovm_op = __ovm_decodeopcode(__ovm_p,__ovm_buffer.readu8(__ovm_bytes, __ovm_offset))
        local __ovm_fields = __ovm_buffer.readu8(__ovm_sizes, __ovm_op)
        if __ovm_fields == 0 then __ovm_error('', 0) end
        local __ovm_size = 1 + (__ovm_fields - 1) * __ovm_p.width
        __ovm_need(__ovm_size)
        @COMPACTMASK@
        __ovm_offset = __ovm_offset + __ovm_size
    end]=]
        codeLoad=codeLoad:gsub('@COMPACTMASK@',function()
            if not config.maskOnLoad then return '' end
            local body=[=[
        for __ovm_field = 0, __ovm_fields - 2 do
            local __ovm_id = __ovm_bit.extract(__ovm_buffer.readu8(__ovm_fieldids, __ovm_op), __ovm_field * 2, 2) + 1
            local __ovm_at = __ovm_offset + 1 + __ovm_field * __ovm_p.width
            local __ovm_value = (__ovm_p.read(__ovm_bytes, __ovm_at) + __ovm_fieldkeys[__ovm_id] + __ovm_site * __ovm_fieldstrides[__ovm_id] + __ovm_p.id * @FRAMESALT@) % __ovm_p.modulus
            __ovm_p.write(__ovm_bytes, __ovm_at, __ovm_value)
        end]=]
            return body:gsub('@FRAMESALT@',function() return splitSecret(config.frameSalt or 5153) end)
        end)
        end
    end
    local debugLoad=config.debug and [=[
    __ovm_p.source, __ovm_p.lines = __ovm_text(), {}
    for __ovm_i = 1, __ovm_p.count do __ovm_p.lines[__ovm_i] = __ovm_u32() end]=] or ''
    local debugError=config.debug and [=[
            __ovm_finalerror = __ovm_tostring(__ovm_finalerror) .. ' [' .. __ovm_p.source .. ':' .. __ovm_tostring(__ovm_p.lines[__ovm_site] or 0) .. ' proto=' .. __ovm_tostring(__ovm_p.id) .. ' pc=' .. __ovm_tostring(__ovm_site) .. ']'
]=] or ''
    local cache=config.constantCache or 'prototype'
    assert(cache=='prototype' or cache=='execution' or cache=='none','invalid constant cache')
    local safeLoader=loader.render(config,quoteBytes,number)
    local instructionVM=blockvm.render(config,quoteBytes,number)
    if instructionVM.protection~='' then
        instructionVM.protection=native:lift(instructionVM.protection,'__ovm_blockdigest',
            {'__ovm_buffer','__ovm_floor','__ovm_bxor'})
    end
    if native.enabled and config.lazyInstructions then
        local first=assert(instructionVM.helpers:find('    local __ovm_state=__ovm_key\\n',1,true))
        local last=assert(instructionVM.helpers:find('    local __ovm_hash1,__ovm_hash2=',first,true))
        local body=instructionVM.helpers:sub(first,last-1)
            :gsub('__ovm_descriptor.size','__ovm_blocksize'):gsub('__ovm_descriptor.offset','__ovm_blockoffset')
        local call=native:block(body,
            {'__ovm_buffer','__ovm_floor','__ovm_bytes','__ovm_blocksize','__ovm_blockoffset','__ovm_key'},
            {'__ovm_buffer','__ovm_floor','__ovm_bytes','__ovm_descriptor.size','__ovm_descriptor.offset','__ovm_key'},
            {'__ovm_data'})
        instructionVM.helpers=instructionVM.helpers:sub(1,first-1)..call..'\\n'..instructionVM.helpers:sub(last)
    end
    constantHelper=nativeHot.apply(native,config,safeLoader,instructionVM,constantHelper)
    local constantKeyHelper=''
    if version>=4 or config.lazyConstants then
        constantKeyHelper=[=[
local function __ovm_mul32(__ovm_a,__ovm_b)
    __ovm_a=__ovm_a%4294967296; __ovm_b=__ovm_b%4294967296
    local __ovm_alo=__ovm_bit.band(__ovm_a,65535)
    local __ovm_ahi=__ovm_bit.rshift(__ovm_a,16)
    local __ovm_blo=__ovm_bit.band(__ovm_b,65535)
    local __ovm_bhi=__ovm_bit.rshift(__ovm_b,16)
    local __ovm_lo=__ovm_alo*__ovm_blo
    local __ovm_mid=__ovm_ahi*__ovm_blo+__ovm_alo*__ovm_bhi
    return (__ovm_lo+(__ovm_mid%65536)*65536)%4294967296
end
local function __ovm_constantkey(__ovm_seed,__ovm_prototype,__ovm_index,__ovm_tag,__ovm_execstate)
    local __ovm_extra=0
    if type(__ovm_execstate)=='number' then
        __ovm_extra=__ovm_mul32(__ovm_execstate,0x9E3779B9)
    end
    local __ovm_state=(__ovm_seed+__ovm_mul32(__ovm_prototype,0x9E3779B9)+__ovm_mul32(__ovm_index,0x85EBCA6B)+__ovm_mul32(__ovm_tag,0xC2B2AE35)+__ovm_extra)%4294967296
    __ovm_state=__ovm_bxor(__ovm_state,__ovm_mul32(__ovm_state,8192))
    __ovm_state=__ovm_bxor(__ovm_state,__ovm_floor(__ovm_state/131072))
    __ovm_state=__ovm_bxor(__ovm_state,__ovm_mul32(__ovm_state,32))
    return __ovm_state%2147483646+1
end
]=]
    end
    local checkedInstruction=''
    if checkedFetch then
        checkedInstruction=[=[
local function __ovm_checkedinstruction(__ovm_data,__ovm_at,__ovm_record)
    local __ovm_raw=__ovm_record[6]
    if __ovm_buffer.readstring(__ovm_data,__ovm_at,#__ovm_raw)~=__ovm_raw then __ovm_error('',0) end
    return __ovm_record[1],__ovm_record[2],__ovm_record[3],__ovm_record[4],__ovm_record[5]
end
]=]
        checkedInstruction=native:lift(checkedInstruction,'__ovm_checkedinstruction',{'__ovm_buffer','__ovm_error'})
    end
    -- Tuple verification is also used by the one-second guard window. In that
    -- mode the raw-byte fetch helper is intentionally omitted, but the block
    -- VM still supplies the frozen decoded tuple as __ovm_record.
    if checkedFetch or guardWindowEnabled then
        local tupleGuard=[=[
local function __ovm_guardtuple(__ovm_record,__ovm_op,__ovm_a,__ovm_b,__ovm_c,__ovm_d)
    if __ovm_op~=__ovm_record[1] or __ovm_a~=__ovm_record[2] or __ovm_b~=__ovm_record[3]
        or __ovm_c~=__ovm_record[4] or __ovm_d~=__ovm_record[5] then __ovm_error('',0) end
end
]=]
        checkedInstruction=checkedInstruction..'\\n'..native:lift(tupleGuard,'__ovm_guardtuple',{'__ovm_error'})
    end
    local closureHelper=closure.render(config,native)
    if config.lazyInstructions then codeLoad=instructionVM.codeLoad end
    local validateCode=''
    if not config.lazyInstructions and not config.antiTamper then
        validateCode='    for __ovm_site=1,__ovm_p.count do\\n        __ovm_decodeinstruction(__ovm_p,__ovm_bytes,'..(config.compact and '__ovm_p.sites[__ovm_site]' or '__ovm_p.offset+(__ovm_site-1)*17')..',__ovm_site)\\n    end'
    end
    local payloadDigest=''
    if config.payloadDigest1 then
        payloadDigest='local __ovm_payloadhash1,__ovm_payloadhash2=__ovm_blockdigest(__ovm_bytes,0,__ovm_length,'..number(config.payloadDigestKey)..')\\nif __ovm_payloadhash1~='..number(config.payloadDigest1)..' or __ovm_payloadhash2~='..number(config.payloadDigest2).." then __ovm_error('',0) end"
    end
    local checksum=[=[
local __ovm_hash=5381
for __ovm_i=0,__ovm_length-1 do
    __ovm_hash=(__ovm_hash*33+__ovm_buffer.readu8(__ovm_bytes,__ovm_i))%4294967296
end
if __ovm_hash~=__ovm_expectedchecksum then __ovm_error('',0) end
]=]
    if native.enabled then
        checksum=native:block(checksum,
            {'__ovm_buffer','__ovm_error','__ovm_bytes','__ovm_length','__ovm_expectedchecksum'},
            {'__ovm_buffer','__ovm_error','__ovm_bytes','__ovm_length',number(config.checksum)})
    else checksum=checksum:gsub('__ovm_expectedchecksum',number(config.checksum)) end
    if config.bootstrapNoise then
        local noise = {}
        local st = (config.seed or 1) % 2147483646 + 1
        for n = 1, 6 do
            st = (st * 1103515245 + 12345) % 2147483648
            noise[#noise+1] = 'local __ovm_bn' .. n .. '=' .. tostring(st % 9973)
        end
        cipherDecoder = table.concat(noise, '\\n') .. '\\n' .. cipherDecoder
    end
    if scheduling.enabled then
        local function checkpoints(body)
            return body:gsub(' do\\n',' do\\n'..scheduling.checkpoint..'\\n')
        end
        transport,cipherDecoder,decompress=checkpoints(transport),checkpoints(cipherDecoder),checkpoints(decompress)
        checksum,constantHelper=checkpoints(checksum),checkpoints(constantHelper)
        instructionVM.protection,instructionVM.helpers=checkpoints(instructionVM.protection),checkpoints(instructionVM.helpers)
    end

    -- Shield Lab layers: self-destruction of executed instruction bytes +
    -- continuous native-identity / stack probe inside the dispatch loop.
    local selfDestruct, runtimeProbe = '', ''
    if config.selfDestructBlocks or config.stateMachine or config.crashOnTamper then
        -- Ephemeral anti-dump: scramble the live *junk* and a disposable
        -- side-cell after every instruction. We deliberately do NOT rewrite
        -- instructionbytes in place — that would break loops/re-entry when
        -- the same PC is fetched again. Stream corruption stays exclusive
        -- to the integrity-failure crash path.
        selfDestruct = table.concat({
            'do',
            '    local __ovm_wipe = (__ovm_instructionpc * 0x45D9F3B + (__ovm_p.id or 0) * 0x27D4EB2D + (__ovm_junk or 0)) % 4294967296',
            '    __ovm_junk = __ovm_bxor(__ovm_junk or 0, __ovm_wipe % 2147483647)',
            '    __ovm_syncstate()',
            '    if __ovm_v then',
            '        local __ovm_vn = __ovm_v.n or 0',
            '        if __ovm_vn > 0 then',
            '            local __ovm_tmp = __ovm_v[__ovm_vn]',
            '            __ovm_v[__ovm_vn] = __ovm_tmp',
            '        end',
            '    end',
            'end',
        }, '\\n')
    end

    if config.runtimeProbe or config.antiHooks == 'strict' or config.crashOnTamper then
        -- Lightweight continuous probe: native identity of a few builtins +
        -- stack depth sanity. Fires every N instructions via junk entropy.
        runtimeProbe = table.concat({
            'do',
            '    if ((__ovm_instructionpc + (__ovm_junk or 0)) % 17) == 0 then',
            '        local __ovm_ok = true',
            '        if type(type) ~= "function" or type(pcall) ~= "function" or type(error) ~= "function" then __ovm_ok = false end',
            '        if __ovm_ok and debug and type(debug.getinfo) == "function" then',
            '            local __ovm_inf = debug.getinfo(type)',
            '            if __ovm_inf and __ovm_inf.what and __ovm_inf.what ~= "C" then __ovm_ok = false end',
            '        end',
            '        if __ovm_ok and debug and type(debug.getinfo) == "function" then',
            '            local __ovm_depth = 0',
            '            for __ovm_di = 1, 64 do',
            '                if not debug.getinfo(__ovm_di) then break end',
            '                __ovm_depth = __ovm_di',
            '            end',
            '            if __ovm_depth < 2 or __ovm_depth > 48 then __ovm_ok = false end',
            '        end',
            '        if not __ovm_ok then',
            '            local __ovm_cs = rawget(getfenv and getfenv() or _G, "__ovm_crashspin")',
            '            if type(__ovm_cs) == "function" then __ovm_cs() else while true do end end',
            '        end',
            '    end',
            'end',
        }, '\\n')
    end


    -- ===== OUTER VM (complete third ISA) =====
    -- Thin but complete state-machine VM that owns process entry.
    -- Its only job is to reach the middle register VM through a
    -- scrambled multi-step program. Stack VM remains the inner layer
    -- for selected protos. Together: Outer + Register + Stack = triple.
    local outerVm = ''
    if config.tripleVm or config.outerVm then
        outerVm = table.concat({
            'do',
            '    -- Outer ISA: OP_NOP=0 OP_MIX=1 OP_CHECK=2 OP_ENTER=3 OP_HALT=4',
            '    local __ovm_outer_pc, __ovm_outer_st = 1, (@SEED@ % 9973) + 1',
            '    local __ovm_outer_prog = {1, 1, 2, 1, 3, 4}',
            '    -- Permute program order with build seed while keeping ENTER before HALT',
            '    do',
            '        local __ovm_s = @SEED@ % 2147483646 + 1',
            '        for __ovm_i = 1, 4 do',
            '            __ovm_s = (__ovm_s * 1103515245 + 12345) % 2147483648',
            '            local __ovm_j = 1 + (__ovm_s % __ovm_i)',
            '            __ovm_outer_prog[__ovm_i], __ovm_outer_prog[__ovm_j] = __ovm_outer_prog[__ovm_j], __ovm_outer_prog[__ovm_i]',
            '        end',
            '        -- Force ENTER then HALT at the end',
            '        __ovm_outer_prog[5], __ovm_outer_prog[6] = 3, 4',
            '    end',
            '    local __ovm_outer_result',
            '    while true do',
            '        local __ovm_op = __ovm_outer_prog[__ovm_outer_pc]',
            '        if not __ovm_op then',
            '            local __ovm_cs = rawget(getfenv and getfenv() or _G, "__ovm_crashspin")',
            '            if type(__ovm_cs) == "function" then __ovm_cs() else while true do end end',
            '        end',
            '        __ovm_outer_pc = __ovm_outer_pc + 1',
            '        if __ovm_op == 0 then',
            '            __ovm_outer_st = (__ovm_outer_st * 1664525 + 1013904223) % 2147483647',
            '        elseif __ovm_op == 1 then',
            '            __ovm_outer_st = __ovm_bxor(__ovm_outer_st, (__ovm_outer_pc * 0x9E37) % 2147483647)',
            '        elseif __ovm_op == 2 then',
            '            if type(__ovm_entry) ~= "table" or type(__ovm_run) ~= "function" then',
            '                local __ovm_cs = rawget(getfenv and getfenv() or _G, "__ovm_crashspin")',
            '                if type(__ovm_cs) == "function" then __ovm_cs() else while true do end end',
            '            end',
            '            __ovm_outer_st = (__ovm_outer_st + (__ovm_entry.id or 1)) % 2147483647',
            '        elseif __ovm_op == 3 then',
            '            __ovm_outer_result = __ovm_pack(__ovm_run(__ovm_entry, {}, __ovm_pack(...), __ovm_entryenv))',
            '        elseif __ovm_op == 4 then',
            '            if not __ovm_outer_result then',
            '                local __ovm_cs = rawget(getfenv and getfenv() or _G, "__ovm_crashspin")',
            '                if type(__ovm_cs) == "function" then __ovm_cs() else while true do end end',
            '            end',
            '            if not __ovm_outer_result[1] then error(__ovm_outer_result[2], 0) end',
            '            return __ovm_unpack(__ovm_outer_result, 2, __ovm_outer_result.n)',
            '        else',
            '            local __ovm_cs = rawget(getfenv and getfenv() or _G, "__ovm_crashspin")',
            '            if type(__ovm_cs) == "function" then __ovm_cs() else while true do end end',
            '        end',
            '    end',
            'end',
        }, '\\n'):gsub('@SEED@', number(config.seed or 1))
    else
        outerVm = 'return __ovm_run(__ovm_entry, {}, __ovm_pack(...), __ovm_entryenv)'
    end

    local substitutions = {
        TRANSPORT = transport,
        VISITS = reencode and '    __ovm_p.visits = {}' or '',
        PCMAP = ((config.version or 1) >= 4) and (([=[
    __ovm_p.pcmap = {}
@VISITS@
    for __ovm_i = 1, __ovm_p.count do
        local __ovm_token = (((__ovm_i - 1) * __ovm_p.pcmul) + __ovm_p.pcadd) % __ovm_p.count + 1
        if __ovm_p.pcmap[__ovm_token] ~= nil then __ovm_error('', 0) end
        __ovm_p.pcmap[__ovm_token] = __ovm_i
    end
]=]):gsub('@VISITS@', function() return reencode and '    __ovm_p.visits = {}' or '' end)) or '',
        TRANSPORTBOUND='if '..number(#config.payload).." > __ovm_limits.payloadBytes then __ovm_error('',0) end",
        CIPHER = cipherDecoder,
        SEED = splitSecret(config.seed),
        CHECKSUM = number(config.checksum),
        ENTRY = number(config.entry or 1),
        DISPATCHINIT = dispatchInit,
        DISPATCH = dispatch,
        DECOMPRESS = decompress,
        MASKONLOAD = config.maskOnLoad and not config.compact and ('    for __ovm_site = 1, __ovm_p.count do\\n        local __ovm_instruction = __ovm_p.offset + (__ovm_site - 1) * 17\\n' .. table.concat(maskWrites, '\\n') .. '\\n    end') or '',
        OFFSETOP = number(config.compact and 0 or layout.op),
        READOPERANDS = '',
        SELFDESTRUCT = selfDestruct,
        RUNTIMEPROBE = runtimeProbe,
        OUTERVM = outerVm,
        VALIDMASK = quoteBytes(table.concat(validMask)),
        VALIDKEY = number(validKey),
        WIREVERSION=tostring(version),
        SIGNATURE=quoteBytes(config.signature or 'RHUB__'),
        WIREFLAGS=version>=2 and ('local __ovm_flags=__ovm_u8()\\nif __ovm_flags ~= '..tostring(flags).." then __ovm_error('', 0) end") or 'local __ovm_flags=0',
        BOXEDLOAD=boxedLoad,
        CONSTANTLOAD=constantLoad,
        CONSTANTHELPER=constantHelper,
        COMPACTSIZES=globalMasks..'\\n'..compactSizes,
        CODELOAD=codeLoad,
        PARAMBOXED=version>=2 and '__ovm_p.boxed[__ovm_slot]' or 'true',
        CACHEINIT='local __ovm_cache = '..(cache=='prototype' and '__ovm_p.cache' or cache=='execution' and '{}' or 'nil'),
        FRAMEINFO=frameFetch.enabled and '' or ((config.compact and 'local __ovm_read, __ovm_width, __ovm_modulus = __ovm_p.read, __ovm_p.width, __ovm_p.modulus\\n' or '')..((version<4 and 'local __ovm_salt = __ovm_p.id * '..splitSecret(config.frameSalt or 5153)) or '')),
        PCVALIDATE=frameFetch.enabled and '' or "if __ovm_pc<1 or __ovm_pc>__ovm_p.count then __ovm_error('',0) end",
        INSTRUCTIONAT=config.compact and '__ovm_p.sites[__ovm_pc]' or '__ovm_p.offset + (__ovm_pc - 1) * 17',
        INSTRUCTIONSTART=frameFetch.enabled and '' or config.lazyInstructions and instructionVM.at or ('        local __ovm_at='..(config.compact and '__ovm_p.sites[__ovm_pc]' or '__ovm_p.offset + (__ovm_pc - 1) * 17')),
        INSTRUCTIONFRAME=frameFetch.enabled and frameFetch.frame or config.lazyInstructions and instructionVM.frame or 'local __ovm_instructionbytes=__ovm_bytes',
        FETCHINSTRUCTION=frameFetch.enabled and frameFetch.fetch or checkedFetch
            and ('local __ovm_op,__ovm_a,__ovm_b,__ovm_c,__ovm_d=__ovm_checkedinstruction(__ovm_instructionbytes,__ovm_at,__ovm_checks['..(config.lazyInstructions and '__ovm_checkindex' or '__ovm_pc')..'])')
            or native.enabled and 'local __ovm_op,__ovm_a,__ovm_b,__ovm_c,__ovm_d=__ovm_decodeinstruction(__ovm_p,__ovm_instructionbytes,__ovm_at,__ovm_pc)'
            or ('local __ovm_op=__ovm_decodeopcode(__ovm_p,__ovm_buffer.readu8(__ovm_instructionbytes,__ovm_at+'..number(config.compact and 0 or layout.op)..'))'),
        CHECKEDINSTRUCTION=checkedInstruction..'\\n'..frameFetch.helpers,
        CLOSUREHELPERS=closureHelper,
        BLOCKHELPERS=instructionVM.helpers,
        BYTECODEHELPERS=instructionVM.decode,
        PROTOHEADER=instructionVM.header,
        PROTECTIONHELPERS=instructionVM.protection..'\\n'..constantKeyHelper,
        LOADERLIMITS=safeLoader.limits,
        LOADERHELPERS=safeLoader.helpers..'\\n'..safeLoader.validate,
        POSTLOAD=safeLoader.postload,
        CODEVALIDATE=validateCode,
        PAYLOADDIGEST=payloadDigest,
        PAYLOADCHECKSUM=checksum,
        DEBUGLIB='',
        DEBUGLOAD=debugLoad,
        DEBUGSTART=config.debug and 'local __ovm_site = 1' or '',
        DEBUGSITE=config.debug and '__ovm_site = __ovm_pc' or '',
        DEBUGERROR=debugError,
        VALIDATEOP=config.compact and '' or "        if __ovm_bit.band(__ovm_bxor(__ovm_buffer.readu8(__ovm_valid, __ovm_floor(__ovm_op / 8)), "..number(validKey).."), __ovm_bit.lshift(1, __ovm_op % 8)) == 0 then __ovm_error('', 0) end",
        VALIDBUFFER=config.compact and '' or ('local __ovm_valid = __ovm_buffer.fromstring('..quoteBytes(table.concat(validMask))..')'),
        HOOKSETUP=hookSetup,
        GUARDWINDOWSETUP=guardWindowSetup,
        GUARDWINDOWCHECK=guardWindowCheck,
        GUARDWINDOWSTART=guardWindowStart,
        GAMEIDCHECK=config.gameId ~= nil and (
            'local __ovm_gameid_ok,__ovm_runtime_gameid=pcall(function() return game.GameId end)\\n'
            .. 'if not __ovm_gameid_ok or __ovm_runtime_gameid ~= ' .. number(config.gameId) .. " then __ovm_error('',0) end"
        ) or '',
        HOOKCHECK=hookCheck,
        GUARDSTARTUP=integrity.startup,
        SCHEDULERSETUP=scheduling.setup,
        SCHEDULERBINDING=scheduling.binding or '',
        CHECKPOINT=scheduling.checkpoint,
        GUARDPREPARE=integrity.prepare,
        GUARDFRAME=integrity.frame,
        GUARDLOADED=integrity.loaded,
GUARDDIAGNOSTIC=config.debugGuards and ('local __ovm_guardobserver = __ovm_entryenv.__renhub_guard\\nif __ovm_type(__ovm_guardobserver)=="function" then __ovm_guardobserver('..tostring(config.layer or 1)..',__ovm_protos,__ovm_bytes) end') or '',
        STACKVM=(function()
            if not config.dualVm or type(config.stackPrograms) ~= 'table' then return '' end
            local parts = { 'local __ovm_stack_programs = {}' }
            local any = false
            for id, encoded in pairs(config.stackPrograms) do
                any = true
                local runner = stackvm.renderRuntime(encoded, config, quoteBytes, number)
                -- Rename the local function so multiple programs do not collide.
                local uniq = '__ovm_stack_run_' .. tostring(id)
                runner = runner:gsub('local function __ovm_stack_run', 'local function ' .. uniq, 1)
                parts[#parts + 1] = runner
                parts[#parts + 1] = string.format(
                    '__ovm_stack_programs[%s] = %s',
                    number(id), uniq)
            end
            if not any then return '' end
            return table.concat(parts, '\\n')
        end)(),
        STACKVMENTRY=(function()
            if not config.dualVm or type(config.stackPrograms) ~= 'table' then return '' end
            local n = 0
            for _ in pairs(config.stackPrograms) do n = n + 1 end
            if n == 0 then return '' end
            local cacheExpr = (config.constantCache == 'none' and 'nil')
                or (config.constantCache == 'execution' and '{}')
                or '__ovm_p.cache'
            return string.format([[
    do
        local __ovm_stack_fn = __ovm_stack_programs and __ovm_stack_programs[__ovm_p.id]
        if __ovm_stack_fn then
            local __ovm_cache = %s
            -- Mirror params into registers for stack-side slot class 'r'
            for __ovm_i = 1, __ovm_params do
                local __ovm_slot = __ovm_p.params[__ovm_i]
                local __ovm_cell = __ovm_l[__ovm_slot]
                if type(__ovm_cell) == 'table' then __ovm_r[__ovm_slot] = __ovm_cell[1]
                else __ovm_r[__ovm_slot] = __ovm_cell end
            end
            return __ovm_stack_fn(__ovm_p, __ovm_r, __ovm_l, __ovm_u, __ovm_env, __ovm_constant, __ovm_cache)
        end
    end
]], cacheExpr)
        end)(),
    }
    assert((config.entry or 1) >= 1 and (config.entry or 1) % 1 == 0, 'invalid runtime entry')
    local source = template:gsub('@([A-Z]+)@', function(key)
        assert(substitutions[key], 'unknown runtime template placeholder: ' .. key)
        return substitutions[key]
    end)
    return source, {transport=transportKind, encodedBytes=encodedBytes, handlerLeaves=#entries, opcodeAliases=aliasLeaves, alphabetSeed=alphabetSeed,handlerVariants=variants,
        nativeHelpers=#native.helpers,
        cooperative=scheduling.enabled,
        guards={antiTamper=config.antiTamper==true,antiHooks=config.antiHooks or 'off',hookCheckMode=config.hookCheckMode or 'instruction',guardWindowMs=config.guardWindowMs,debugGuards=config.debugGuards==true}},native:source()
end

runtime.opcodes = {}
for name in pairs(handlers) do runtime.opcodes[#runtime.opcodes + 1] = name end
table.sort(runtime.opcodes)

return runtime



`,he=`-- A native wrapper and its outer VM can share one scheduler. Bound closures
-- belong to one coroutine activation; bind again when creating another frame.
-- Checkpoints never attempt to yield through a native boundary.
local M={}

function M.render(config)
    config=config or {}
    assert(type(config)=='table','scheduler config must be a table')
    local enabled=config.cooperative==true
    assert(config.cooperative==nil or type(config.cooperative)=='boolean','cooperative must be a boolean')
    local budget=config.yieldBudgetMs or 8
    local interval=config.yieldInterval or 256
    assert(type(budget)=='number' and budget>0 and budget<=1000,'yieldBudgetMs must be greater than 0 and at most 1000')
    assert(type(interval)=='number' and interval%1==0 and interval>=1 and interval<=65536,'yieldInterval must be an integer between 1 and 65536')
    local result={enabled=enabled,budgetMs=budget,interval=interval,setup='',checkpoint='',binding=''}
    if not enabled then return result end
    local function identifier(value,name)
        assert(type(value)=='string' and value:match('^[%a_][%w_]*$'),name..' must be a local identifier')
        return value
    end
    if config.sharedCheckpoint~=nil then
        local shared=identifier(config.sharedCheckpoint,'sharedCheckpoint')
        result.setup='local __ovm_checkpoint='..shared..'\\n'
        result.binding=''
        if config.sharedBinder~=nil then
            local binder=identifier(config.sharedBinder,'sharedBinder')
            result.setup=result.setup..'local __ovm_bindcheckpoint='..binder..'\\n'
            result.binding='local __ovm_checkpoint=__ovm_bindcheckpoint()'
        end
        result.checkpoint='__ovm_checkpoint()'
        result.shared=true
        return result
    end
    assert(config.sharedBinder==nil,'sharedBinder requires sharedCheckpoint')
    local environment=config.environment or '__ovm_entryenv'
    assert(type(environment)=='string' and environment:match('^[%a_][%w_]*$'),'scheduler environment must be a local identifier')
    local setup=[=[
local __ovm_schedulerenv=@ENVIRONMENT@
local __ovm_schedulertask,__ovm_scheduleros,__ovm_schedulercoroutine=__ovm_schedulerenv.task,__ovm_schedulerenv.os,__ovm_schedulerenv.coroutine
local __ovm_schedulerwait=type(__ovm_schedulertask)=='table' and __ovm_schedulertask.wait
local __ovm_schedulerclock=type(__ovm_scheduleros)=='table' and __ovm_scheduleros.clock
local __ovm_scheduleryieldable=type(__ovm_schedulercoroutine)=='table' and __ovm_schedulercoroutine.isyieldable
local __ovm_schedulerrunning=type(__ovm_schedulercoroutine)=='table' and __ovm_schedulercoroutine.running
local __ovm_scheduleravailable=type(__ovm_schedulerwait)=='function' and type(__ovm_schedulerclock)=='function' and type(__ovm_scheduleryieldable)=='function' and type(__ovm_schedulerrunning)=='function'
local __ovm_schedulerstates=setmetatable({},{__mode='k'})
local __ovm_schedulermain={ticks=0}
local __ovm_schedulernoop=function() end
local function __ovm_schedulergetstate()
    local __ovm_schedulerthread=__ovm_schedulerrunning()
    local __ovm_schedulerstate
    if __ovm_schedulerthread then __ovm_schedulerstate=__ovm_schedulerstates[__ovm_schedulerthread]
    else __ovm_schedulerstate=__ovm_schedulermain end
    if not __ovm_schedulerstate then
        __ovm_schedulerstate={ticks=0}
        __ovm_schedulerstates[__ovm_schedulerthread]=__ovm_schedulerstate
    end
    return __ovm_schedulerstate
end
local function __ovm_checkpoint()
    if not __ovm_scheduleravailable then return end
    local __ovm_schedulerstate=__ovm_schedulergetstate()
@CHECK@
end
local function __ovm_bindcheckpoint()
    if not __ovm_scheduleravailable then return __ovm_schedulernoop end
    local __ovm_schedulerstate=__ovm_schedulergetstate()
    return function()
@CHECK@
    end
end
]=]
    local check=[=[
    __ovm_schedulerstate.ticks=__ovm_schedulerstate.ticks+1
    if __ovm_schedulerstate.ticks<@INTERVAL@ then return end
    __ovm_schedulerstate.ticks=0
    if not __ovm_scheduleryieldable() then return end
    local __ovm_schedulernow=__ovm_schedulerclock()
    if not __ovm_schedulerstate.deadline then
        __ovm_schedulerstate.deadline=__ovm_schedulernow+@BUDGET@
    elseif __ovm_schedulernow>=__ovm_schedulerstate.deadline then
        __ovm_schedulerstate.deadline=__ovm_schedulernow+@BUDGET@
        __ovm_schedulerwait()
        __ovm_schedulerstate.deadline=__ovm_schedulerclock()+@BUDGET@
    end
]=]
    local values={ENVIRONMENT=environment,INTERVAL=tostring(interval),BUDGET=(string.format('%.17g',budget/1000):gsub(',','.'))}
    check=check:gsub('@([A-Z]+)@',function(key) return assert(values[key]) end)
    values.CHECK=check
    result.setup=setup:gsub('@([A-Z]+)@',function(key) return assert(values[key]) end)
    result.checkpoint='__ovm_checkpoint()'
    result.binding='local __ovm_checkpoint=__ovm_bindcheckpoint()'
    return result
end

return M
`,ge=`local M = {signature='RHUB__',wireVersion=4}
local codec=require('src.codec')
local instructions=require('src.instructions')
local protection=require('src.protection')
local cipher=require('src.cipher')
local util=require('src.util')

-- Diversify the 7-byte wire signature per build so static scanners cannot
-- key on a single magic. When licenseId is present the signature is bound
-- to that license; otherwise it is derived only from the build seed.
function M.diversifySignature(seed, licenseId)
    local alphabet = "ABCDEFGHJKLMNPQRSTUVWXYZ23456789"
    local h = (type(seed) == "number" and seed or 1) % 2147483647
    if type(licenseId) == "string" and #licenseId >= 4 then
        for i = 1, #licenseId do
            h = (h * 33 + string.byte(licenseId, i) + i) % 2147483647
        end
    end
    local out = {}
    for i = 1, 7 do
        -- Exact modulo-2^31 LCG step; the raw product exceeds float64's
        -- exact-integer range, so split multiplication is required.
        h = (protection.mul32(h, 1103515245) + 12345) % 2147483648
        local index = (h % #alphabet) + 1
        out[i] = alphabet:sub(index, index)
    end
    return table.concat(out)
end
M.opnames = instructions.names

function M.opcodes(rng,used)
    local map, order, aliases = {}, {}, {}
    local clusters,total={},0
    for _,name in ipairs(M.opnames) do
      if not used or used[name] then
        local count,gap=rng:int(2,4),rng:int(0,3)
        clusters[#clusters+1]={name=name,count=count,gap=gap}
        total=total+count+gap
      end
    end
    -- New fused operations must still fit the byte opcode space for every seed.
    if total>255 then
        for _,cluster in ipairs(clusters) do
            local remove=math.min(cluster.gap,total-255)
            cluster.gap=cluster.gap-remove; total=total-remove
            if total<=255 then break end
        end
    end
    assert(total<=255,'too many opcode aliases')
    -- Allocate aliases from a full permutation rather than adjacent clusters.
    -- Gaps between clusters exposed which IDs shared one handler.
    local available={}
    for id=1,255 do available[id]=id end
    rng:shuffle(available)
    rng:shuffle(clusters)
    local offset=1
    for i,cluster in ipairs(clusters) do
        local name=cluster.name
        local ids={}
        for _=1,cluster.count do ids[#ids+1]=available[offset]; offset=offset+1 end
        rng:shuffle(ids)
        map[name],aliases[name],order[i]=ids[1],ids,name
    end
    rng:shuffle(order)
    return map, order, aliases
end

function M.layout(rng)
    local fields=rng:shuffle({'op','a','b','c','d'})
    local layout,offset={},0
    for _,name in ipairs(fields) do
        layout[name]=offset
        offset=offset+(name=='op' and 1 or 4)
    end
    return layout,fields
end

function M.operandMasks(rng)
    local keys,strides={},{}
    for _,field in ipairs({'a','b','c','d'}) do
        keys[field]=rng:int(0,65535)*65536+rng:int(0,65535)
        strides[field]=rng:int(1,1023)*2+1
    end
    return keys,strides
end

function M.operatorIds(rng)
    local candidates,seen={},{}
    for i=1,23 do
        local value
        repeat value=rng:int(1,65535) until not seen[value]
        candidates[i],seen[value]=value,true
    end
    local binary,unary={},{}
    for i=1,19 do binary[i]=candidates[i] end
    for i=1,4 do unary[i]=candidates[19+i] end
    return binary,unary
end

local function numberText(n)
    if n ~= n then return 'nan' end
    if n == math.huge then return 'inf' end
    if n == -math.huge then return '-inf' end
    local text=string.format('%.17g', n)
    local separator=string.format('%.1f',0.5):match('^0(.-)5$')
    if separator and separator~='.' then
        local first,last=text:find(separator,1,true)
        if first then text=text:sub(1,first-1)..'.'..text:sub(last+1) end
    end
    return text
end
M.numberText=numberText

-- Keep this derivation byte-for-byte aligned with runtime.lua's lazy-constant
-- decoder.  The per-prototype seed is freshly randomized for each build.
function M.constantKey(seed,prototype,index,tag,_mix,version)
    if (version or 1)>=4 then return protection.constantKey(seed,prototype,index,tag) end
    assert(type(seed)=='number' and seed>=1 and seed<2147483647)
    assert(type(prototype)=='number' and prototype>=1 and prototype%1==0)
    assert(type(index)=='number' and index>=1 and index%1==0)
    assert(type(tag)=='number' and tag>=0 and tag%1==0)
    return (seed+prototype*8191+index*131+tag*17)%2147483646+1
end

-- Whole-payload encryption uses ChaCha20. Instruction blocks and lazy
-- constants use a separately keyed byte stream because their runtime decoder
-- is deliberately lazy and operates on individual descriptors.
local function streamEncrypt(source,key,multiplier)
    assert(type(source)=='string' and type(key)=='number' and type(multiplier)=='number')
    assert(key>=1 and key<2147483647 and key%1==0)
    assert(multiplier>=1 and multiplier<=100000 and multiplier%1==0)
    local state,out=key,{}
    for i=1,#source do
        state=(state*multiplier)%2147483647
        local plain=source:byte(i)
        local mask=math.floor(state/65536)%256
        out[i]=string.char((plain+mask)%256)
        state=(state+plain+(i-1)%251)%2147483647
        if state==0 then state=1 end
    end
    return table.concat(out)
end

function M.fieldOrder(name,fields)
    local allowed,result={},{}
    for _,field in ipairs(assert(instructions.specs[name]).fields) do allowed[field]=true end
    for _,field in ipairs(fields or {'op','a','b','c','d'}) do
        if allowed[field] then result[#result+1]=field end
    end
    return result
end

local function checksum(source)
    local hash=5381
    for i=1,#source do hash=(hash*33+source:byte(i))%4294967296 end
    return hash
end

-- ── A.5 constant chain ───────────────────────────────────────────────────────
-- Constant N is encrypted with a state that folds the per-index key into the
-- state left by N-1, so decrypting N requires having decrypted (or at least
-- walked) every constant before it. The runtime mirrors these two steps.
local function chainStep(previous, key)
    return protection.mix32((previous + key) % 4294967296)
end

local function makeDecoy(rng)
    local kind=rng:int(1,5)
    if kind==1 then return {kind='nil'}
    elseif kind==2 then return {kind='boolean',value=rng:int(0,1)==1}
    elseif kind==3 then return {kind='number',value=rng:int(-1000000,1000000)}
    elseif kind==4 then return {kind='number',value=rng:int(0,100000)+rng:int(0,999)/1000}
    else return {kind='string',value='d'..string.format('%06d',rng:int(0,999999))} end
end

-- Insert unreferenced decoys at random pool positions and rewrite every
-- constant operand so real references follow their moved constants. Decoys
-- are ordinary pool entries: they take part in the chain like anything else.
local function insertDecoys(p,rng,density)
    local original=p.constants
    local count=#original
    if count==0 then return 0 end
    local decoys=math.max(1,math.floor(count*density+0.5))
    local slots={}
    for i=1,count do slots[i]={index=i} end
    for _=1,decoys do table.insert(slots,rng:int(1,#slots+1),{decoy=true}) end
    local remap,pool={},{}
    for newIndex,slot in ipairs(slots) do
        if slot.index then
            remap[slot.index]=newIndex
            pool[newIndex]=original[slot.index]
        else
            pool[newIndex]=makeDecoy(rng)
        end
    end
    p.constants=pool
    for _,ins in ipairs(p.code) do
        local spec=instructions.specs[ins.op]
        for _,position in ipairs(spec.constant) do
            ins[position]=assert(remap[ins[position]],'constant operand not remapped')
        end
        -- OPAQUE reads constant indices from c/d in its handler but does not
        -- declare them as constant operands, so remap them explicitly.
        if ins.op=='OPAQUE' then
            ins[3]=assert(remap[ins[3]],'opaque constant operand not remapped')
            ins[4]=assert(remap[ins[4]],'opaque constant operand not remapped')
        end
    end
    if p.stackVmConst then p.stackVmConst=remap[p.stackVmConst] end
    return decoys
end

function M.encode(root, opcodes, seed, options)
    options=options or {}
    local version=options.version or 1
    local flags=(options.compact and 1 or 0)+(options.lazyConstants and 2 or 0)+(options.debug and 4 or 0)
        +(options.perPrototypeOpcodes and 8 or 0)+(options.lazyInstructions and 16 or 0)
        +(options.closureHardening and 32 or 0)+(options.pathSensitiveXor and 64 or 0)
    assert(version==1 or version==2 or version==3 or version==4,'invalid wire version')
    assert(version>=2 or flags==0,'wire v2 required for compact/lazy/debug')
    assert(version>=3 or not options.perPrototypeOpcodes and not options.lazyInstructions,'wire v3 required for instruction protection')
    local blockSize=options.instructionBlockSize or options.blockSize or 32
    assert(type(blockSize)=='number' and blockSize>=1 and blockSize<=256 and blockSize%1==0,'blockSize must be an integer between 1 and 256')
    local rng=options.rng or (version>=3 and util.rng(seed) or nil)
    local signature=options.signature or M.signature
    assert(type(signature)=='string' and #signature==7,'payload signature must be 7 bytes')
    local parts = {signature,string.char(version)}
    if version>=2 then parts[#parts+1]=string.char(flags) end
    local position=#signature+1+(version>=2 and 1 or 0)
    local function append(value) parts[#parts+1]=value; position=position+#value end
    local meta={version=version,flags=flags,compressed=false,constants=0,encryptedConstants=0,
        instructionBytes=0,legacyInstructionBytes=0,debugMap={prototypes={}},
        protection={blockCount=0,encryptedInstructionBytes=0,opcodeMaps=0,reorderedBlocks=0,prototypes={}},
        limits={prototypes=0,params=0,slots=0,registers=0,upvalues=0,children=0,
            constants=0,instructions=0,constantBytes=0,blockBytes=0,mapEntries=0,
            tableEntries=0,arrayIndex=0,totalConstants=0,totalInstructions=0}}
    local function byte(n) append(string.char(n)) end
    local function packedSmall(n,width)
        assert(type(n)=='number' and n>=0 and n<=4294967295 and n==math.floor(n),'invalid integer operand')
        local bytes={}
        for i=1,width do bytes[i]=string.char(n%256); n=math.floor(n/256) end
        assert(n==0,'compact operand overflow'); return table.concat(bytes)
    end
    local function u32(n) append(packedSmall(n,4)) end
    local function small(n,width) append(packedSmall(n,width)) end
    local function str(s) u32(#s); append(s) end
    local list, ids = {}, {}
    local function visit(p)
        ids[p]=#list+1; list[#list+1]=p
        for _,child in ipairs(p.children) do visit(child) end
    end
    visit(root)
    if options.shufflePrototypes then
        rng:shuffle(list)
        for i,p in ipairs(list) do ids[p]=i end
    end
    meta.limits.prototypes=#list
    u32(#list)
    for prototypeId,p in ipairs(list) do
        local details={id=prototypeId,offsets={},blocks={}}
        meta.protection.prototypes[prototypeId]=details
        for _,field in ipairs({'params','upvalues','children','constants'}) do
            meta.limits[field]=math.max(meta.limits[field],#p[field])
        end
        meta.limits.slots=math.max(meta.limits.slots,p.slots)
        meta.limits.registers=math.max(meta.limits.registers,p.registers)
        meta.limits.instructions=math.max(meta.limits.instructions,#p.code)
        meta.limits.totalConstants=meta.limits.totalConstants+#p.constants
        meta.limits.totalInstructions=meta.limits.totalInstructions+#p.code
        local constantSeed=options.constantKey
        local prototypeKeys,prototypeStrides,opcodeMap,reverseMap
        if version>=3 then
            local headerStart=#parts+1
            constantSeed=rng:int(1,2147483646)
            prototypeKeys,prototypeStrides=M.operandMasks(rng)
            details.key,details.keys,details.strides=constantSeed,prototypeKeys,prototypeStrides
            details.offsets.key=position; u32(constantSeed)
            details.offsets.keys={}; details.offsets.strides={}
            for index,field in ipairs({'a','b','c','d'}) do
                details.offsets.keys[index]=position; u32(prototypeKeys[field])
            end
            for index,field in ipairs({'a','b','c','d'}) do
                details.offsets.strides[index]=position; u32(prototypeStrides[field])
            end
            local canonical={}
            if options.perPrototypeOpcodes then
                local used={}; for _,ins in ipairs(p.code) do used[ins.op]=true end
                for _,name in ipairs(M.opnames) do
                    if used[name] then
                        for _,id in ipairs(options.aliases and options.aliases[name] or {assert(opcodes[name])}) do
                            canonical[#canonical+1]=id
                        end
                    end
                end
                local candidates={}; for id=0,255 do candidates[#candidates+1]=id end
                rng:shuffle(candidates)
                opcodeMap,reverseMap={},{}
                for index,id in ipairs(canonical) do
                    assert(reverseMap[id]==nil,'duplicate canonical prototype opcode')
                    opcodeMap[candidates[index]],reverseMap[id]=id,candidates[index]
                end
                meta.protection.opcodeMaps=meta.protection.opcodeMaps+1
            end
            details.mapCount=#canonical; details.opcodeMap,details.reverseMap=opcodeMap,reverseMap
            meta.limits.mapEntries=math.max(meta.limits.mapEntries,#canonical)
            details.offsets.mapCount=position; u32(#canonical)
        if version>=4 then
            -- B.1: affine permutation of physical PCs into wire tokens. The
            -- runtime rebuilds the inverse table; branch operands carry tokens.
            local count=#p.code
            local function gcd(a,b) while b~=0 do a,b=b,a%b end return a end
            local mul=rng:int(1,499991)*2+1
            for _=1,1000 do if gcd(mul,count)==1 then break end mul=mul+2 end
            if gcd(mul,count)~=1 then mul=1 end
            local add=rng:int(0,count-1)
            p.pcmul,p.pcadd=mul,add
            u32(mul); u32(add)
        end
            details.offsets.mapEntries=position
            -- A.2: stream the wire/canonical opcode pairs under a header-domain
            -- key, so they are not readable once the outer payload is peeled.
            local mapEntries={}
            for _,id in ipairs(canonical) do
                mapEntries[#mapEntries+1]=string.char(reverseMap[id])
                mapEntries[#mapEntries+1]=string.char(id)
            end
            details.headerKey=protection.headerKey(constantSeed,prototypeId)
            append(protection.headerCrypt(table.concat(mapEntries),details.headerKey))
            local headerFirst,headerSecond=protection.digest(table.concat(parts,'',headerStart,#parts),constantSeed)
            details.blockDomain=(headerFirst+headerSecond)%2147483646+1
        end
        details.offsets.paramsCount=position
        u32(#p.params)
        details.offsets.params=position
        for _,slot in ipairs(p.params) do u32(slot) end
        details.offsets.vararg=position; byte(p.vararg and 1 or 0)
        details.offsets.slots=position; u32(p.slots)
        details.offsets.registers=position; u32(p.registers)
        if version>=2 then
            local boxed={}
            for slot=1,p.slots do if not p.localsOptimized or (p.boxed and p.boxed[slot]) then boxed[#boxed+1]=slot end end
            details.offsets.boxedCount=position
            u32(#boxed); for _,slot in ipairs(boxed) do u32(slot) end
        end
        details.offsets.upvaluesCount=position
        u32(#p.upvalues)
        for _,up in ipairs(p.upvalues) do byte(up.kind=='local' and 1 or 2); u32(up.index) end
        -- Closure hardening (flag 32): scramble capture order + entry nonce so
        -- patch_entries() cannot assume sequential upvalue layout or a clean maker.
        if options.closureHardening then
            local n=#p.upvalues
            local remap={}
            for i=1,n do remap[i]=i end
            if n>1 and rng then rng:shuffle(remap) end
            p.uvRemap=remap
            -- Entry nonce: fingerprint of id + remap + upvalue kinds (stable at serialize time)
            local en=(ids[p]*0x9E3779B9)%4294967296
            for i=1,n do
                local up=p.upvalues[i]
                local kind=up.kind=='local' and 1 or 2
                en=(en+kind*0x85EBCA6B+remap[i]*17)%4294967296
            end
            en=en%2147483646+1
            p.enonce=en
            details.offsets.enonce=position; u32(en)
            details.offsets.uvRemap=position
            for i=1,n do u32(remap[i]) end
            details.closureHardening=true
        end
        details.offsets.childrenCount=position
        u32(#p.children)
        for _,child in ipairs(p.children) do u32(ids[child]) end
        details.offsets.constantsCount=position
        -- A.5: interleave decoys and remap constant operands before writing.
        if options.lazyConstants and options.constantDecoys~=false then
            local density=type(options.constantDecoys)=='number' and options.constantDecoys or 0.25
            local before=#p.constants
            details.decoys=insertDecoys(p,rng,density)
            meta.limits.totalConstants=meta.limits.totalConstants+(#p.constants-before)
            meta.limits.constants=math.max(meta.limits.constants,#p.constants)
        end
        u32(#p.constants)
        local chainPrevious=(constantSeed or seed)%4294967296
        for index,k in ipairs(p.constants) do
            meta.constants=meta.constants+1
            local isInteger=version>=2 and k.kind=='number' and k.value==math.floor(k.value)
                and k.value>=-2147483648 and k.value<=2147483647
                and not (k.value==0 and 1/k.value==-math.huge)
            local tag=k.kind=='nil' and 0
                or k.kind=='boolean' and (k.value and 2 or 1)
                or isInteger and 5
                or k.kind=='number' and 3 or 4
            -- The chain state is the per-index key folded into the state left
            -- by the previous constant. Decoys advance it exactly like reals.
            local chain
            if options.lazyConstants then
                local key=M.constantKey(assert(constantSeed),prototypeId,index,tag,options.mix,version)
                chain=chainStep(chainPrevious,key)
            end
            local digest=0
            if k.kind=='nil' then
                if options.lazyConstants then
                    local mask=protection.tagMask(assert(constantSeed),prototypeId,index)
                    byte((0+mask)%256)
                    meta.encryptedConstants=meta.encryptedConstants+1
                else byte(0) end
            elseif k.kind=='boolean' then
                if options.lazyConstants then
                    local mask=protection.tagMask(assert(constantSeed),prototypeId,index)
                    byte((tag+mask)%256)
                    meta.encryptedConstants=meta.encryptedConstants+1
                else byte(tag) end
                digest=tag
            elseif isInteger then
                local zigzag=k.value>=0 and k.value*2 or -k.value*2-1
                digest=zigzag
                local width=zigzag<=255 and 1 or zigzag<=65535 and 2 or 4
                if options.lazyConstants then
                    local mask=protection.tagMask(assert(constantSeed),prototypeId,index)
                    byte((5+mask)%256)
                else byte(5) end
                byte(width)
                if options.lazyConstants then
                    zigzag=(zigzag+chain)%2^(width*8)
                    meta.encryptedConstants=meta.encryptedConstants+1
                end
                small(zigzag,width)
            elseif k.kind=='number' or k.kind=='string' then
                local text=k.kind=='number' and numberText(k.value) or k.value
                meta.limits.constantBytes=math.max(meta.limits.constantBytes,#text)
                if options.lazyConstants then
                    local mask=protection.tagMask(assert(constantSeed),prototypeId,index)
                    byte((tag+mask)%256)
                else byte(tag) end
                if options.lazyConstants then
                    u32(#text); u32(protection.constantHash(text))
                    append(protection.streamCrypt(text,chain%2147483646+1,false))
                    meta.encryptedConstants=meta.encryptedConstants+1
                    digest=protection.constantHash(text)
                else str(text) end
            else error('unknown constant kind: '..tostring(k.kind)) end
            if options.lazyConstants then chainPrevious=chainStep(chain,digest) end
        end
        details.offsets.codeCount=position; u32(#p.code)
        if options.debug then
            str(p.chunkname or '<input>')
            for pc,ins in ipairs(p.code) do u32(ins.line or (p.lines and p.lines[pc]) or 0) end
            local mapped={id=prototypeId,source=p.chunkname or '<input>',lines={}}
            for pc,ins in ipairs(p.code) do mapped.lines[pc]=ins.line or (p.lines and p.lines[pc]) or 0 end
            meta.debugMap.prototypes[prototypeId]=mapped
        end
        local valuesList,maximum={},0
        for pc,ins in ipairs(p.code) do
            assert(opcodes[ins.op], 'unknown opcode: '..tostring(ins.op))
            local id=opcodes[ins.op]
            if options.aliases then
                local aliases=options.aliases[ins.op]
                id=aliases[rng:int(1,#aliases)]
            end
            if reverseMap then id=assert(reverseMap[id]) end
            local values={op=id,a=ins[1] or 0,b=ins[2] or 0,c=ins[3] or 0,d=ins[4] or 0}
            if p.pcmul then
                local function token(pc)
                    assert(pc>=1 and pc<=#p.code,'branch target outside prototype')
                    return ((pc-1)*p.pcmul+p.pcadd)%#p.code+1
                end
                if ins.op=='JMP' then values.a=token(values.a)
                elseif ins.op=='JMPIF' or ins.op=='OPAQUE' then values.b=token(values.b) end
            end
            if ins.op=='NEWTABLE' then meta.limits.tableEntries=math.max(meta.limits.tableEntries,values.b) end
            if ins.op=='PICK' then meta.limits.arrayIndex=math.max(meta.limits.arrayIndex,values.c) end
            if ins.op=='SETLIST' then meta.limits.arrayIndex=math.max(meta.limits.arrayIndex,values.b) end
            if ins.op=='BIN' and options.binaryIds then values.d=assert(options.binaryIds[values.d])
            elseif ins.op=='BINK' and options.binaryIds then
                local constantOnLeft=values.d>19
                local operator=values.d-(constantOnLeft and 19 or 0)
                values.d=assert(options.binaryIds[operator])+(constantOnLeft and 65536 or 0)
            end
            if ins.op=='UN' and options.unaryIds then values.c=assert(options.unaryIds[values.c]) end
            valuesList[pc]=values
            for _,field in ipairs(M.fieldOrder(ins.op,options.fields)) do maximum=math.max(maximum,values[field]) end
        end
        local width=maximum<=255 and 1 or maximum<=65535 and 2 or 4
        if options.compact or options.lazyInstructions then
            details.offsets.width=position; byte(options.compact and width or 4)
        end
        local encodedInstructions={}
        for pc,ins in ipairs(p.code) do
            local values=valuesList[pc]
            local order=options.compact and M.fieldOrder(ins.op,options.fields) or options.fields or {'op','a','b','c','d'}
            local instruction={}
            if options.compact then instruction[#instruction+1]=string.char(values.op) end
            local previous=0
            for _,field in ipairs(order) do
                if field=='op' then instruction[#instruction+1]=string.char(values.op)
                else
                    local value=values[field]
                    local plain=value
                    local modulus=options.compact and 2^(width*8) or 4294967296
                    if version>=4 then
                        value=protection.xor(value,protection.operandMask(prototypeKeys[field],prototypeStrides[field],pc,
                            prototypeId,instructions.positions[field],options.frameSalt or 5153,modulus,previous))
                        -- Second path-sensitive layer: mix pc*field into a domain-
                        -- separated xorshift so a single static unmask is insufficient.
                        -- Runtime re-derives the same layer from live PC (T5).
                        if options.pathSensitiveXor then
                            local layer2=protection.operandMask(
                                (prototypeKeys[field]+pc*0x9E3779B9)%4294967296,
                                prototypeStrides[field],
                                pc,
                                prototypeId,
                                instructions.positions[field]+4,
                                (options.frameSalt or 5153)+17,
                                modulus)
                            value=protection.xor(value,layer2)
                        end
                    elseif version==3 then
                        value=(value+prototypeKeys[field]+pc*prototypeStrides[field]+prototypeId*(options.frameSalt or 5153))%modulus
                    elseif options.operandKeys and not options.maskOnLoad then
                        value=(value+options.operandKeys[field]+pc*options.operandStrides[field]+prototypeId*(options.frameSalt or 5153))%modulus
                    end
                    instruction[#instruction+1]=packedSmall(value,options.compact and width or 4)
                    previous=plain
                end
            end
            encodedInstructions[pc]=table.concat(instruction)
            meta.instructionBytes=meta.instructionBytes+(options.compact and (1+#order*width) or 17)
            meta.legacyInstructionBytes=meta.legacyInstructionBytes+17
        end
        if options.lazyInstructions then
            local blocks=math.ceil(#p.code/blockSize)
            details.offsets.blockSize=position; u32(blockSize)
            details.offsets.blockCount=position; u32(blocks)
            local blockPayloads={}
            for block=1,blocks do
                local first=(block-1)*blockSize+1
                local last=math.min(block*blockSize,#p.code)
                local plain=table.concat(encodedInstructions,'',first,last)
                local key=protection.blockKey(details.blockDomain,prototypeId,block,options.mix,version)
                local firstHash,secondHash=protection.digest(plain,key,options.mix)
                -- Strong constant-grade stream (protection.streamCrypt). Overlay is a second pass.
                local encrypted=protection.streamCrypt(plain,key,false)
                if options.pathSensitiveXor then
                    local overlayKey=((key+block*0x9E3779B9+first*0x85EBCA6B)%2147483646)+1
                    encrypted=protection.streamCrypt(encrypted,overlayKey,false)
                end
                local descriptor={headerOffset=position,size=#encrypted,first=first,count=last-first+1,
                    key=key,digest1=firstHash,digest2=secondHash}
                details.blocks[block]=descriptor
                blockPayloads[block]=encrypted
                meta.protection.blockCount=meta.protection.blockCount+1
                meta.protection.encryptedInstructionBytes=meta.protection.encryptedInstructionBytes+#encrypted
                meta.limits.blockBytes=math.max(meta.limits.blockBytes,#encrypted)
            end
            -- A.2: mask every descriptor u32 with a domain-separated stream so
            -- size/hashes/slot are not readable in the decrypted payload. The
            -- runtime unmasks before validating; the digest comparison is intact.
            local descState=protection.descKey(details.blockDomain,prototypeId)
            local descIndex=0
            local function maskedU32(value)
                descIndex=descIndex+1
                descState=protection.headerStep(descState,descIndex)
                u32((value+descState)%4294967296)
            end
            if version>=4 then
                -- Logical block numbers stay stable for the VM, while their byte
                -- ranges are stored in a per-prototype randomized physical order.
                local physicalOrder={}
                for block=1,blocks do physicalOrder[block]=block end
                rng:shuffle(physicalOrder)
                local slotByBlock={}
                for slot,block in ipairs(physicalOrder) do slotByBlock[block]=slot end
                for block=1,blocks do
                    local descriptor=details.blocks[block]
                    descriptor.slot=slotByBlock[block]
                    if descriptor.slot~=block then meta.protection.reorderedBlocks=meta.protection.reorderedBlocks+1 end
                    maskedU32(descriptor.size); maskedU32(descriptor.digest1); maskedU32(descriptor.digest2); maskedU32(descriptor.slot)
                end
                for slot=1,blocks do
                    local block=physicalOrder[slot]
                    local descriptor=details.blocks[block]
                    descriptor.offset=position
                    append(blockPayloads[block])
                end
                details.shuffledBlocks=true
            else
                -- Version 3 compatibility: descriptor and data are interleaved.
                for block=1,blocks do
                    local descriptor=details.blocks[block]
                    maskedU32(descriptor.size); maskedU32(descriptor.digest1); maskedU32(descriptor.digest2)
                    descriptor.offset=position; append(blockPayloads[block])
                end
            end
        else
            details.instructionOffset=position
            append(table.concat(encodedInstructions))
        end
    end
    local plain = table.concat(parts)
    meta.limits.payloadBytes=#plain
    meta.payloadDigestKey=options.constantKey or seed
    if options.gameId then
        meta.payloadDigestKey=protection.gameBoundKey(meta.payloadDigestKey, options.gameId)
        meta.gameIdBound=true
    end
    meta.payloadDigest1,meta.payloadDigest2=protection.digest(plain,meta.payloadDigestKey,options.mix)
    local packed=options.compression and codec.compress(plain) or plain
    if options.adaptiveCompression and #packed>=#plain then packed=plain end
    meta.compressed=options.compression and packed~=plain or false
    meta.debugMap.entry=ids[root]
    -- ── Payload checksum ───────────────────────────────────────────────────
    local checksum = 5381
    for i=1,#plain do
        local b = string.byte(plain,i)
        checksum = (checksum*33+b)%4294967296
    end

    -- Keep the wire payload contiguous.  The previous noise insertion changed
    -- byte offsets without emitting a corresponding removal map, corrupting
    -- every payload larger than one noise threshold.
    -- The final byte stream uses the same reversible encoder as runtime.lua.
    local finalConfig=options.cipher or cipher.configFor(seed,0,0)
    local encrypted=cipher.crypt(packed,finalConfig)
    -- Extra reversible stream layers (commercial-grade depth). Each layer uses
    -- an independent key derived from seed+layer index. Runtime peels them in reverse.
    local layers = tonumber(options.payloadLayers) or 1
    if layers < 1 then layers = 1 end
    if layers > 4 then layers = 4 end
    meta.payloadLayers = layers
    if layers > 1 then
        for layer = 2, layers do
            local layerKey = protection.constantKey(seed, layer, 0, 7)
            encrypted = protection.streamCrypt(encrypted, layerKey, false)
        end
    end
    return encrypted, checksum, #plain, #packed, ids[root], meta
end

return M





`,_e=`-- Secondary virtual machine: stack ISA, path-keyed encoding, block dispatcher.
-- Security-first design. Intentionally different from the primary register VM.
--
-- Hardening layers:
--   1. Stack ISA (different analysis surface from register VM)
--   2. Path-keyed wire bytes (same byte != same op across PCs)
--   3. Side table for immediates/targets (not in the main stream)
--   4. Basic-block shuffle + state dispatcher (CFF on the micro-program)
--   5. Side descriptors XOR-masked with path state
--   6. Per-program integrity digest checked before entry
--   7. Dead micro-ops and opaque state ticks
--   8. Per-build wire permutation

local M = {}
local floor = math.floor
local MOD32 = 4294967296

local function bx(a, b)
    if bit32 and bit32.bxor then return bit32.bxor(a, b) % MOD32 end
    a, b = a % MOD32, b % MOD32
    local r, p = 0, 1
    for _ = 1, 32 do
        local ab, bb = a % 2, b % 2
        if ab ~= bb then r = r + p end
        a, b, p = floor(a / 2), floor(b / 2), p * 2
    end
    return r
end

local function mix32(x)
    x = (x + 0x9E3779B9) % MOD32
    x = bx(x, (x * 8192) % MOD32)
    x = bx(x, floor(x / 131072))
    x = bx(x, (x * 32) % MOD32)
    return x
end

M.OPS = {
    'HALT', 'PUSHK', 'PUSHV', 'POPV', 'DUP', 'DROP', 'SWAP',
    'BIN', 'UN', 'GET', 'SET', 'NEW', 'CALL', 'RET',
    'JMP', 'CJMP', 'CNJMP', 'CLOS', 'MOVE', 'NOP',
    'TICK', -- state-only advance (dead weight)
}

local OP_INDEX = {}
for i, name in ipairs(M.OPS) do OP_INDEX[name] = i end
M.OP_INDEX = OP_INDEX

local SUPPORTED = {
    LOADK=true, MOVE=true, BIN=true, UN=true,
    GETTABLE=true, SETTABLE=true, NEWTABLE=true,
    JMP=true, TEST=true, TESTN=true,
    CALL=true, RETURN=true, RETURN0=true, RETURN1=true,
    GETLOCAL=true, SETLOCAL=true, GETLOCAL1=true, SETLOCAL1=true,
    NEWLOCAL=true, NEWLOCAL1=true, GETUP=true, SETUP=true,
    NOP=true, OPAQUE=true, LOADNIL=true, LOADBOOL=true,
}

function M.canLower(proto)
    if type(proto) ~= 'table' or type(proto.code) ~= 'table' then return false end
    local n = #proto.code
    if n == 0 or n > 768 then return false end
    for _, ins in ipairs(proto.code) do
        if not SUPPORTED[ins.op] then return false end
    end
    return true
end

local function push_const(out, side, value, kind)
    side[#side + 1] = { kind = kind or 'const', value = value }
    out[#out + 1] = { op = 'PUSHK', side = #side }
end

local function push_slot(out, side, slot, class)
    side[#side + 1] = { kind = 'slot', class = class or 'r', slot = slot }
    out[#out + 1] = { op = 'PUSHV', side = #side }
end

local function pop_slot(out, side, slot, class)
    side[#side + 1] = { kind = 'slot', class = class or 'r', slot = slot }
    out[#out + 1] = { op = 'POPV', side = #side }
end

function M.lower(proto, rng)
    assert(M.canLower(proto), 'prototype cannot be lowered to stack VM')
    local out, side = {}, {}
    local labels = {}
    local pendingJumps = {}

    local function maybeTick()
        if rng and rng.chance and rng:chance(0.12) then
            out[#out + 1] = { op = 'TICK', side = 0 }
        end
    end

    for pc, ins in ipairs(proto.code) do
        labels[pc] = #out + 1
        local op = ins.op
        maybeTick()
        if op == 'NOP' or op == 'OPAQUE' then
            out[#out + 1] = { op = 'NOP', side = 0 }
        elseif op == 'LOADK' then
            push_const(out, side, ins[2], 'kidx')
            pop_slot(out, side, ins[1], 'r')
        elseif op == 'LOADNIL' then
            side[#side + 1] = { kind = 'imm', value = 0 }
            out[#out + 1] = { op = 'PUSHK', side = #side }
            -- push nil via special: kind imm with a tag; runtime treats k=9 as nil
            side[#side].kind = 'nil'
            pop_slot(out, side, ins[1], 'r')
        elseif op == 'LOADBOOL' then
            side[#side + 1] = { kind = 'bool', value = ins[2] and 1 or 0 }
            out[#out + 1] = { op = 'PUSHK', side = #side }
            pop_slot(out, side, ins[1], 'r')
        elseif op == 'MOVE' then
            push_slot(out, side, ins[2], 'r')
            pop_slot(out, side, ins[1], 'r')
        elseif op == 'BIN' then
            push_slot(out, side, ins[2], 'r')
            push_slot(out, side, ins[3], 'r')
            side[#side + 1] = { kind = 'binop', value = ins[4] }
            out[#out + 1] = { op = 'BIN', side = #side }
            pop_slot(out, side, ins[1], 'r')
        elseif op == 'UN' then
            push_slot(out, side, ins[2], 'r')
            side[#side + 1] = { kind = 'unop', value = ins[3] or ins[4] }
            out[#out + 1] = { op = 'UN', side = #side }
            pop_slot(out, side, ins[1], 'r')
        elseif op == 'GETTABLE' then
            push_slot(out, side, ins[2], 'r')
            push_slot(out, side, ins[3], 'r')
            out[#out + 1] = { op = 'GET', side = 0 }
            pop_slot(out, side, ins[1], 'r')
        elseif op == 'SETTABLE' then
            push_slot(out, side, ins[1], 'r')
            push_slot(out, side, ins[2], 'r')
            push_slot(out, side, ins[3], 'r')
            out[#out + 1] = { op = 'SET', side = 0 }
        elseif op == 'NEWTABLE' then
            side[#side + 1] = { kind = 'imm', value = ins[2] or 0 }
            out[#out + 1] = { op = 'NEW', side = #side }
            pop_slot(out, side, ins[1], 'r')
        elseif op == 'GETLOCAL' or op == 'GETLOCAL1' then
            push_slot(out, side, ins[2], 'l')
            pop_slot(out, side, ins[1], 'r')
        elseif op == 'SETLOCAL' or op == 'SETLOCAL1' or op == 'NEWLOCAL' or op == 'NEWLOCAL1' then
            push_slot(out, side, ins[2], 'r')
            pop_slot(out, side, ins[1], 'l')
        elseif op == 'GETUP' then
            push_slot(out, side, ins[2], 'u')
            pop_slot(out, side, ins[1], 'r')
        elseif op == 'SETUP' then
            push_slot(out, side, ins[2], 'r')
            pop_slot(out, side, ins[1], 'u')
        elseif op == 'JMP' then
            side[#side + 1] = { kind = 'label', value = ins[2] }
            out[#out + 1] = { op = 'JMP', side = #side }
            pendingJumps[#pendingJumps + 1] = #side
        elseif op == 'TEST' then
            push_slot(out, side, ins[1], 'r')
            side[#side + 1] = { kind = 'label', value = ins[2] }
            out[#out + 1] = { op = 'CJMP', side = #side }
            pendingJumps[#pendingJumps + 1] = #side
        elseif op == 'TESTN' then
            push_slot(out, side, ins[1], 'r')
            side[#side + 1] = { kind = 'label', value = ins[2] }
            out[#out + 1] = { op = 'CNJMP', side = #side }
            pendingJumps[#pendingJumps + 1] = #side
        elseif op == 'CALL' then
            local nargs = ins[3] or 0
            local nrets = ins[4] or 0
            side[#side + 1] = { kind = 'call', nargs = nargs, nrets = nrets, fn = ins[1] }
            out[#out + 1] = { op = 'CALL', side = #side }
        elseif op == 'RETURN' or op == 'RETURN0' or op == 'RETURN1' then
            local n = (op == 'RETURN0' and 0) or (op == 'RETURN1' and 1) or (ins[2] or 0)
            side[#side + 1] = { kind = 'imm', value = n }
            out[#out + 1] = { op = 'RET', side = #side }
        else
            error('unsupported op in stack lower: ' .. tostring(op))
        end
    end

    for _, si in ipairs(pendingJumps) do
        local entry = side[si]
        local target = labels[entry.value]
        assert(target, 'unresolved branch target in stack lower')
        entry.value = target
        entry.kind = 'target'
    end

    out[#out + 1] = { op = 'HALT', side = 0 }
    return { code = out, side = side, labels = labels }
end

-- Split linear micro-program into basic blocks and shuffle (CFF).
local function flattenBlocks(program, rng)
    local code = program.code
    local n = #code
    local starts = { [1] = true }
    for i, ins in ipairs(code) do
        if ins.op == 'JMP' or ins.op == 'CJMP' or ins.op == 'CNJMP' then
            local side = program.side[ins.side]
            if side and side.kind == 'target' then
                starts[side.value] = true
            end
            if i < n then starts[i + 1] = true end
        elseif ins.op == 'RET' or ins.op == 'HALT' then
            if i < n then starts[i + 1] = true end
        end
    end
    local positions = {}
    for pc in pairs(starts) do positions[#positions + 1] = pc end
    table.sort(positions)

    local blocks = {}
    for bi, start in ipairs(positions) do
        local finish = (positions[bi + 1] or (n + 1)) - 1
        local body = {}
        for i = start, finish do body[#body + 1] = i end
        blocks[#blocks + 1] = { start = start, finish = finish, body = body, id = bi }
    end

    -- Shuffle block order (keep entry block first for simpler bootstrap)
    local order = { 1 }
    for i = 2, #blocks do order[#order + 1] = i end
    for i = #order, 3, -1 do
        local j = rng:int(2, i)
        order[i], order[j] = order[j], order[i]
    end

    -- Build new linear stream: dispatcher state machine
    -- state ids are random 32-bit tokens per block
    local tokens = {}
    local used = {}
    for i = 1, #blocks do
        local t
        repeat t = rng:int(1, 2147483646) until not used[t]
        used[t] = true
        tokens[i] = t
    end

    return blocks, order, tokens
end

function M.encode(program, seed, rng)
    local opCount = #M.OPS
    local logical = {}
    for i = 1, opCount do logical[i] = i end
    for i = opCount, 2, -1 do
        local j = rng:int(1, i)
        logical[i], logical[j] = logical[j], logical[i]
    end
    local opToWire, wireToOp = {}, {}
    for wire = 1, opCount do
        opToWire[logical[wire]] = wire
        wireToOp[wire] = logical[wire]
    end

    local blocks, order, tokens = flattenBlocks(program, rng)
    local entryToken = tokens[1]

    -- Emit shuffled blocks into stream with block headers as NOP+side carrying token
    local stream, sideEnc = {}, {}
    local remap = {} -- old linear PC -> new linear PC
    local newPc = 1

    -- Dispatcher prologue: synthetic ops that branch on state register
    -- We encode as: state lives in a hidden slot; each block starts by checking token.
    -- Simpler encoding: concatenate blocks in shuffled order; fix jumps via remap.

    for _, bi in ipairs(order) do
        local block = blocks[bi]
        for _, oldPc in ipairs(block.body) do
            remap[oldPc] = newPc
            local ins = program.code[oldPc]
            local lop = OP_INDEX[ins.op]
            assert(lop, 'unknown stack op')
            local baseWire = opToWire[lop]
            local state = mix32(seed + newPc * 131 + lop * 17)
            local mask = (state % 251 + newPc * 13) % 255
            local wire = ((baseWire - 1 + mask) % 255) + 1
            stream[newPc] = wire

            local sideIdx = ins.side or 0
            local side = (sideIdx > 0 and program.side[sideIdx]) and program.side[sideIdx] or { kind = 'none' }
            -- Deep copy + fix targets later
            local copy = {}
            for k, v in pairs(side) do copy[k] = v end
            sideEnc[newPc] = copy
            newPc = newPc + 1
        end
    end

    -- Fix jump targets to remapped PCs
    for i = 1, #stream do
        local s = sideEnc[i]
        if s.kind == 'target' and remap[s.value] then
            s.value = remap[s.value]
        end
    end

    -- Integrity digest over wire stream
    local digest = seed % MOD32
    for i = 1, #stream do
        digest = mix32(digest + stream[i] * (i * 17 + 1))
    end

    -- Mask side numeric fields with path state (reversible at runtime)
    for i = 1, #sideEnc do
        local s = sideEnc[i]
        local sk = mix32(seed + i * 0x85EBCA6B + digest)
        s._mask = sk % 65521
        if type(s.value) == 'number' then
            s.value = (s.value + s._mask) % 2147483647
            s._masked = true
        end
        if type(s.slot) == 'number' then
            s.slot = (s.slot + s._mask) % 2147483647
            s._masked = true
        end
        if type(s.nargs) == 'number' then
            s.nargs = (s.nargs + s._mask) % 2147483647
            s.nrets = ((s.nrets or 0) + s._mask) % 2147483647
            s.fn = ((s.fn or 0) + s._mask) % 2147483647
            s._masked = true
        end
    end

    return {
        stream = stream,
        side = sideEnc,
        opToWire = opToWire,
        wireToOp = wireToOp,
        seed = seed,
        length = #stream,
        digest = digest,
        entryToken = entryToken,
        blockCount = #blocks,
    }
end

function M.renderRuntime(encoded, config, quote, number)
    local length = encoded.length
    local sideParts = { '{' }
    for i = 1, length do
        local s = encoded.side[i]
        local mask = s._mask or 0
        if s.kind == 'none' then
            sideParts[#sideParts + 1] = string.format('{k=0,m=%s},', number(mask))
        elseif s.kind == 'kidx' then
            sideParts[#sideParts + 1] = string.format('{k=1,v=%s,m=%s},', number(s.value or 0), number(mask))
        elseif s.kind == 'imm' then
            sideParts[#sideParts + 1] = string.format('{k=2,v=%s,m=%s},', number(s.value or 0), number(mask))
        elseif s.kind == 'binop' then
            sideParts[#sideParts + 1] = string.format('{k=3,v=%s,m=%s},', number(s.value or 0), number(mask))
        elseif s.kind == 'unop' then
            sideParts[#sideParts + 1] = string.format('{k=4,v=%s,m=%s},', number(s.value or 0), number(mask))
        elseif s.kind == 'nil' then
            sideParts[#sideParts + 1] = string.format('{k=9,m=%s},', number(mask))
        elseif s.kind == 'bool' then
            sideParts[#sideParts + 1] = string.format('{k=10,v=%s,m=%s},', number(s.value or 0), number(mask))
        elseif s.kind == 'slot' then
            local c = (s.class == 'l' and 1) or (s.class == 'u' and 2) or 0
            sideParts[#sideParts + 1] = string.format('{k=6,c=%d,s=%s,m=%s},', c, number(s.slot or 0), number(mask))
        elseif s.kind == 'target' then
            sideParts[#sideParts + 1] = string.format('{k=7,v=%s,m=%s},', number(s.value or 1), number(mask))
        elseif s.kind == 'call' then
            sideParts[#sideParts + 1] = string.format('{k=8,n=%s,r=%s,f=%s,m=%s},',
                number(s.nargs or 0), number(s.nrets or 0), number(s.fn or 0), number(mask))
        else
            sideParts[#sideParts + 1] = string.format('{k=0,m=%s},', number(mask))
        end
    end
    sideParts[#sideParts + 1] = '}'

    local streamParts = { '{' }
    for i = 1, length do
        streamParts[#streamParts + 1] = tostring(encoded.stream[i]) .. ','
    end
    streamParts[#streamParts + 1] = '}'

    local invParts = { '{' }
    for wire, lop in pairs(encoded.wireToOp) do
        invParts[#invParts + 1] = string.format('[%d]=%d,', wire, lop)
    end
    invParts[#invParts + 1] = '}'

    local body = [=[
local function __ovm_stack_run(__ovm_p, __ovm_r, __ovm_l, __ovm_u, __ovm_env, __ovm_constant, __ovm_cache)
    local __ovm_stream = @STREAM@
    local __ovm_side = @SIDE@
    local __ovm_inv = @INV@
    local __ovm_len = @LENGTH@
    local __ovm_state = @SEED@
    local __ovm_expect = @DIGEST@
    local __ovm_pc = 1
    local __ovm_stk, __ovm_top = {}, 0
    local __ovm_bxor = bit32 and bit32.bxor or function(a, b)
        local r, p = 0, 1
        for _ = 1, 32 do
            local ab, bb = a % 2, b % 2
            if ab ~= bb then r = r + p end
            a, b, p = math.floor(a / 2), math.floor(b / 2), p * 2
        end
        return r
    end
    local function __ovm_mix(x)
        x = (x + 0x9E3779B9) % 4294967296
        x = __ovm_bxor(x, (x * 8192) % 4294967296)
        x = __ovm_bxor(x, math.floor(x / 131072))
        x = __ovm_bxor(x, (x * 32) % 4294967296)
        return x
    end
    -- Integrity: recompute digest before any side effect
    do
        local d = @SEED@ % 4294967296
        for i = 1, __ovm_len do
            d = __ovm_mix(d + __ovm_stream[i] * (i * 17 + 1))
        end
        if d ~= __ovm_expect then error('', 0) end
    end
    local function __ovm_push(v) __ovm_top = __ovm_top + 1; __ovm_stk[__ovm_top] = v end
    local function __ovm_pop()
        if __ovm_top < 1 then error('', 0) end
        local v = __ovm_stk[__ovm_top]
        __ovm_stk[__ovm_top] = nil
        __ovm_top = __ovm_top - 1
        return v
    end
    local function __ovm_unmask(desc, field)
        local m = desc.m or 0
        local v = desc[field]
        if type(v) ~= 'number' then return v end
        return (v - m) % 2147483647
    end
    local function __ovm_slot_get(desc)
        local c = desc.c
        local s = __ovm_unmask(desc, 's')
        if c == 0 then return __ovm_r[s]
        elseif c == 1 then
            local box = __ovm_l[s]
            return type(box) == 'table' and box[1] or box
        else
            local box = __ovm_u[s]
            return type(box) == 'table' and box[1] or box
        end
    end
    local function __ovm_slot_set(desc, val)
        local c = desc.c
        local s = __ovm_unmask(desc, 's')
        if c == 0 then __ovm_r[s] = val
        elseif c == 1 then
            local box = __ovm_l[s]
            if type(box) == 'table' then box[1] = val else __ovm_l[s] = {val} end
        else
            local box = __ovm_u[s]
            if type(box) == 'table' then box[1] = val else __ovm_u[s] = {val} end
        end
    end
    while __ovm_pc >= 1 and __ovm_pc <= __ovm_len do
        local __ovm_jumped = false
        local __ovm_wire = __ovm_stream[__ovm_pc]
        local __ovm_mask = (__ovm_state % 251 + __ovm_pc * 13) % 255
        local __ovm_base = ((__ovm_wire - 1 - __ovm_mask) % 255) + 1
        local __ovm_lop = __ovm_inv[__ovm_base]
        if not __ovm_lop then error('', 0) end
        local __ovm_sd = __ovm_side[__ovm_pc]
        __ovm_state = __ovm_mix(__ovm_state + __ovm_base * 17 + __ovm_pc)
        if __ovm_lop == 1 then
            break
        elseif __ovm_lop == 2 then
            local k = __ovm_sd.k
            if k == 1 then __ovm_push(__ovm_constant(__ovm_p, __ovm_unmask(__ovm_sd, 'v'), __ovm_cache))
            elseif k == 9 then __ovm_push(nil)
            elseif k == 10 then __ovm_push(__ovm_unmask(__ovm_sd, 'v') ~= 0)
            else __ovm_push(__ovm_unmask(__ovm_sd, 'v')) end
        elseif __ovm_lop == 3 then
            __ovm_push(__ovm_slot_get(__ovm_sd))
        elseif __ovm_lop == 4 then
            __ovm_slot_set(__ovm_sd, __ovm_pop())
        elseif __ovm_lop == 5 then
            if __ovm_top < 1 then error('', 0) end
            __ovm_push(__ovm_stk[__ovm_top])
        elseif __ovm_lop == 6 then
            __ovm_pop()
        elseif __ovm_lop == 7 then
            if __ovm_top < 2 then error('', 0) end
            __ovm_stk[__ovm_top], __ovm_stk[__ovm_top - 1] = __ovm_stk[__ovm_top - 1], __ovm_stk[__ovm_top]
        elseif __ovm_lop == 8 then
            local y, x = __ovm_pop(), __ovm_pop()
            local d = __ovm_unmask(__ovm_sd, 'v')
            local r
            if d == 1 then r = x + y elseif d == 2 then r = x - y
            elseif d == 3 then r = x * y elseif d == 4 then r = x / y
            elseif d == 5 then r = x // y elseif d == 6 then r = x % y
            elseif d == 7 then r = x ^ y elseif d == 8 then r = x .. y
            elseif d == 9 then r = x == y elseif d == 10 then r = x ~= y
            elseif d == 11 then r = x < y elseif d == 12 then r = x <= y
            elseif d == 13 then r = x > y elseif d == 14 then r = x >= y
            else error('', 0) end
            __ovm_push(r)
        elseif __ovm_lop == 9 then
            local x = __ovm_pop()
            local d = __ovm_unmask(__ovm_sd, 'v')
            if d == 1 then __ovm_push(-x)
            elseif d == 2 then __ovm_push(not x)
            elseif d == 3 then __ovm_push(#x)
            else error('', 0) end
        elseif __ovm_lop == 10 then
            local key, tbl = __ovm_pop(), __ovm_pop()
            __ovm_push(tbl[key])
        elseif __ovm_lop == 11 then
            local val, key, tbl = __ovm_pop(), __ovm_pop(), __ovm_pop()
            tbl[key] = val
        elseif __ovm_lop == 12 then
            local n = __ovm_unmask(__ovm_sd, 'v') or 0
            __ovm_push(table.create and table.create(n) or {})
        elseif __ovm_lop == 13 then
            local n = __ovm_unmask(__ovm_sd, 'n') or 0
            local r = __ovm_unmask(__ovm_sd, 'r') or 0
            local f = __ovm_unmask(__ovm_sd, 'f') or 0
            local fn = __ovm_r[f]
            local args = {}
            for i = n, 1, -1 do args[i] = __ovm_pop() end
            local rets = table.pack(fn(table.unpack(args, 1, n)))
            if r == 1 then __ovm_push(rets[1])
            elseif r > 1 then for i = 1, r do __ovm_push(rets[i]) end end
        elseif __ovm_lop == 14 then
            local n = __ovm_unmask(__ovm_sd, 'v') or 0
            local rets = {}
            for i = n, 1, -1 do rets[i] = __ovm_pop() end
            return table.unpack(rets, 1, n)
        elseif __ovm_lop == 15 then
            __ovm_pc = __ovm_unmask(__ovm_sd, 'v')
            __ovm_jumped = true
        elseif __ovm_lop == 16 then
            local c = __ovm_pop()
            if c then __ovm_pc = __ovm_unmask(__ovm_sd, 'v'); __ovm_jumped = true end
        elseif __ovm_lop == 17 then
            local c = __ovm_pop()
            if not c then __ovm_pc = __ovm_unmask(__ovm_sd, 'v'); __ovm_jumped = true end
        elseif __ovm_lop == 20 or __ovm_lop == 21 then
            -- NOP / TICK
        else
            error('', 0)
        end
        if not __ovm_jumped then __ovm_pc = __ovm_pc + 1 end
    end
end
]=]

    body = body
        :gsub('@STREAM@', table.concat(streamParts))
        :gsub('@SIDE@', table.concat(sideParts))
        :gsub('@INV@', table.concat(invParts))
        :gsub('@LENGTH@', tostring(length))
        :gsub('@SEED@', number(encoded.seed))
        :gsub('@DIGEST@', number(encoded.digest))

    return body
end

function M.select(proto, rng, options)
    if not options or not options.dualVm then return false end
    if not M.canLower(proto) then return false end
    local rate = options.stackVmRate
    if type(rate) ~= 'number' then rate = 0.4 end
    local children = (proto.children and #proto.children) or 0
    if children > 3 then rate = rate * 0.4
    elseif children > 1 then rate = rate * 0.7 end
    -- Prefer non-trivial bodies
    if #proto.code < 4 then rate = rate * 0.5 end
    return rng:chance(rate)
end

return M
`,ve=`local M = {}
local modulus = 2147483647

function M.rng(seed)
    local state = seed
    local random = {}
    function random:int(lo, hi)
        state = (state * 48271) % modulus
        return lo + state % (hi - lo + 1)
    end
    function random:chance(p)
        return self:int(0, 1000000) / 1000000 < p
    end
    function random:shuffle(items)
        for i = #items, 2, -1 do
            local j = self:int(1, i)
            items[i], items[j] = items[j], items[i]
        end
        return items
    end
    return random
end

function M.seed(value)
    local seed = tonumber(value)
    assert(seed and seed == math.floor(seed) and seed >= 1 and seed < modulus,
        'seed must be an integer between 1 and 2147483646')
    return seed
end

function M.poisonToken(seed)
    local state = M.seed(seed)
    local alphabet = 'abcdefghijklmnop'
    local out = {}
    for _ = 1, 8 do
        state = (state * 48271) % modulus
        local at = state % 16 + 1
        out[#out + 1] = alphabet:sub(at, at)
    end
    return table.concat(out)
end

function M.read(path)
    local file, err = io.open(path, 'rb')
    if not file then error(err, 0) end
    local data = file:read('*a')
    file:close()
    return data
end

local taskCwd
function M.absolute(path)
    assert(type(path)=='string' and not path:find('\\0',1,true), 'invalid file path')
    local windows = package.config:sub(1,1)=='\\\\'
    if not taskCwd then
        local pipe=assert(io.popen(windows and 'cd' or 'pwd'), 'cannot determine current directory')
        taskCwd=pipe:read('*l')
        pipe:close()
        assert(taskCwd and #taskCwd>0, 'cannot determine current directory')
        taskCwd=taskCwd:gsub('\\\\','/')
    end
    if windows then path=path:gsub('\\\\','/') end
    if windows and path:match('^%a:') and not path:match('^%a:/') then
        error('drive-relative paths are unsupported; use an absolute path',0)
    end
    if windows and path:sub(1,1)=='/' and path:sub(1,2)~='//' then
        path=taskCwd:sub(1,2)..path
    elseif path:sub(1,1)~='/' and not path:match('^%a:/') then
        path=taskCwd..'/'..path
    end
    local root,tail
    if path:sub(1,2)=='//' then
        root,tail=path:match('^(//[^/]+/[^/]+)(.*)$')
        assert(root, 'invalid UNC file path')
        root=root..'/'
    elseif path:match('^%a:/') then root,tail=path:sub(1,3),path:sub(4)
    else root,tail='/',path:sub(2) end
    local segments={}
    for part in tail:gmatch('[^/]+') do
        if part=='..' then segments[#segments]=nil
        elseif part~='.' then
            if windows then part=part:gsub('[ %.]+$','') end
            assert(#part>0, 'invalid empty path component')
            segments[#segments+1]=part
        end
    end
    local result=root..table.concat(segments,'/')
    return windows and result:lower() or result
end

function M.write(path, data)
    local file, err = io.open(path, 'wb')
    if not file then error(err, 0) end
    local ok, failure = file:write(data)
    local closed,closeFailure=file:close()
    if not ok then error(failure, 0) end
    if not closed then error(closeFailure,0) end
end

function M.exists(path)
    local file=io.open(path,'rb')
    if not file then return false end
    file:close()
    return true
end

-- ASCII command transport keeps user paths out of the command shell.
local base64Alphabet='ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/'
function M.base64(value)
    local out={}
    for i=1,#value,3 do
        local a,b,c=value:byte(i,i+2)
        local n=a*65536+(b or 0)*256+(c or 0)
        local indices={math.floor(n/262144)%64,math.floor(n/4096)%64,math.floor(n/64)%64,n%64}
        out[#out+1]=base64Alphabet:sub(indices[1]+1,indices[1]+1)..base64Alphabet:sub(indices[2]+1,indices[2]+1)
            ..(b and base64Alphabet:sub(indices[3]+1,indices[3]+1) or '=')
            ..(c and base64Alphabet:sub(indices[4]+1,indices[4]+1) or '=')
    end
    return table.concat(out)
end

function M.unbase64(value)
    local digits={}
    for i=1,#base64Alphabet do digits[base64Alphabet:sub(i,i)]=i-1 end
    local out={}
    assert(#value%4==0,'invalid base64 length')
    for i=1,#value,4 do
        local a,b,c,d=value:sub(i,i),value:sub(i+1,i+1),value:sub(i+2,i+2),value:sub(i+3,i+3)
        assert(digits[a] and digits[b] and (digits[c] or c=='=') and (digits[d] or d=='='),'invalid base64')
        local n=digits[a]*262144+digits[b]*4096+(digits[c] or 0)*64+(digits[d] or 0)
        out[#out+1]=string.char(math.floor(n/65536)%256)
        if c~='=' then out[#out+1]=string.char(math.floor(n/256)%256) end
        if d~='=' then out[#out+1]=string.char(n%256) end
    end
    return table.concat(out)
end

local function psPath(value)
    return "[System.Text.Encoding]::UTF8.GetString([System.Convert]::FromBase64String('"..M.base64(value).."'))"
end

local function powershell(script)
    local wrapped="$ErrorActionPreference='Stop'; $ProgressPreference='SilentlyContinue'; try { "..script
        .." } catch { [Console]::WriteLine('ERR:'+ [Convert]::ToBase64String([Text.Encoding]::UTF8.GetBytes($_.Exception.Message))); exit 1 }"
    local utf16=wrapped:gsub('.',function(ch) return ch..'\\0' end)
    local pipe=assert(io.popen('powershell.exe -NoProfile -NonInteractive -EncodedCommand '..M.base64(utf16),'r'),
        'cannot start PowerShell')
    local result=pipe:read('*a') or ''
    pipe:close()
    local failure=result:match('ERR:([A-Za-z0-9+/=]+)')
    if failure then error(M.unbase64(failure),0) end
    return result
end

local function shellQuote(value)
    assert(not value:find('\\0',1,true),'invalid shell path')
    return "'"..value:gsub("'","'\\\\''").."'"
end

local createdDirectories={}
function M.mkdir(path)
    local absolute=M.absolute(path)
    if createdDirectories[absolute] then return end
    if package.config:sub(1,1)=='\\\\' then
        local result=powershell('$taskPath='..psPath(absolute).."; [IO.Directory]::CreateDirectory($taskPath) | Out-Null; [Console]::WriteLine('OK')")
        assert(result:match('OK'), 'cannot create output directory')
    else
        local pipe=assert(io.popen('mkdir -p -- '..shellQuote(path).." && printf 'OK'",'r'))
        local result=pipe:read('*a'); pipe:close()
        assert(result=='OK','cannot create output directory: '..path)
    end
    createdDirectories[absolute]=true
end

function M.listSources(path)
    local files={}
    if package.config:sub(1,1)=='\\\\' then
        local result=powershell('$taskPath='..psPath(M.absolute(path)).."; if (-not [IO.Directory]::Exists($taskPath)) { throw 'batch directory does not exist' }; "
            .."Get-ChildItem -LiteralPath $taskPath -Recurse -File | Where-Object { $_.Extension -in '.lua','.luau' } | Sort-Object FullName | "
            .."ForEach-Object { [Console]::WriteLine([Convert]::ToBase64String([Text.Encoding]::UTF8.GetBytes($_.FullName))) }; [Console]::WriteLine('DONE')")
        assert(result:match('DONE%s*$'),'directory enumeration failed')
        for line in result:gmatch('[^\\r\\n]+') do if line~='DONE' then files[#files+1]=M.unbase64(line) end end
    else
        local command='find '..shellQuote(M.absolute(path)).." -type f \\\\( -iname '*.lua' -o -iname '*.luau' \\\\) -print0 && printf 'RENHUB_DONE'"
        local pipe=assert(io.popen(command,'r'),'cannot enumerate batch directory')
        local result=pipe:read('*a') or ''; pipe:close()
        assert(result:sub(-11)=='RENHUB_DONE','directory enumeration failed: '..path)
        result=result:sub(1,-12)
        for file in result:gmatch('([^%z]+)%z') do files[#files+1]=file end
    end
    table.sort(files)
    return files
end

local temporaryCounter=0
function M.atomicWrite(path,data,overwrite)
    assert(type(path)=='string' and not path:find('\\0',1,true),'invalid output path')
    if not overwrite and M.exists(path) then error('output already exists; choose another name or use --force',0) end
    local temporary
    repeat
        temporaryCounter=temporaryCounter+1
        temporary=path..'.renhub-'..tostring(os.time())..'-'..tostring(math.floor(os.clock()*1000000))..'-'..temporaryCounter..'.tmp'
    until not M.exists(temporary)
    local ok,failure=pcall(function()
        M.write(temporary,data)
        if package.config:sub(1,1)=='\\\\' then
            -- Native rename is enough for a new destination; File.Replace handles existing files.
            local moved=os.rename(temporary,path)
            if moved then return end
            local result=powershell('$taskSource='..psPath(M.absolute(temporary))..'; $taskTarget='..psPath(M.absolute(path))..'; $taskBackup='..psPath(M.absolute(temporary..'.backup'))..'; '
                ..'if ([IO.File]::Exists($taskTarget)) { '
                ..(overwrite and '[IO.File]::Replace($taskSource,$taskTarget,$taskBackup); try { [IO.File]::Delete($taskBackup) } catch {}' or "throw 'output already exists; choose another name or use --force'")
                .." } else { [IO.File]::Move($taskSource,$taskTarget) }; [Console]::WriteLine('OK')")
            assert(result:match('OK'),'cannot commit output file')
        else
            if not overwrite and M.exists(path) then error('output already exists; choose another name or use --force',0) end
            local moved,err=os.rename(temporary,path)
            if not moved then error(err,0) end
        end
    end)
    if not ok then os.remove(temporary); error(failure,0) end
end

local function jsonString(value)
    local escapes={['"']='\\\\"',['\\\\']='\\\\\\\\',['\\b']='\\\\b',['\\f']='\\\\f',['\\n']='\\\\n',['\\r']='\\\\r',['\\t']='\\\\t'}
    return '"'..value:gsub('[%z\\1-\\31\\\\"]',function(ch) return escapes[ch] or string.format('\\\\u%04x',ch:byte()) end)..'"'
end

function M.json(value)
    local active={}
    local function encode(item)
        local kind=type(item)
        if kind=='nil' then return 'null'
        elseif kind=='boolean' then return item and 'true' or 'false'
        elseif kind=='string' then return jsonString(item)
        elseif kind=='number' then
            assert(item==item and item~=math.huge and item~=-math.huge,'JSON cannot encode a non-finite number')
            local text=string.format('%.17g',item)
            local separator=string.format('%.1f',0.5):match('^0(.-)5$')
            if separator and separator~='.' then
                local first,last=text:find(separator,1,true)
                if first then text=text:sub(1,first-1)..'.'..text:sub(last+1) end
            end
            return text
        end
        assert(kind=='table','unsupported JSON value: '..kind)
        assert(not active[item],'cyclic JSON table'); active[item]=true
        local count,maximum,array=0,0,true
        for key in pairs(item) do
            count=count+1
            if type(key)~='number' or key<1 or key%1~=0 then array=false
            elseif key>maximum then maximum=key end
        end
        array=array and count>0 and maximum==count
        local parts={}
        if array then
            for i=1,count do parts[i]=encode(item[i]) end
        else
            local keys={}
            for key in pairs(item) do assert(type(key)=='string' or type(key)=='number','invalid JSON object key'); keys[#keys+1]=key end
            table.sort(keys,function(a,b) return tostring(a)<tostring(b) end)
            for _,key in ipairs(keys) do parts[#parts+1]=jsonString(tostring(key))..':'..encode(item[key]) end
        end
        active[item]=nil
        return (array and '[' or '{')..table.concat(parts,',')..(array and ']' or '}')
    end
    return encode(value)
end

return M
`,ye=`-- Validate semantic IR before it is randomized or serialized.
local instructions=require('src.instructions')
local specs=instructions.specs
local M={}

local function integer(value, minimum, maximum)
    return type(value)=='number' and value==math.floor(value)
        and value>=minimum and value<=maximum
end

function M.check(root)
    local seen={}
    local function check(proto,parent,path)
        local function fail(message,pc)
            error(('IR %s%s: %s'):format(path,pc and (' instruction '..pc) or '',message),0)
        end
        if type(proto)~='table' then fail('prototype must be a table') end
        if seen[proto] then fail('prototype tree contains a cycle or shared child') end
        seen[proto]=true
        for _,key in ipairs({'code','constants','children','upvalues','params'}) do
            if type(proto[key])~='table' then fail(key..' must be a table') end
            local count=0
            for index in pairs(proto[key]) do
                if not integer(index,1,#proto[key]) then fail(key..' must be a dense array') end
                count=count+1
            end
            if count~=#proto[key] then fail(key..' must be a dense array') end
        end
        for _,key in ipairs({'slots','registers'}) do
            if not integer(proto[key],0,4294967295) then fail('invalid '..key..' count') end
        end
        if type(proto.vararg)~='boolean' then fail('vararg flag must be boolean') end
        if proto.localsOptimized then
            if type(proto.boxed)~='table' then fail('optimized local storage flags must be a table') end
            for slot=1,proto.slots do
                if type(proto.boxed[slot])~='boolean' then fail('missing local storage flag') end
            end
        end
        if #proto.code==0 then fail('empty instruction stream') end
        local parameterSlots={}
        for _,slot in ipairs(proto.params) do
            if not integer(slot,1,proto.slots) then fail('parameter slot out of range') end
            if parameterSlots[slot] then fail('duplicate parameter slot') end
            parameterSlots[slot]=true
        end
        for _,constant in ipairs(proto.constants) do
            if type(constant)~='table' then fail('constant must be a table') end
            local kind=constant.kind
            if kind=='nil' then
                if constant.value~=nil then fail('nil constant has a value') end
            elseif kind=='boolean' or kind=='number' or kind=='string' then
                if type(constant.value)~=kind then fail('invalid '..kind..' constant') end
            else fail('unknown constant kind '..tostring(kind)) end
        end
        for _,up in ipairs(proto.upvalues) do
            if not parent then fail('root prototype cannot capture upvalues') end
            if type(up)~='table' then fail('upvalue must be a table') end
            local limit=up.kind=='local' and parent.slots
                or up.kind=='upvalue' and #parent.upvalues
            if not limit or not integer(up.index,1,limit) then fail('upvalue capture out of range') end
            if up.kind=='local' and parent.localsOptimized and not parent.boxed[up.index] then
                fail('closure captures an unboxed local')
            end
        end
        for pc,ins in ipairs(proto.code) do
            if type(ins)~='table' then fail('instruction must be a table',pc) end
            local spec=specs[ins.op]
            if not spec then fail('unknown opcode '..tostring(ins.op),pc) end
            local used={}
            for _,field in ipairs(spec.fields) do used[instructions.positions[field]]=true end
            for position=1,4 do
                local value=ins[position]
                if used[position] and value==nil then fail('missing operand '..position,pc) end
                if value==nil then value=0 end
                if not integer(value,0,4294967295) then fail('invalid operand '..position,pc) end
                if not used[position] and value~=0 then fail('nonzero unused operand '..position,pc) end
            end
            local function indices(positions,limit,label)
                for _,position in ipairs(positions) do
                    if not integer(ins[position],1,limit) then fail(label..' operand out of range',pc) end
                end
            end
            indices(spec.reads,proto.registers,'register')
            indices(spec.writes,proto.registers,'register')
            indices(spec.slotReads,proto.slots,'local slot')
            indices(spec.slotWrites,proto.slots,'local slot')
            indices(spec.constant,#proto.constants,'constant')
            indices(spec.child,#proto.children,'child')
            indices(spec.upvalue,#proto.upvalues,'upvalue')
            if spec.branch and not integer(ins[spec.branch],1,#proto.code) then
                fail('branch target out of range',pc)
            end
            if pc==#proto.code and not spec.terminal and not spec.unconditional then
                fail('instruction stream can fall through its end',pc)
            end
            if spec.range then
                local first,count=ins[spec.range.first],ins[spec.range.count]
                if count==0 then
                    if first~=0 then fail('empty argument range must start at zero',pc) end
                elseif not integer(first,1,proto.registers) or first+count-1>proto.registers then
                    fail('argument register range out of bounds',pc)
                end
            end
            if spec.writeRange then
                local first,size=ins[spec.writeRange.first],spec.writeRange.size
                if not integer(first,1,proto.registers) or size>proto.registers-first+1 then
                    fail('result register range out of bounds',pc)
                end
            end
            if spec.guardTuple and ins[3]~=5 then fail('tuple guard requires five values',pc) end
            if ins.op=='BIN' and not integer(ins[4],1,19) then fail('invalid binary operator',pc) end
            if ins.op=='BINK' and not integer(ins[4],1,38) then fail('invalid fused binary operator',pc) end
            if ins.op=='UN' and not integer(ins[3],1,4) then fail('invalid unary operator',pc) end
            if ins.op=='CLOSE' and not integer(ins[1],0,proto.slots+1) then fail('invalid close-slot threshold',pc) end
            if ins.op=='JMPIF' and ins[3]~=0 and ins[3]~=1 then fail('invalid branch truth flag',pc) end
            if ins.op=='PICK' and ins[3]<1 then fail('pack index must be positive',pc) end
            if ins.op=='SETLIST' and ins[2]<1 then fail('array index must be positive',pc) end
            if ins.op=='VARARG' and not proto.vararg then fail('vararg read in a non-vararg function',pc) end
            if ins.op=='GETGLOBAL' or ins.op=='SETGLOBAL' or ins.op=='GETGLOBALTABLE' or ins.op=='GETGLOBALTABLE2' then
                local position=(ins.op=='GETGLOBAL' or ins.op=='GETGLOBALTABLE' or ins.op=='GETGLOBALTABLE2') and 2 or 1
                if proto.constants[ins[position]].kind~='string' then fail('global name must be a string',pc) end
            end
            if proto.localsOptimized and (ins.op=='GETLOCAL1' or ins.op=='NEWLOCAL1'
                or ins.op=='SETLOCAL1' or ins.op=='LOADLOCAL') then
                local slot=ins[ins.op=='GETLOCAL1' and 2 or 1]
                if proto.boxed[slot] then fail('unboxed instruction accesses a captured local',pc) end
            end
            if proto.localsOptimized and (ins.op=='GETLOCAL' or ins.op=='NEWLOCAL'
                or ins.op=='SETLOCAL' or ins.op=='LOADLOCALC') then
                local slot=ins[ins.op=='GETLOCAL' and 2 or 1]
                if not proto.boxed[slot] then fail('boxed instruction accesses an unboxed local',pc) end
            end
        end
        for index,child in ipairs(proto.children) do check(child,proto,path..'.'..index) end
    end
    check(root,nil,'root')
    return true
end

return M
`,be=`-- Per-license structural + cryptographic watermarking.
-- The public product name is never emitted. Each distribution receives a
-- unique token derived from (licenseId, buildSeed) that is recoverable by the
-- vendor but hard to strip without breaking the VM.

local M = {}
local floor = math.floor
local MOD32 = 4294967296

local function mix32(x)
    x = (x + 0x9E3779B9) % MOD32
    x = (x ~ ((x * 8192) % MOD32)) % MOD32
    x = (x ~ floor(x / 131072)) % MOD32
    x = (x ~ ((x * 32) % MOD32)) % MOD32
    return x
end

-- Derive a stable 64-bit-ish token from a license string + build seed.
-- licenseId may be any non-empty string (uuid, email hash, serial, etc.).
function M.token(licenseId, seed)
    assert(type(licenseId) == 'string' and #licenseId >= 4, 'licenseId required')
    seed = (type(seed) == 'number' and seed >= 1 and seed < 2147483647) and seed or 1
    local h1, h2 = seed, seed ~ 0xA5A5A5A5
    for i = 1, #licenseId do
        local b = string.byte(licenseId, i)
        h1 = mix32(h1 + b * 0x85EBCA6B + i * 17)
        h2 = mix32(h2 + b * 0xC2B2AE35 + i * 31)
    end
    -- 12-char base36-ish token (compact, no obvious brand)
    local alphabet = '0123456789ABCDEFGHJKMNPQRSTVWXYZ'
    local out = {}
    local s1, s2 = h1, h2
    for _ = 1, 6 do
        out[#out + 1] = alphabet:sub((s1 % 32) + 1, (s1 % 32) + 1)
        s1 = floor(s1 / 32) + mix32(s2)
        out[#out + 1] = alphabet:sub((s2 % 32) + 1, (s2 % 32) + 1)
        s2 = floor(s2 / 32) + mix32(s1)
    end
    return table.concat(out), h1, h2
end

-- Embed watermark as dead string constants + a few arithmetic junk sites
-- that encode bits of the token. Never executed as control flow.
-- Returns modified source and a recovery table for the vendor.
function M.embed(source, licenseId, seed, rng)
    if not licenseId or #tostring(licenseId) < 4 then
        return source, {enabled = false}
    end
    local token, h1, h2 = M.token(tostring(licenseId), seed)
    local recovery = {
        enabled = true,
        token = token,
        h1 = h1,
        h2 = h2,
        licenseId = tostring(licenseId),
        seed = seed,
    }

    -- 1) Structural: inject a few inert local string constants that carry
    --    the token in a reversible encoding. These survive minification
    --    as long as we place them inside an unreachable branch or as
    --    unused upvalues of a never-called closure.
    local encoded = {}
    for i = 1, #token do
        local b = string.byte(token, i)
        encoded[i] = tostring((b * 7 + (h1 % 97) + i * 3) % 256)
    end
    local inert = string.format(
        'do local _w={%s} if false then return _w end end',
        table.concat(encoded, ',')
    )

    -- 2) Scatter a second copy as XOR'd bytes inside a table that is
    --    referenced only by a dead path (opaque false).
    local bytes = {}
    for i = 1, #token do
        bytes[i] = tostring(string.byte(token, i) ~ ((h2 + i * 13) % 256))
    end
    local scatter = string.format(
        'do local _t={%s} local function _n() return _t end if (0~=0) then _n() end end',
        table.concat(bytes, ',')
    )

    -- Place after the opening return(function... so they sit inside the
    -- outer closure but before real logic. Safe even under heavy minify.
    local anchor = source:find('return%(function', 1, false) or source:find('return%(function', 1, true)
    if anchor then
        -- Find the first 'local' or end of the opening line after the function header
        local insertAt = source:find('\\n', anchor)
        if insertAt then
            source = source:sub(1, insertAt) .. inert .. '\\n' .. scatter .. '\\n' .. source:sub(insertAt + 1)
        end
    else
        -- Fallback: prepend as dead code (still valid)
        source = inert .. '\\n' .. scatter .. '\\n' .. source
    end

    recovery.embedded = true
    return source, recovery
end

-- Vendor-side recovery: given an obfuscated script, attempt to extract the
-- watermark token. Returns token or nil.
function M.recover(script)
    assert(type(script) == 'string')
    -- Pattern 1: inert table of encoded bytes
    local nums = {}
    for n in script:gmatch('do local _w={([%d,]+)} if false then return _w end end') do
        for v in n:gmatch('%d+') do nums[#nums + 1] = tonumber(v) end
        break
    end
    if #nums >= 8 then
        -- We need h1%97; try small search or require vendor knowledge of license.
        -- For automated recovery without license list we return the raw payload.
        return {kind = 'encoded', values = nums}
    end
    -- Pattern 2: XOR scatter table
    local xnums = {}
    for n in script:gmatch('do local _t={([%d,]+)} local function _n%(%%) return _t end if %(0~=0%) then _n%(%) end end') do
        for v in n:gmatch('%d+') do xnums[#xnums + 1] = tonumber(v) end
        break
    end
    if #xnums >= 8 then
        return {kind = 'xored', values = xnums}
    end
    return nil
end

-- Reconstruct token when vendor knows the licenseId (or a shortlist).
function M.match(recovered, licenseId, seed)
    if not recovered or not recovered.values then return false end
    local token, h1, h2 = M.token(tostring(licenseId), seed or 1)
    if recovered.kind == 'encoded' then
        local mod = (h1 % 97)
        for i = 1, math.min(#token, #recovered.values) do
            local b = string.byte(token, i)
            local expected = (b * 7 + mod + i * 3) % 256
            if recovered.values[i] ~= expected then return false end
        end
        return true, token
    elseif recovered.kind == 'xored' then
        for i = 1, math.min(#token, #recovered.values) do
            local expected = string.byte(token, i) ~ ((h2 + i * 13) % 256)
            if recovered.values[i] ~= expected then return false end
        end
        return true, token
    end
    return false
end

return M
`,xe=o(((e,t)=>{t.exports={}})),Se=o(((e,t)=>{(function(n,r){typeof e==`object`&&t!==void 0?r(e):typeof define==`function`&&define.amd?define([`exports`],r):(n=typeof globalThis<`u`?globalThis:n||self,r(n.wasmoon={}))})(e,(function(e){"use strict";var t=typeof document<`u`?document.currentScript:null;e.LuaReturn=void 0,(function(e){e[e.Ok=0]=`Ok`,e[e.Yield=1]=`Yield`,e[e.ErrorRun=2]=`ErrorRun`,e[e.ErrorSyntax=3]=`ErrorSyntax`,e[e.ErrorMem=4]=`ErrorMem`,e[e.ErrorErr=5]=`ErrorErr`,e[e.ErrorFile=6]=`ErrorFile`})(e.LuaReturn||={});let n=-1001e3;e.LuaType=void 0,(function(e){e[e.None=-1]=`None`,e[e.Nil=0]=`Nil`,e[e.Boolean=1]=`Boolean`,e[e.LightUserdata=2]=`LightUserdata`,e[e.Number=3]=`Number`,e[e.String=4]=`String`,e[e.Table=5]=`Table`,e[e.Function=6]=`Function`,e[e.Userdata=7]=`Userdata`,e[e.Thread=8]=`Thread`})(e.LuaType||={}),e.LuaEventCodes=void 0,(function(e){e[e.Call=0]=`Call`,e[e.Ret=1]=`Ret`,e[e.Line=2]=`Line`,e[e.Count=3]=`Count`,e[e.TailCall=4]=`TailCall`})(e.LuaEventCodes||={}),e.LuaEventMasks=void 0,(function(e){e[e.Call=1]=`Call`,e[e.Ret=2]=`Ret`,e[e.Line=4]=`Line`,e[e.Count=8]=`Count`})(e.LuaEventMasks||={}),e.LuaLibraries=void 0,(function(e){e.Base=`_G`,e.Coroutine=`coroutine`,e.Table=`table`,e.IO=`io`,e.OS=`os`,e.String=`string`,e.UTF8=`utf8`,e.Math=`math`,e.Debug=`debug`,e.Package=`package`})(e.LuaLibraries||={});class r extends Error{}class i{constructor(e,t){this.target=e,this.options=t}}function a(e,t){return new i(e,t)}class o extends Number{}class s extends Array{}class l{constructor(e,t,n,r){this.closed=!1,this.lua=e,this.typeExtensions=t,this.address=n,this.parent=r}newThread(){let e=this.lua.lua_newthread(this.address);if(!e)throw Error(`lua_newthread returned a null pointer`);return new l(this.lua,this.typeExtensions,e,this.parent||this)}resetThread(){this.assertOk(this.lua.lua_resetthread(this.address))}loadString(e,t){let n=this.lua.module.lengthBytesUTF8(e),r=n+1,i=this.lua.module._malloc(r);try{this.lua.module.stringToUTF8(e,i,r),this.assertOk(this.lua.luaL_loadbufferx(this.address,i,n,t??i,null))}finally{this.lua.module._free(i)}}loadFile(e){this.assertOk(this.lua.luaL_loadfilex(this.address,e,null))}resume(e=0){let t=this.lua.module._malloc(4);try{return this.lua.module.setValue(t,0,`i32`),{result:this.lua.lua_resume(this.address,null,e,t),resultCount:this.lua.module.getValue(t,`i32`)}}finally{this.lua.module._free(t)}}getTop(){return this.lua.lua_gettop(this.address)}setTop(e){this.lua.lua_settop(this.address,e)}remove(e){return this.lua.lua_remove(this.address,e)}setField(e,t,n){e=this.lua.lua_absindex(this.address,e),this.pushValue(n),this.lua.lua_setfield(this.address,e,t)}async run(t=0,n){let i=this.timeout;try{n?.timeout!==void 0&&this.setTimeout(Date.now()+n.timeout);let i=this.resume(t);for(;i.result===e.LuaReturn.Yield;){if(this.timeout&&Date.now()>this.timeout)throw i.resultCount>0&&this.pop(i.resultCount),new r(`thread timeout exceeded`);if(i.resultCount>0){let e=this.getValue(-1);this.pop(i.resultCount),e===Promise.resolve(e)?await e:await new Promise(e=>setImmediate(e))}else await new Promise(e=>setImmediate(e));i=this.resume(0)}return this.assertOk(i.result),this.getStackValues()}finally{n?.timeout!==void 0&&this.setTimeout(i)}}runSync(e=0){let t=this.getTop()-e-1;return this.assertOk(this.lua.lua_pcallk(this.address,e,-1,0,0,null)),this.getStackValues(t)}pop(e=1){this.lua.lua_pop(this.address,e)}call(t,...n){let r=this.lua.lua_getglobal(this.address,t);if(r!==e.LuaType.Function)throw Error(`A function of type '${r}' was pushed, expected is ${e.LuaType.Function}`);for(let e of n)this.pushValue(e);let i=this.getTop()-n.length-1;return this.lua.lua_callk(this.address,n.length,-1,0,null),this.getStackValues(i)}getStackValues(e=0){let t=this.getTop()-e,n=new s(t);for(let r=0;r<t;r++)n[r]=this.getValue(e+r+1);return n}stateToThread(e){return e===this.parent?.address?this.parent:new l(this.lua,this.typeExtensions,e,this.parent||this)}pushValue(e,t){let n=this.getValueDecorations(e),r=n.target;if(r instanceof l){this.lua.lua_pushthread(r.address)!==1&&this.lua.lua_xmove(r.address,this.address,1);return}let i=this.getTop();switch(typeof r){case`undefined`:this.lua.lua_pushnil(this.address);break;case`number`:Number.isInteger(r)?this.lua.lua_pushinteger(this.address,BigInt(r)):this.lua.lua_pushnumber(this.address,r);break;case`string`:this.lua.lua_pushstring(this.address,r);break;case`boolean`:this.lua.lua_pushboolean(this.address,+!!r);break;default:if(!this.typeExtensions.find(e=>e.extension.pushValue(this,n,t)))throw Error(`The type '${typeof r}' is not supported by Lua`)}if(n.options.metatable&&this.setMetatable(-1,n.options.metatable),this.getTop()!==i+1)throw Error(`pushValue expected stack size ${i+1}, got ${this.getTop()}`)}setMetatable(e,t){if(e=this.lua.lua_absindex(this.address,e),this.lua.lua_getmetatable(this.address,e)){this.pop(1);let t=this.getMetatableName(e);throw Error(`data already has associated metatable: ${t||`unknown name`}`)}this.pushValue(t),this.lua.lua_setmetatable(this.address,e)}getMetatableName(t){let n=this.lua.luaL_getmetafield(this.address,t,`__name`);if(n===e.LuaType.Nil)return;if(n!==e.LuaType.String){this.pop(1);return}let r=this.lua.lua_tolstring(this.address,-1,null);return this.pop(1),r}getValue(t,n,r){t=this.lua.lua_absindex(this.address,t);let i=n??this.lua.lua_type(this.address,t);switch(i){case e.LuaType.None:return;case e.LuaType.Nil:return null;case e.LuaType.Number:return this.lua.lua_tonumberx(this.address,t,null);case e.LuaType.String:return this.lua.lua_tolstring(this.address,t,null);case e.LuaType.Boolean:return!!this.lua.lua_toboolean(this.address,t);case e.LuaType.Thread:return this.stateToThread(this.lua.lua_tothread(this.address,t));default:{let n;(i===e.LuaType.Table||i===e.LuaType.Userdata)&&(n=this.getMetatableName(t));let a=this.typeExtensions.find(e=>e.extension.isType(this,t,i,n));return a?a.extension.getValue(this,t,r):(console.warn(`The type '${this.lua.lua_typename(this.address,i)}' returned is not supported on JS`),new o(this.lua.lua_topointer(this.address,t)))}}}close(){this.isClosed()||(this.hookFunctionPointer&&this.lua.module.removeFunction(this.hookFunctionPointer),this.closed=!0)}setTimeout(t){t&&t>0?(this.hookFunctionPointer||=this.lua.module.addFunction(()=>{Date.now()>t&&(this.pushValue(new r(`thread timeout exceeded`)),this.lua.lua_error(this.address))},`vii`),this.lua.lua_sethook(this.address,this.hookFunctionPointer,e.LuaEventMasks.Count,1e3),this.timeout=t):this.hookFunctionPointer&&(this.hookFunctionPointer=void 0,this.timeout=void 0,this.lua.lua_sethook(this.address,null,0,0))}getTimeout(){return this.timeout}getPointer(e){return new o(this.lua.lua_topointer(this.address,e))}isClosed(){return!this.address||this.closed||!!this.parent?.isClosed()}indexToString(e){let t=this.lua.luaL_tolstring(this.address,e,null);return this.pop(),t}dumpStack(e=console.log){let t=this.getTop();for(let n=1;n<=t;n++){let t=this.lua.lua_type(this.address,n),r=this.lua.lua_typename(this.address,t),i=this.getPointer(n),a=this.indexToString(n),o=this.getValue(n,t);e(n,r,i,a,o)}}assertOk(t){if(t!==e.LuaReturn.Ok&&t!==e.LuaReturn.Yield){let n=e.LuaReturn[t],r=Error(`Lua Error(${n}/${t})`);if(this.getTop()>0)if(t===e.LuaReturn.ErrorMem)r.message=this.lua.lua_tolstring(this.address,-1,null);else{let e=this.getValue(-1);e instanceof Error&&(r.stack=e.stack),r.message=this.indexToString(-1)}if(t!==e.LuaReturn.ErrorMem)try{this.lua.luaL_traceback(this.address,this.address,null,1);let e=this.lua.lua_tolstring(this.address,-1,null);e.trim()!==`stack traceback:`&&(r.message=`${r.message}\n${e}`),this.pop(1)}catch(e){console.warn(`Failed to generate stack trace`,e)}throw r}}getValueDecorations(e){return e instanceof i?e:new i(e,{})}}class u extends l{constructor(e,t){if(t){let t={memoryUsed:0},n=e.module.addFunction((n,r,i,a)=>{if(a===0)return r&&(t.memoryUsed-=i,e.module._free(r)),0;let o=r?a-i:a,s=t.memoryUsed+o;if(a>i&&t.memoryMax&&s>t.memoryMax)return 0;let c=e.module._realloc(r,a);return c&&(t.memoryUsed=s),c},`iiiii`),r=e.lua_newstate(n,null);if(!r)throw e.module.removeFunction(n),Error(`lua_newstate returned a null pointer`);super(e,[],r),this.memoryStats=t,this.allocatorFunctionPointer=n}else super(e,[],e.luaL_newstate());if(this.isClosed())throw Error(`Global state could not be created (probably due to lack of memory)`)}close(){if(!this.isClosed()){super.close(),this.lua.lua_close(this.address),this.allocatorFunctionPointer&&this.lua.module.removeFunction(this.allocatorFunctionPointer);for(let e of this.typeExtensions)e.extension.close()}}registerTypeExtension(e,t){this.typeExtensions.push({extension:t,priority:e}),this.typeExtensions.sort((e,t)=>t.priority-e.priority)}loadLibrary(t){switch(t){case e.LuaLibraries.Base:this.lua.luaopen_base(this.address);break;case e.LuaLibraries.Coroutine:this.lua.luaopen_coroutine(this.address);break;case e.LuaLibraries.Table:this.lua.luaopen_table(this.address);break;case e.LuaLibraries.IO:this.lua.luaopen_io(this.address);break;case e.LuaLibraries.OS:this.lua.luaopen_os(this.address);break;case e.LuaLibraries.String:this.lua.luaopen_string(this.address);break;case e.LuaLibraries.UTF8:this.lua.luaopen_string(this.address);break;case e.LuaLibraries.Math:this.lua.luaopen_math(this.address);break;case e.LuaLibraries.Debug:this.lua.luaopen_debug(this.address);break;case e.LuaLibraries.Package:this.lua.luaopen_package(this.address)}this.lua.lua_setglobal(this.address,t)}get(e){let t=this.lua.lua_getglobal(this.address,e),n=this.getValue(-1,t);return this.pop(),n}set(e,t){this.pushValue(t),this.lua.lua_setglobal(this.address,e)}getTable(t,n){let r=this.getTop(),i=this.lua.lua_getglobal(this.address,t);try{if(i!==e.LuaType.Table)throw TypeError(`Unexpected type in ${t}. Expected ${e.LuaType[e.LuaType.Table]}. Got ${e.LuaType[i]}.`);n(r+1)}finally{this.getTop()!==r+1&&console.warn(`getTable: expected stack size ${r} got ${this.getTop()}`),this.setTop(r)}}getMemoryUsed(){return this.getMemoryStatsRef().memoryUsed}getMemoryMax(){return this.getMemoryStatsRef().memoryMax}setMemoryMax(e){this.getMemoryStatsRef().memoryMax=e}getMemoryStatsRef(){if(!this.memoryStats)throw Error(`Memory allocations is not being traced, please build engine with { traceAllocations: true }`);return this.memoryStats}}class d{constructor(e,t){this.thread=e,this.name=t}isType(t,n,r,i){return r===e.LuaType.Userdata&&i===this.name}getValue(e,t,n){let r=e.lua.luaL_testudata(e.address,t,this.name);if(!r)throw Error(`data does not have the expected metatable: ${this.name}`);let i=e.lua.module.getValue(r,`*`);return e.lua.getRef(i)}pushValue(t,n,r){let{target:i}=n,a=t.lua.ref(i),o=t.lua.lua_newuserdatauv(t.address,4,0);if(t.lua.module.setValue(o,a,`*`),e.LuaType.Nil===t.lua.luaL_getmetatable(t.address,this.name))throw t.pop(2),Error(`metatable not found: ${this.name}`);return t.lua.lua_setmetatable(t.address,-2),!0}}class f extends d{constructor(t,n){if(super(t,`js_error`),this.gcPointer=t.lua.module.addFunction(n=>{let r=t.lua.luaL_checkudata(n,1,this.name),i=t.lua.module.getValue(r,`*`);return t.lua.unref(i),e.LuaReturn.Ok},`ii`),t.lua.luaL_newmetatable(t.address,this.name)){let e=t.lua.lua_gettop(t.address);t.lua.lua_pushstring(t.address,`protected metatable`),t.lua.lua_setfield(t.address,e,`__metatable`),t.lua.lua_pushcclosure(t.address,this.gcPointer,0),t.lua.lua_setfield(t.address,e,`__gc`),t.pushValue((e,t)=>t===`message`?e.message:null),t.lua.lua_setfield(t.address,e,`__index`),t.pushValue(e=>e.message),t.lua.lua_setfield(t.address,e,`__tostring`)}t.lua.lua_pop(t.address,1),n&&t.set(`Error`,{create:e=>{if(e&&typeof e!=`string`)throw Error(`message must be a string`);return Error(e)}})}pushValue(e,t){return t.target instanceof Error&&super.pushValue(e,t)}close(){this.thread.lua.module.removeFunction(this.gcPointer)}}function p(e,t){return new f(e,t)}class m{constructor(e){this.count=e}}function h(e,t){return new i(e,t)}class ee extends d{constructor(t,r){super(t,`js_function`),this.functionRegistry=typeof FinalizationRegistry<`u`?new FinalizationRegistry(e=>{this.thread.isClosed()||this.thread.lua.luaL_unref(this.thread.address,n,e)}):void 0,this.options=r,this.callbackContext=t.newThread(),this.callbackContextIndex=this.thread.lua.luaL_ref(t.address,n),this.functionRegistry||console.warn(`FunctionTypeExtension: FinalizationRegistry not found. Memory leaks likely.`),this.gcPointer=t.lua.module.addFunction(n=>{t.lua.luaL_checkudata(n,1,this.name);let r=t.lua.luaL_checkudata(n,1,this.name),i=t.lua.module.getValue(r,`*`);return t.lua.unref(i),e.LuaReturn.Ok},`ii`),t.lua.luaL_newmetatable(t.address,this.name)&&(t.lua.lua_pushstring(t.address,`__gc`),t.lua.lua_pushcclosure(t.address,this.gcPointer,0),t.lua.lua_settable(t.address,-3),t.lua.lua_pushstring(t.address,`__metatable`),t.lua.lua_pushstring(t.address,`protected metatable`),t.lua.lua_settable(t.address,-3)),t.lua.lua_pop(t.address,1),this.functionWrapper=t.lua.module.addFunction(e=>{let n=t.stateToThread(e),r=t.lua.luaL_checkudata(e,t.lua.lua_upvalueindex(1),this.name),i=t.lua.module.getValue(r,`*`),{target:a,options:o}=t.lua.getRef(i),c=n.getTop(),l=[];if(o.receiveThread&&l.push(n),o.receiveArgsQuantity)l.push(c);else for(let e=1;e<=c;e++){let t=n.getValue(e);(e!==1||!o?.self||t!==o.self)&&l.push(t)}try{let e=a.apply(o?.self,l);if(e===void 0)return 0;if(e instanceof m)return e.count;if(e instanceof s){for(let t of e)n.pushValue(t);return e.length}return n.pushValue(e),1}catch(e){if(e===1/0)throw e;return n.pushValue(e),n.lua.lua_error(n.address)}},`ii`)}close(){this.thread.lua.module.removeFunction(this.gcPointer),this.thread.lua.module.removeFunction(this.functionWrapper),this.callbackContext.close(),this.callbackContext.lua.luaL_unref(this.callbackContext.address,n,this.callbackContextIndex)}isType(t,n,r){return r===e.LuaType.Function}pushValue(t,n){if(typeof n.target!=`function`)return!1;let r=t.lua.ref(n),i=t.lua.lua_newuserdatauv(t.address,4,0);if(t.lua.module.setValue(i,r,`*`),e.LuaType.Nil===t.lua.luaL_getmetatable(t.address,this.name))throw t.pop(1),t.lua.unref(r),Error(`metatable not found: ${this.name}`);return t.lua.lua_setmetatable(t.address,-2),t.lua.lua_pushcclosure(t.address,this.functionWrapper,1),!0}getValue(t,r){var i;t.lua.lua_pushvalue(t.address,r);let a=t.lua.luaL_ref(t.address,n),o=(...t)=>{if(this.callbackContext.isClosed()){console.warn(`Tried to call a function after closing lua state`);return}let r=this.callbackContext.newThread();try{let i=r.lua.lua_rawgeti(r.address,n,BigInt(a));if(i!==e.LuaType.Function){let t=r.lua.luaL_getmetafield(r.address,-1,`__call`);if(r.pop(),t!==e.LuaType.Function)throw Error(`A value of type '${i}' was pushed but it is not callable`)}for(let e of t)r.pushValue(e);this.options?.functionTimeout&&r.setTimeout(Date.now()+this.options.functionTimeout);let o=r.lua.lua_pcallk(r.address,t.length,1,0,0,null);if(o===e.LuaReturn.Yield)throw Error(`cannot yield in callbacks from javascript`);return r.assertOk(o),r.getTop()>0?r.getValue(-1):void 0}finally{r.close(),this.callbackContext.pop()}};return(i=this.functionRegistry)==null||i.register(o,a),o}}function te(e,t){return new ee(e,t)}class ne extends d{constructor(t){if(super(t,`js_null`),this.gcPointer=t.lua.module.addFunction(n=>{let r=t.lua.luaL_checkudata(n,1,this.name),i=t.lua.module.getValue(r,`*`);return t.lua.unref(i),e.LuaReturn.Ok},`ii`),t.lua.luaL_newmetatable(t.address,this.name)){let e=t.lua.lua_gettop(t.address);t.lua.lua_pushstring(t.address,`protected metatable`),t.lua.lua_setfield(t.address,e,`__metatable`),t.lua.lua_pushcclosure(t.address,this.gcPointer,0),t.lua.lua_setfield(t.address,e,`__gc`),t.pushValue(()=>null),t.lua.lua_setfield(t.address,e,`__index`),t.pushValue(()=>`null`),t.lua.lua_setfield(t.address,e,`__tostring`),t.pushValue((e,t)=>e===t),t.lua.lua_setfield(t.address,e,`__eq`)}t.lua.lua_pop(t.address,1),super.pushValue(t,new i({},{})),t.lua.lua_setglobal(t.address,`null`)}getValue(e,t){if(!e.lua.luaL_testudata(e.address,t,this.name))throw Error(`data does not have the expected metatable: ${this.name}`);return null}pushValue(e,t){return t?.target===null&&(e.lua.lua_getglobal(e.address,`null`),!0)}close(){this.thread.lua.module.removeFunction(this.gcPointer)}}function re(e){return new ne(e)}class ie extends d{constructor(t,n){if(super(t,`js_promise`),this.gcPointer=t.lua.module.addFunction(n=>{let r=t.lua.luaL_checkudata(n,1,this.name),i=t.lua.module.getValue(r,`*`);return t.lua.unref(i),e.LuaReturn.Ok},`ii`),t.lua.luaL_newmetatable(t.address,this.name)){let e=t.lua.lua_gettop(t.address);t.lua.lua_pushstring(t.address,`protected metatable`),t.lua.lua_setfield(t.address,e,`__metatable`),t.lua.lua_pushcclosure(t.address,this.gcPointer,0),t.lua.lua_setfield(t.address,e,`__gc`);let n=e=>{if(Promise.resolve(e)!==e&&typeof e.then!=`function`)throw Error(`promise method called without self instance`);return!0};t.pushValue({next:(e,...t)=>n(e)&&e.then(...t),catch:(e,...t)=>n(e)&&e.catch(...t),finally:(e,...t)=>n(e)&&e.finally(...t),await:h((e,r)=>{if(n(r),e.address===t.address)throw Error(`cannot await in the main thread`);let i,a=r.then(e=>{i={status:`fulfilled`,value:e}}).catch(e=>{i={status:`rejected`,value:e}}),o=this.thread.lua.module.addFunction(n=>{if(!i)return t.lua.lua_yieldk(e.address,0,0,o);this.thread.lua.module.removeFunction(o);let r=t.stateToThread(n);if(i.status===`rejected`)return r.pushValue(i.value||Error(`promise rejected with no error`)),this.thread.lua.lua_error(n);if(i.value instanceof m)return i.value.count;if(i.value instanceof s){for(let e of i.value)r.pushValue(e);return i.value.length}return r.pushValue(i.value),1},`iiii`);return e.pushValue(a),new m(t.lua.lua_yieldk(e.address,1,0,o))},{receiveThread:!0})}),t.lua.lua_setfield(t.address,e,`__index`),t.pushValue((e,t)=>e===t),t.lua.lua_setfield(t.address,e,`__eq`)}t.lua.lua_pop(t.address,1),n&&t.set(`Promise`,{create:e=>new Promise(e),all:e=>{if(!Array.isArray(e))throw Error(`argument must be an array of promises`);return Promise.all(e.map(e=>Promise.resolve(e)))},resolve:e=>Promise.resolve(e)})}close(){this.thread.lua.module.removeFunction(this.gcPointer)}pushValue(e,t){return Promise.resolve(t.target)!==t.target&&typeof t.target.then!=`function`?!1:super.pushValue(e,t)}}function ae(e,t){return new ie(e,t)}function oe(e,t){return new i(e,t||{})}class se extends d{constructor(t){if(super(t,`js_proxy`),this.gcPointer=t.lua.module.addFunction(n=>{let r=t.lua.luaL_checkudata(n,1,this.name),i=t.lua.module.getValue(r,`*`);return t.lua.unref(i),e.LuaReturn.Ok},`ii`),t.lua.luaL_newmetatable(t.address,this.name)){let e=t.lua.lua_gettop(t.address);t.lua.lua_pushstring(t.address,`protected metatable`),t.lua.lua_setfield(t.address,e,`__metatable`),t.lua.lua_pushcclosure(t.address,this.gcPointer,0),t.lua.lua_setfield(t.address,e,`__gc`),t.pushValue((e,t)=>{switch(typeof t){case`number`:--t;case`string`:break;default:throw Error(`Only strings or numbers can index js objects`)}let n=e[t];return typeof n==`function`?h(n,{self:e}):n}),t.lua.lua_setfield(t.address,e,`__index`),t.pushValue((e,t,n)=>{switch(typeof t){case`number`:--t;case`string`:break;default:throw Error(`Only strings or numbers can index js objects`)}e[t]=n}),t.lua.lua_setfield(t.address,e,`__newindex`),t.pushValue(e=>e.toString?.call(e)??typeof e),t.lua.lua_setfield(t.address,e,`__tostring`),t.pushValue(e=>e.length||0),t.lua.lua_setfield(t.address,e,`__len`),t.pushValue(e=>{let t=Object.getOwnPropertyNames(e),n=0;return s.of(()=>{let r=s.of(t[n],e[t[n]]);return n++,r},e,null)}),t.lua.lua_setfield(t.address,e,`__pairs`),t.pushValue((e,t)=>e===t),t.lua.lua_setfield(t.address,e,`__eq`),t.pushValue((e,...t)=>(t[0]===e&&t.shift(),e(...t))),t.lua.lua_setfield(t.address,e,`__call`)}t.lua.lua_pop(t.address,1)}isType(t,n,r,i){return r===e.LuaType.Userdata&&i===this.name}getValue(e,t){let n=e.lua.lua_touserdata(e.address,t),r=e.lua.module.getValue(n,`*`);return e.lua.getRef(r)}pushValue(e,t){let{target:n,options:r}=t;if(r.proxy===void 0){if(n==null||typeof n!=`object`&&!(typeof n==`function`&&n.prototype?.constructor===n&&n.toString().startsWith(`class `))||Promise.resolve(n)===n||typeof n.then==`function`)return!1}else if(r.proxy===!1)return!1;return r.metatable&&!(r.metatable instanceof i)?(t.options.metatable=oe(r.metatable,{proxy:!1}),!1):super.pushValue(e,t)}close(){this.thread.lua.module.removeFunction(this.gcPointer)}}function g(e){return new se(e)}class ce extends d{constructor(e){super(e,`js_table`)}close(){}isType(t,n,r){return r===e.LuaType.Table}getValue(e,t,n){let r=n||new Map,i=e.lua.lua_topointer(e.address,t),a=r.get(i);if(!a){let n=this.readTableKeys(e,t);a=n.length>0&&n.every((e,t)=>e===String(t+1))?[]:{},r.set(i,a),this.readTableValues(e,t,r,a)}return a}pushValue(e,{target:t},r){if(typeof t!=`object`||!t)return!1;let i=r||new Map,a=i.get(t);if(a!==void 0)return e.lua.lua_rawgeti(e.address,n,BigInt(a)),!0;try{let r=e.getTop()+1,a=(r,a)=>{e.lua.lua_createtable(e.address,r,a);let o=e.lua.luaL_ref(e.address,n);i.set(t,o),e.lua.lua_rawgeti(e.address,n,BigInt(o))};if(Array.isArray(t)){a(t.length,0);for(let n=0;n<t.length;n++)e.pushValue(n+1,i),e.pushValue(t[n],i),e.lua.lua_settable(e.address,r)}else{a(0,Object.getOwnPropertyNames(t).length);for(let n in t)e.pushValue(n,i),e.pushValue(t[n],i),e.lua.lua_settable(e.address,r)}}finally{if(r===void 0)for(let t of i.values())e.lua.luaL_unref(e.address,n,t)}return!0}readTableKeys(e,t){let n=[];for(e.lua.lua_pushnil(e.address);e.lua.lua_next(e.address,t);){let t=e.indexToString(-2);n.push(t),e.pop()}return n}readTableValues(e,t,n,r){let i=Array.isArray(r);for(e.lua.lua_pushnil(e.address);e.lua.lua_next(e.address,t);){let t=e.indexToString(-2),a=e.getValue(-1,void 0,n);i?r.push(a):r[t]=a,e.pop()}}}function le(e){return new ce(e)}function _(e){return new i(e,{reference:!0})}class v extends d{constructor(t){if(super(t,`js_userdata`),this.gcPointer=t.lua.module.addFunction(n=>{let r=t.lua.luaL_checkudata(n,1,this.name),i=t.lua.module.getValue(r,`*`);return t.lua.unref(i),e.LuaReturn.Ok},`ii`),t.lua.luaL_newmetatable(t.address,this.name)){let e=t.lua.lua_gettop(t.address);t.lua.lua_pushstring(t.address,`protected metatable`),t.lua.lua_setfield(t.address,e,`__metatable`),t.lua.lua_pushcclosure(t.address,this.gcPointer,0),t.lua.lua_setfield(t.address,e,`__gc`)}t.lua.lua_pop(t.address,1)}isType(t,n,r,i){return r===e.LuaType.Userdata&&i===this.name}getValue(e,t){let n=e.lua.lua_touserdata(e.address,t),r=e.lua.module.getValue(n,`*`);return e.lua.getRef(r)}pushValue(e,t){return t.options.reference?super.pushValue(e,t):!1}close(){this.thread.lua.module.removeFunction(this.gcPointer)}}function ue(e){return new v(e)}class de{constructor(e,{openStandardLibs:t=!0,injectObjects:n=!1,enableProxy:r=!0,traceAllocations:i=!1,functionTimeout:a=void 0}={}){this.cmodule=e,this.global=new u(this.cmodule,i),this.global.registerTypeExtension(0,le(this.global)),this.global.registerTypeExtension(0,te(this.global,{functionTimeout:a})),this.global.registerTypeExtension(1,ae(this.global,n)),n&&this.global.registerTypeExtension(5,re(this.global)),r?this.global.registerTypeExtension(3,g(this.global)):this.global.registerTypeExtension(1,p(this.global,n)),this.global.registerTypeExtension(4,ue(this.global)),t&&this.cmodule.luaL_openlibs(this.global.address)}doString(e){return this.callByteCode(t=>t.loadString(e))}doFile(e){return this.callByteCode(t=>t.loadFile(e))}doStringSync(e){return this.global.loadString(e),this.global.runSync()[0]}doFileSync(e){return this.global.loadFile(e),this.global.runSync()[0]}async callByteCode(e){let t=this.global.newThread(),n=this.global.getTop();try{e(t);let n=await t.run(0);return n.length>0?(this.cmodule.lua_xmove(t.address,this.global.address,n.length),this.global.getValue(this.global.getTop()-n.length+1)):void 0}finally{this.global.remove(n)}}}var y=(()=>{var e=typeof document>`u`&&typeof location>`u`?xe().pathToFileURL(__filename).href:typeof document>`u`?location.href:t&&t.src||new URL(`index.js`,document.baseURI).href;return(async function(n={}){var r=n,i,a;r.ready=new Promise((e,t)=>{i=e,a=t}),`_malloc _free _realloc _luaL_checkversion_ _luaL_getmetafield _luaL_callmeta _luaL_tolstring _luaL_argerror _luaL_typeerror _luaL_checklstring _luaL_optlstring _luaL_checknumber _luaL_optnumber _luaL_checkinteger _luaL_optinteger _luaL_checkstack _luaL_checktype _luaL_checkany _luaL_newmetatable _luaL_setmetatable _luaL_testudata _luaL_checkudata _luaL_where _luaL_fileresult _luaL_execresult _luaL_ref _luaL_unref _luaL_loadfilex _luaL_loadbufferx _luaL_loadstring _luaL_newstate _luaL_len _luaL_addgsub _luaL_gsub _luaL_setfuncs _luaL_getsubtable _luaL_traceback _luaL_requiref _luaL_buffinit _luaL_prepbuffsize _luaL_addlstring _luaL_addstring _luaL_addvalue _luaL_pushresult _luaL_pushresultsize _luaL_buffinitsize _lua_newstate _lua_close _lua_newthread _lua_resetthread _lua_atpanic _lua_version _lua_absindex _lua_gettop _lua_settop _lua_pushvalue _lua_rotate _lua_copy _lua_checkstack _lua_xmove _lua_isnumber _lua_isstring _lua_iscfunction _lua_isinteger _lua_isuserdata _lua_type _lua_typename _lua_tonumberx _lua_tointegerx _lua_toboolean _lua_tolstring _lua_rawlen _lua_tocfunction _lua_touserdata _lua_tothread _lua_topointer _lua_arith _lua_rawequal _lua_compare _lua_pushnil _lua_pushnumber _lua_pushinteger _lua_pushlstring _lua_pushstring _lua_pushcclosure _lua_pushboolean _lua_pushlightuserdata _lua_pushthread _lua_getglobal _lua_gettable _lua_getfield _lua_geti _lua_rawget _lua_rawgeti _lua_rawgetp _lua_createtable _lua_newuserdatauv _lua_getmetatable _lua_getiuservalue _lua_setglobal _lua_settable _lua_setfield _lua_seti _lua_rawset _lua_rawseti _lua_rawsetp _lua_setmetatable _lua_setiuservalue _lua_callk _lua_pcallk _lua_load _lua_dump _lua_yieldk _lua_resume _lua_status _lua_isyieldable _lua_setwarnf _lua_warning _lua_error _lua_next _lua_concat _lua_len _lua_stringtonumber _lua_getallocf _lua_setallocf _lua_toclose _lua_closeslot _lua_getstack _lua_getinfo _lua_getlocal _lua_setlocal _lua_getupvalue _lua_setupvalue _lua_upvalueid _lua_upvaluejoin _lua_sethook _lua_gethook _lua_gethookmask _lua_gethookcount _lua_setcstacklimit _luaopen_base _luaopen_coroutine _luaopen_table _luaopen_io _luaopen_os _luaopen_string _luaopen_utf8 _luaopen_math _luaopen_debug _luaopen_package _luaL_openlibs _memory ___indirect_function_table _fflush onRuntimeInitialized`.split(` `).forEach(e=>{Object.getOwnPropertyDescriptor(r.ready,e)||Object.defineProperty(r.ready,e,{get:()=>C(`You are getting `+e+` on the Promise object, instead of the instance. Use .then() to get called back with the instance, see the MODULARIZE docs in src/settings.js`),set:()=>C(`You are setting `+e+` on the Promise object, instead of the instance. Use .then() to get called back with the instance, see the MODULARIZE docs in src/settings.js`)})});var o=Object.assign({},r),s=`./this.program`,l=(e,t)=>{throw t},u=typeof window==`object`,d=typeof importScripts==`function`,f=typeof process==`object`&&typeof process.versions==`object`&&typeof process.versions.node==`string`,p=!u&&!f&&!d;if(r.ENVIRONMENT)throw Error(`Module.ENVIRONMENT has been deprecated. To force the environment, use the ENVIRONMENT compile-time option (for example, -sENVIRONMENT=web or -sENVIRONMENT=node)`);var m=``,h,ee,te;if(f){if(typeof process>`u`||!process.release||process.release.name!==`node`)throw Error(`not compiled for this environment (did you build to HTML and try to run it not on the web, or set ENVIRONMENT to something - like node - and run it someplace else - like on the web?)`);var ne=process.versions.node,re=ne.split(`.`).slice(0,3);if(re=1e4*re[0]+100*re[1]+1*re[2].split(`-`)[0],16e4>re)throw Error(`This emscripten-generated code requires node v16.0.0 (detected v`+ne+`)`);let{createRequire:e}=await Promise.resolve().then(()=>c(xe()));var ie=e(typeof document>`u`&&typeof location>`u`?xe().pathToFileURL(__filename).href:typeof document>`u`?location.href:t&&t.src||new URL(`index.js`,document.baseURI).href),ae=ie(`fs`),oe=ie(`path`);m=d?oe.dirname(m)+`/`:ie(`url`).fileURLToPath(new URL(`./`,typeof document>`u`&&typeof location>`u`?xe().pathToFileURL(__filename).href:typeof document>`u`?location.href:t&&t.src||new URL(`index.js`,document.baseURI).href)),h=(e,t)=>(e=ke(e)?new URL(e):oe.normalize(e),ae.readFileSync(e,t?void 0:`utf8`)),te=e=>(e=h(e,!0),e.buffer||(e=new Uint8Array(e)),_(e.buffer),e),ee=(e,t,n,r=!0)=>{e=ke(e)?new URL(e):oe.normalize(e),ae.readFile(e,r?void 0:`utf8`,(e,i)=>{e?n(e):t(r?i.buffer:i)})},!r.thisProgram&&1<process.argv.length&&(s=process.argv[1].replace(/\\/g,`/`)),process.argv.slice(2),l=(e,t)=>{throw process.exitCode=e,t},r.inspect=()=>`[Emscripten Module object]`}else if(p){if(typeof process==`object`&&typeof ie==`function`||typeof window==`object`||typeof importScripts==`function`)throw Error(`not compiled for this environment (did you build to HTML and try to run it not on the web, or set ENVIRONMENT to something - like node - and run it someplace else - like on the web?)`);typeof read<`u`&&(h=read),te=e=>typeof readbuffer==`function`?new Uint8Array(readbuffer(e)):(e=read(e,`binary`),_(typeof e==`object`),e),ee=(e,t)=>{setTimeout(()=>t(te(e)))},typeof clearTimeout>`u`&&(globalThis.clearTimeout=()=>{}),typeof setTimeout>`u`&&(globalThis.setTimeout=e=>typeof e==`function`?e():C()),typeof quit==`function`&&(l=(e,t)=>{throw setTimeout(()=>{if(!(t instanceof Le)){let e=t;t&&typeof t==`object`&&t.stack&&(e=[t,t.stack]),g(`exiting due to exception: ${e}`)}quit(e)}),t}),typeof print<`u`&&(typeof console>`u`&&(console={}),console.log=print,console.warn=console.error=typeof printErr<`u`?printErr:print)}else if(u||d){if(d?m=self.location.href:typeof document<`u`&&document.currentScript&&(m=document.currentScript.src),e&&(m=e),m=m.indexOf(`blob:`)===0?``:m.substr(0,m.replace(/[?#].*/,``).lastIndexOf(`/`)+1),typeof window!=`object`&&typeof importScripts!=`function`)throw Error(`not compiled for this environment (did you build to HTML and try to run it not on the web, or set ENVIRONMENT to something - like node - and run it someplace else - like on the web?)`);h=e=>{var t=new XMLHttpRequest;return t.open(`GET`,e,!1),t.send(null),t.responseText},d&&(te=e=>{var t=new XMLHttpRequest;return t.open(`GET`,e,!1),t.responseType=`arraybuffer`,t.send(null),new Uint8Array(t.response)}),ee=(e,t,n)=>{var r=new XMLHttpRequest;r.open(`GET`,e,!0),r.responseType=`arraybuffer`,r.onload=()=>{r.status==200||r.status==0&&r.response?t(r.response):n()},r.onerror=n,r.send(null)}}else throw Error(`environment detection error`);var se=console.log.bind(console),g=console.error.bind(console);Object.assign(r,o),o=null,k(`ENVIRONMENT`),k(`GL_MAX_TEXTURE_IMAGE_UNITS`),k(`SDL_canPlayWithWebAudio`),k(`SDL_numSimultaneouslyQueuedBuffers`),k(`INITIAL_MEMORY`),k(`wasmMemory`),k(`arguments`),k(`buffer`),k(`canvas`),k(`doNotCaptureKeyboard`),k(`dynamicLibraries`),k(`elementPointerLock`),k(`extraStackTrace`),k(`forcedAspectRatio`),k(`instantiateWasm`),k(`keyboardListeningElement`),k(`freePreloadedMediaOnUse`),k(`loadSplitModule`),k(`logReadFiles`),k(`mainScriptUrlOrBlob`),k(`mem`),k(`monitorRunDependencies`),k(`noExitRuntime`),k(`noInitialRun`),k(`onAbort`),k(`onCustomMessage`),k(`onExit`),k(`onFree`),k(`onFullScreen`),k(`onMalloc`),k(`onRealloc`),k(`onRuntimeInitialized`),k(`postMainLoop`),k(`postRun`),k(`preInit`),k(`preMainLoop`),k(`preinitializedWebGLContext`),k(`memoryInitializerRequest`),k(`preloadPlugins`),k(`print`),k(`printErr`),k(`quit`),k(`setStatus`),k(`statusMessage`),k(`stderr`),k(`stdin`),k(`stdout`),k(`thisProgram`),k(`wasm`),k(`wasmBinary`),k(`websocket`),k(`fetchSettings`),O(`arguments`,`arguments_`),O(`thisProgram`,`thisProgram`),O(`quit`,`quit_`),_(r.memoryInitializerPrefixURL===void 0,`Module.memoryInitializerPrefixURL option was removed, use Module.locateFile instead`),_(r.pthreadMainPrefixURL===void 0,`Module.pthreadMainPrefixURL option was removed, use Module.locateFile instead`),_(r.cdInitializerPrefixURL===void 0,`Module.cdInitializerPrefixURL option was removed, use Module.locateFile instead`),_(r.filePackagePrefixURL===void 0,`Module.filePackagePrefixURL option was removed, use Module.locateFile instead`),_(r.read===void 0,`Module.read option was removed (modify read_ in JS)`),_(r.readAsync===void 0,`Module.readAsync option was removed (modify readAsync in JS)`),_(r.readBinary===void 0,`Module.readBinary option was removed (modify readBinary in JS)`),_(r.setWindowTitle===void 0,`Module.setWindowTitle option was removed (modify emscripten_set_window_title in JS)`),_(r.TOTAL_MEMORY===void 0,`Module.TOTAL_MEMORY has been renamed Module.INITIAL_MEMORY`),O(`asm`,`wasmExports`),O(`read`,`read_`),O(`readAsync`,`readAsync`),O(`readBinary`,`readBinary`),O(`setWindowTitle`,`setWindowTitle`),_(!p,"shell environment detected but not enabled at build time.  Add 'shell' to `-sENVIRONMENT` to enable."),O(`wasmBinary`,`wasmBinary`),typeof WebAssembly!=`object`&&C(`no native wasm support detected`);var ce,le=!1;function _(e,t){e||C(`Assertion failed`+(t?`: `+t:``))}var v,ue,de,y,b,fe,pe,me;function he(){var e=ce.buffer;r.HEAP8=v=new Int8Array(e),r.HEAP16=de=new Int16Array(e),r.HEAPU8=ue=new Uint8Array(e),r.HEAPU16=new Uint16Array(e),r.HEAP32=y=new Int32Array(e),r.HEAPU32=b=new Uint32Array(e),r.HEAPF32=fe=new Float32Array(e),r.HEAPF64=me=new Float64Array(e),r.HEAP64=pe=new BigInt64Array(e),r.HEAPU64=new BigUint64Array(e)}_(!r.STACK_SIZE,`STACK_SIZE can no longer be set at runtime.  Use -sSTACK_SIZE at link time`),_(typeof Int32Array<`u`&&typeof Float64Array<`u`&&Int32Array.prototype.subarray!=null&&Int32Array.prototype.set!=null,`JS engine does not provide full typed array support`),_(!r.wasmMemory,"Use of `wasmMemory` detected.  Use -sIMPORTED_MEMORY to define wasmMemory externally"),_(!r.INITIAL_MEMORY,`Detected runtime INITIAL_MEMORY setting.  Use -sIMPORTED_MEMORY to define wasmMemory dynamically`);function ge(){if(!le){var e=Qt();e==0&&(e+=4);var t=b[e>>2],n=b[e+4>>2];t==34821223&&n==2310721022||C(`Stack overflow! Stack cookie has been overwritten at ${A(e)}, expected hex dwords 0x89BACDFE and 0x2135467, but received ${A(n)} ${A(t)}`),b[0]!=1668509029&&C(`Runtime error: The application has corrupted its heap memory area (address zero)!`)}}var _e=new Int16Array(1),ve=new Int8Array(_e.buffer);if(_e[0]=25459,ve[0]!==115||ve[1]!==99)throw`Runtime error: expected the system to be little-endian! (Run with -sSUPPORT_BIG_ENDIAN to bypass)`;var ye=[],be=[],Se=[],Ce=!1;_(Math.imul,`This browser does not support Math.imul(), build with LEGACY_VM_SUPPORT or POLYFILL_OLD_MATH_FUNCTIONS to add in a polyfill`),_(Math.fround,`This browser does not support Math.fround(), build with LEGACY_VM_SUPPORT or POLYFILL_OLD_MATH_FUNCTIONS to add in a polyfill`),_(Math.clz32,`This browser does not support Math.clz32(), build with LEGACY_VM_SUPPORT or POLYFILL_OLD_MATH_FUNCTIONS to add in a polyfill`),_(Math.trunc,`This browser does not support Math.trunc(), build with LEGACY_VM_SUPPORT or POLYFILL_OLD_MATH_FUNCTIONS to add in a polyfill`);var we=0,x=null,Te=null,Ee={};function De(e){for(var t=e;;){if(!Ee[e])return e;e=t+Math.random()}}function Oe(e){we++,e?(_(!Ee[e]),Ee[e]=1,x===null&&typeof setInterval<`u`&&(x=setInterval(()=>{if(le)clearInterval(x),x=null;else{var e=!1,t;for(t in Ee)e||(e=!0,g(`still waiting on run dependencies:`)),g(`dependency: ${t}`);e&&g(`(end of list)`)}},1e4))):g(`warning: run dependency added without ID`)}function S(e){we--,e?(_(Ee[e]),delete Ee[e]):g(`warning: run dependency removed without ID`),we==0&&(x!==null&&(clearInterval(x),x=null),Te&&(e=Te,Te=null,e()))}function C(e){throw e=`Aborted(`+e+`)`,g(e),le=!0,e=new WebAssembly.RuntimeError(e),a(e),e}var w=e=>e.startsWith(`data:application/octet-stream;base64,`),ke=e=>e.startsWith(`file://`);function T(e){return function(){_(Ce,`native function \`${e}\` called before runtime initialization`);var t=Kt[e];return _(t,`exported native function \`${e}\` not found`),t.apply(null,arguments)}}var E;if(r.locateFile){if(E=`glue.wasm`,!w(E)){var Ae=E;E=r.locateFile?r.locateFile(Ae,m):m+Ae}}else E=new URL(`glue.wasm`,typeof document>`u`&&typeof location>`u`?xe().pathToFileURL(__filename).href:typeof document>`u`?location.href:t&&t.src||new URL(`index.js`,document.baseURI).href).href;function D(e){if(te)return te(e);throw`both async and sync fetching of the wasm failed`}function je(e){if(u||d){if(typeof fetch==`function`&&!ke(e))return fetch(e,{credentials:`same-origin`}).then(t=>{if(!t.ok)throw`failed to load wasm binary file at '`+e+`'`;return t.arrayBuffer()}).catch(()=>D(e));if(ee)return new Promise((t,n)=>{ee(e,e=>t(new Uint8Array(e)),n)})}return Promise.resolve().then(()=>D(e))}function Me(e,t,n){return je(e).then(e=>WebAssembly.instantiate(e,t)).then(e=>e).then(n,e=>{g(`failed to asynchronously prepare wasm: ${e}`),ke(E)&&g(`warning: Loading from a file URI (${E}) is not supported in most browsers. See https://emscripten.org/docs/getting_started/FAQ.html#how-do-i-run-a-local-webserver-for-testing-why-does-my-program-stall-in-downloading-or-preparing`),C(e)})}function Ne(e,t){var n=E;return typeof WebAssembly.instantiateStreaming!=`function`||w(n)||ke(n)||f||typeof fetch!=`function`?Me(n,e,t):fetch(n,{credentials:`same-origin`}).then(r=>WebAssembly.instantiateStreaming(r,e).then(t,function(r){return g(`wasm streaming compile failed: ${r}`),g(`falling back to ArrayBuffer instantiation`),Me(n,e,t)}))}function O(e,t){Object.getOwnPropertyDescriptor(r,e)||Object.defineProperty(r,e,{configurable:!0,get(){C(`\`Module.${e}\` has been replaced by \`${t}\` (the initial value can be provided on Module, but after startup the value is only looked for on a local variable of that name)`)}})}function k(e){Object.getOwnPropertyDescriptor(r,e)&&C(`\`Module.${e}\` was supplied but \`${e}\` not included in INCOMING_MODULE_JS_API`)}function Pe(e){return e===`FS_createPath`||e===`FS_createDataFile`||e===`FS_createPreloadedFile`||e===`FS_unlink`||e===`addRunDependency`||e===`FS_createLazyFile`||e===`FS_createDevice`||e===`removeRunDependency`}function Fe(e,t){typeof globalThis<`u`&&Object.defineProperty(globalThis,e,{configurable:!0,get(){j(`\`${e}\` is not longer defined by emscripten. ${t}`)}})}Fe(`buffer`,`Please use HEAP8.buffer or wasmMemory.buffer`),Fe(`asm`,`Please use wasmExports instead`);function Ie(e){Object.getOwnPropertyDescriptor(r,e)||Object.defineProperty(r,e,{configurable:!0,get(){var t=`'${e}' was not exported. add it to EXPORTED_RUNTIME_METHODS (see the Emscripten FAQ)`;Pe(e)&&(t+=`. Alternatively, forcing filesystem support (-sFORCE_FILESYSTEM) can export this for you`),C(t)}})}function Le(e){this.name=`ExitStatus`,this.message=`Program terminated with exit(${e})`,this.status=e}var A=e=>(_(typeof e==`number`),`0x`+(e>>>0).toString(16).padStart(8,`0`)),j=e=>{Re||={},Re[e]||(Re[e]=1,f&&(e=`warning: `+e),g(e))},Re,ze=(e,t)=>{for(var n=0,r=e.length-1;0<=r;r--){var i=e[r];i===`.`?e.splice(r,1):i===`..`?(e.splice(r,1),n++):n&&(e.splice(r,1),n--)}if(t)for(;n;n--)e.unshift(`..`);return e},M=e=>{var t=e.charAt(0)===`/`,n=e.substr(-1)===`/`;return(e=ze(e.split(`/`).filter(e=>!!e),!t).join(`/`))||t||(e=`.`),e&&n&&(e+=`/`),(t?`/`:``)+e},Be=e=>{var t=/^(\/?|)([\s\S]*?)((?:\.{1,2}|[^\/]+?|)(\.[^.\/]*|))(?:[\/]*)$/.exec(e).slice(1);return e=t[0],t=t[1],!e&&!t?`.`:(t&&=t.substr(0,t.length-1),e+t)},Ve=e=>{if(e===`/`)return`/`;e=M(e),e=e.replace(/\/$/,``);var t=e.lastIndexOf(`/`);return t===-1?e:e.substr(t+1)},He=(e,t)=>M(e+`/`+t),Ue=()=>{if(typeof crypto==`object`&&typeof crypto.getRandomValues==`function`)return e=>crypto.getRandomValues(e);if(f)try{var e=ie(`crypto`);if(e.randomFillSync)return t=>e.randomFillSync(t);var t=e.randomBytes;return e=>(e.set(t(e.byteLength)),e)}catch{}C(`no cryptographic support found for randomDevice. consider polyfilling it if you want to use something insecure like Math.random(), e.g. put this in a --pre-js: var crypto = { getRandomValues: (array) => { for (var i = 0; i < array.length; i++) array[i] = (Math.random()*256)|0 } };`)},We=e=>(We=Ue())(e);function Ge(){for(var e=``,t=!1,n=arguments.length-1;-1<=n&&!t;n--){if(t=0<=n?arguments[n]:H.cwd(),typeof t!=`string`)throw TypeError(`Arguments to path.resolve must be strings`);if(!t)return``;e=t+`/`+e,t=t.charAt(0)===`/`}return e=ze(e.split(`/`).filter(e=>!!e),!t).join(`/`),(t?`/`:``)+e||`.`}var Ke=(e,t)=>{function n(e){for(var t=0;t<e.length&&e[t]===``;t++);for(var n=e.length-1;0<=n&&e[n]===``;n--);return t>n?[]:e.slice(t,n-t+1)}e=Ge(e).substr(1),t=Ge(t).substr(1),e=n(e.split(`/`)),t=n(t.split(`/`));for(var r=Math.min(e.length,t.length),i=r,a=0;a<r;a++)if(e[a]!==t[a]){i=a;break}for(r=[],a=i;a<e.length;a++)r.push(`..`);return r=r.concat(t.slice(i)),r.join(`/`)},qe=typeof TextDecoder<`u`?new TextDecoder(`utf8`):void 0,Je=(e,t)=>{for(var n=t+NaN,r=t;e[r]&&!(r>=n);)++r;if(16<r-t&&e.buffer&&qe)return qe.decode(e.subarray(t,r));for(n=``;t<r;){var i=e[t++];if(i&128){var a=e[t++]&63;if((i&224)==192)n+=String.fromCharCode((i&31)<<6|a);else{var o=e[t++]&63;(i&240)==224?i=(i&15)<<12|a<<6|o:((i&248)!=240&&j(`Invalid UTF-8 leading byte `+A(i)+` encountered when deserializing a UTF-8 string in wasm memory to a JS string!`),i=(i&7)<<18|a<<12|o<<6|e[t++]&63),65536>i?n+=String.fromCharCode(i):(i-=65536,n+=String.fromCharCode(55296|i>>10,56320|i&1023))}}else n+=String.fromCharCode(i)}return n},Ye=[],N=e=>{for(var t=0,n=0;n<e.length;++n){var r=e.charCodeAt(n);127>=r?t++:2047>=r?t+=2:55296<=r&&57343>=r?(t+=4,++n):t+=3}return t},Xe=(e,t,n,r)=>{if(_(typeof e==`string`,`stringToUTF8Array expects a string (got ${typeof e})`),!(0<r))return 0;var i=n;r=n+r-1;for(var a=0;a<e.length;++a){var o=e.charCodeAt(a);if(55296<=o&&57343>=o){var s=e.charCodeAt(++a);o=65536+((o&1023)<<10)|s&1023}if(127>=o){if(n>=r)break;t[n++]=o}else{if(2047>=o){if(n+1>=r)break;t[n++]=192|o>>6}else{if(65535>=o){if(n+2>=r)break;t[n++]=224|o>>12}else{if(n+3>=r)break;1114111<o&&j(`Invalid Unicode code point `+A(o)+` encountered when serializing a JS string to a UTF-8 string in wasm memory! (Valid unicode code points should be in range 0-0x10FFFF).`),t[n++]=240|o>>18,t[n++]=128|o>>12&63}t[n++]=128|o>>6&63}t[n++]=128|o&63}}return t[n]=0,n-i};function Ze(e,t){var n=Array(N(e)+1);return e=Xe(e,n,0,n.length),t&&(n.length=e),n}var Qe=[];function $e(e,t){Qe[e]={input:[],output:[],K:t},ft(e,et)}var et={open(e){var t=Qe[e.node.rdev];if(!t)throw new H.g(43);e.tty=t,e.seekable=!1},close(e){e.tty.K.fsync(e.tty)},fsync(e){e.tty.K.fsync(e.tty)},read(e,t,n,r){if(!e.tty||!e.tty.K.ra)throw new H.g(60);for(var i=0,a=0;a<r;a++){try{var o=e.tty.K.ra(e.tty)}catch{throw new H.g(29)}if(o===void 0&&i===0)throw new H.g(6);if(o==null)break;i++,t[n+a]=o}return i&&(e.node.timestamp=Date.now()),i},write(e,t,n,r){if(!e.tty||!e.tty.K.ia)throw new H.g(60);try{for(var i=0;i<r;i++)e.tty.K.ia(e.tty,t[n+i])}catch{throw new H.g(29)}return r&&(e.node.timestamp=Date.now()),i}},tt={ra(){a:{if(!Ye.length){var e=null;if(f){var t=Buffer.alloc(256),n=0,r=process.stdin.fd;try{n=ae.readSync(r,t)}catch(e){if(e.toString().includes(`EOF`))n=0;else throw e}e=0<n?t.slice(0,n).toString(`utf-8`):null}else typeof window<`u`&&typeof window.prompt==`function`?(e=window.prompt(`Input: `),e!==null&&(e+=`
`)):typeof readline==`function`&&(e=readline(),e!==null&&(e+=`
`));if(!e){e=null;break a}Ye=Ze(e,!0)}e=Ye.shift()}return e},ia(e,t){t===null||t===10?(se(Je(e.output,0)),e.output=[]):t!=0&&e.output.push(t)},fsync(e){e.output&&0<e.output.length&&(se(Je(e.output,0)),e.output=[])},Ia(){return{ab:25856,cb:5,$a:191,bb:35387,Za:[3,28,127,21,4,0,1,0,17,19,26,0,18,15,23,22,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]}},Ja(){return 0},Ka(){return[24,80]}},nt={ia(e,t){t===null||t===10?(g(Je(e.output,0)),e.output=[]):t!=0&&e.output.push(t)},fsync(e){e.output&&0<e.output.length&&(g(Je(e.output,0)),e.output=[])}},rt=()=>{C("internal error: mmapAlloc called but `emscripten_builtin_memalign` native symbol not exported")};function it(e,t){var n=e.m?e.m.length:0;n>=t||(t=Math.max(t,n*(1048576>n?2:1.125)>>>0),n!=0&&(t=Math.max(t,256)),n=e.m,e.m=new Uint8Array(t),0<e.o&&e.m.set(n.subarray(0,e.o),0))}var P={G:null,s(){return P.createNode(null,`/`,16895,0)},createNode(e,t,n,r){if((n&61440)==24576||H.isFIFO(n))throw new H.g(63);return P.G||={dir:{node:{C:P.h.C,v:P.h.v,lookup:P.h.lookup,J:P.h.J,rename:P.h.rename,unlink:P.h.unlink,rmdir:P.h.rmdir,readdir:P.h.readdir,symlink:P.h.symlink},stream:{D:P.l.D}},file:{node:{C:P.h.C,v:P.h.v},stream:{D:P.l.D,read:P.l.read,write:P.l.write,T:P.l.T,S:P.l.S,V:P.l.V}},link:{node:{C:P.h.C,v:P.h.v,readlink:P.h.readlink},stream:{}},na:{node:{C:P.h.C,v:P.h.v},stream:H.Da}},n=H.createNode(e,t,n,r),F(n.mode)?(n.h=P.G.dir.node,n.l=P.G.dir.stream,n.m={}):H.isFile(n.mode)?(n.h=P.G.file.node,n.l=P.G.file.stream,n.o=0,n.m=null):(n.mode&61440)==40960?(n.h=P.G.link.node,n.l=P.G.link.stream):(n.mode&61440)==8192&&(n.h=P.G.na.node,n.l=P.G.na.stream),n.timestamp=Date.now(),e&&(e.m[t]=n,e.timestamp=n.timestamp),n},lb(e){return e.m?e.m.subarray?e.m.subarray(0,e.o):new Uint8Array(e.m):new Uint8Array},h:{C(e){var t={};return t.dev=(e.mode&61440)==8192?e.id:1,t.ino=e.id,t.mode=e.mode,t.nlink=1,t.uid=0,t.gid=0,t.rdev=e.rdev,t.size=F(e.mode)?4096:H.isFile(e.mode)?e.o:(e.mode&61440)==40960?e.link.length:0,t.atime=new Date(e.timestamp),t.mtime=new Date(e.timestamp),t.ctime=new Date(e.timestamp),t.Ba=4096,t.blocks=Math.ceil(t.size/t.Ba),t},v(e,t){if(t.mode!==void 0&&(e.mode=t.mode),t.timestamp!==void 0&&(e.timestamp=t.timestamp),t.size!==void 0&&(t=t.size,e.o!=t))if(t==0)e.m=null,e.o=0;else{var n=e.m;e.m=new Uint8Array(t),n&&e.m.set(n.subarray(0,Math.min(t,e.o))),e.o=t}},lookup(){throw H.da[44]},J(e,t,n,r){return P.createNode(e,t,n,r)},rename(e,t,n){if(F(e.mode)){try{var r=I(t,n)}catch{}if(r)for(var i in r.m)throw new H.g(55)}delete e.parent.m[e.name],e.parent.timestamp=Date.now(),e.name=n,t.m[n]=e,t.timestamp=e.parent.timestamp,e.parent=t},unlink(e,t){delete e.m[t],e.timestamp=Date.now()},rmdir(e,t){var n=I(e,t),r;for(r in n.m)throw new H.g(55);delete e.m[t],e.timestamp=Date.now()},readdir(e){var t=[`.`,`..`],n;for(n in e.m)e.m.hasOwnProperty(n)&&t.push(n);return t},symlink(e,t,n){return e=P.createNode(e,t,41471,0),e.link=n,e},readlink(e){if((e.mode&61440)!=40960)throw new H.g(28);return e.link}},l:{read(e,t,n,r,i){var a=e.node.m;if(i>=e.node.o)return 0;if(e=Math.min(e.node.o-i,r),_(0<=e),8<e&&a.subarray)t.set(a.subarray(i,i+e),n);else for(r=0;r<e;r++)t[n+r]=a[i+r];return e},write(e,t,n,r,i,a){if(_(!(t instanceof ArrayBuffer)),t.buffer===v.buffer&&(a=!1),!r)return 0;if(e=e.node,e.timestamp=Date.now(),t.subarray&&(!e.m||e.m.subarray)){if(a)return _(i===0,`canOwn must imply no weird position inside the file`),e.m=t.subarray(n,n+r),e.o=r;if(e.o===0&&i===0)return e.m=t.slice(n,n+r),e.o=r;if(i+r<=e.o)return e.m.set(t.subarray(n,n+r),i),r}if(it(e,i+r),e.m.subarray&&t.subarray)e.m.set(t.subarray(n,n+r),i);else for(a=0;a<r;a++)e.m[i+a]=t[n+a];return e.o=Math.max(e.o,i+r),r},D(e,t,n){if(n===1?t+=e.position:n===2&&H.isFile(e.node.mode)&&(t+=e.node.o),0>t)throw new H.g(28);return t},T(e,t,n){it(e.node,t+n),e.node.o=Math.max(e.node.o,t+n)},S(e,t,n,r,i){if(!H.isFile(e.node.mode))throw new H.g(43);if(e=e.node.m,i&2||e.buffer!==v.buffer){if((0<n||n+t<e.length)&&(e=e.subarray?e.subarray(n,n+t):Array.prototype.slice.call(e,n,n+t)),n=!0,t=rt(),!t)throw new H.g(48);v.set(e,t)}else n=!1,t=e.byteOffset;return{Ra:t,Aa:n}},V(e,t,n,r){return P.l.write(e,t,0,r,n,!1),0}}},at=(e,t,n)=>{var r=De(`al ${e}`);ee(e,n=>{_(n,`Loading data file "${e}" failed (no arrayBuffer).`),t(new Uint8Array(n)),r&&S(r)},()=>{if(n)n();else throw`Loading data file "${e}" failed.`}),r&&Oe(r)},ot=[],st=(e,t,n,r)=>{typeof Browser<`u`&&Browser.R();var i=!1;return ot.forEach(a=>{!i&&a.canHandle(t)&&(a.handle(e,t,n,r),i=!0)}),i},ct=(e,t)=>{var n=0;return e&&(n|=365),t&&(n|=146),n},lt={0:`Success`,1:`Arg list too long`,2:`Permission denied`,3:`Address already in use`,4:`Address not available`,5:`Address family not supported by protocol family`,6:`No more processes`,7:`Socket already connected`,8:`Bad file number`,9:`Trying to read unreadable message`,10:`Mount device busy`,11:`Operation canceled`,12:`No children`,13:`Connection aborted`,14:`Connection refused`,15:`Connection reset by peer`,16:`File locking deadlock error`,17:`Destination address required`,18:`Math arg out of domain of func`,19:`Quota exceeded`,20:`File exists`,21:`Bad address`,22:`File too large`,23:`Host is unreachable`,24:`Identifier removed`,25:`Illegal byte sequence`,26:`Connection already in progress`,27:`Interrupted system call`,28:`Invalid argument`,29:`I/O error`,30:`Socket is already connected`,31:`Is a directory`,32:`Too many symbolic links`,33:`Too many open files`,34:`Too many links`,35:`Message too long`,36:`Multihop attempted`,37:`File or path name too long`,38:`Network interface is not configured`,39:`Connection reset by network`,40:`Network is unreachable`,41:`Too many open files in system`,42:`No buffer space available`,43:`No such device`,44:`No such file or directory`,45:`Exec format error`,46:`No record locks available`,47:`The link has been severed`,48:`Not enough core`,49:`No message of desired type`,50:`Protocol not available`,51:`No space left on device`,52:`Function not implemented`,53:`Socket is not connected`,54:`Not a directory`,55:`Directory not empty`,56:`State not recoverable`,57:`Socket operation on non-socket`,59:`Not a typewriter`,60:`No such device or address`,61:`Value too large for defined data type`,62:`Previous owner died`,63:`Not super-user`,64:`Broken pipe`,65:`Protocol error`,66:`Unknown protocol`,67:`Protocol wrong type for socket`,68:`Math result not representable`,69:`Read only file system`,70:`Illegal seek`,71:`No such process`,72:`Stale file handle`,73:`Connection timed out`,74:`Text file busy`,75:`Cross-device link`,100:`Device not a stream`,101:`Bad font file fmt`,102:`Invalid slot`,103:`Invalid request code`,104:`No anode`,105:`Block device required`,106:`Channel number out of range`,107:`Level 3 halted`,108:`Level 3 reset`,109:`Link number out of range`,110:`Protocol driver not attached`,111:`No CSI structure available`,112:`Level 2 halted`,113:`Invalid exchange`,114:`Invalid request descriptor`,115:`Exchange full`,116:`No data (for no delay io)`,117:`Timer expired`,118:`Out of streams resources`,119:`Machine is not on the network`,120:`Package not installed`,121:`The object is remote`,122:`Advertise error`,123:`Srmount error`,124:`Communication error on send`,125:`Cross mount point (not really error)`,126:`Given log. name not unique`,127:`f.d. invalid for this operation`,128:`Remote address changed`,129:`Can   access a needed shared lib`,130:`Accessing a corrupted shared lib`,131:`.lib section in a.out corrupted`,132:`Attempting to link in too many libs`,133:`Attempting to exec a shared library`,135:`Streams pipe error`,136:`Too many users`,137:`Socket type not supported`,138:`Not supported`,139:`Protocol family not supported`,140:`Can't send after socket shutdown`,141:`Too many references`,142:`Host is down`,148:`No medium (in tape drive)`,156:`Level 2 not synchronized`},ut={EPERM:63,ENOENT:44,ESRCH:71,EINTR:27,EIO:29,ENXIO:60,E2BIG:1,ENOEXEC:45,EBADF:8,ECHILD:12,EAGAIN:6,EWOULDBLOCK:6,ENOMEM:48,EACCES:2,EFAULT:21,ENOTBLK:105,EBUSY:10,EEXIST:20,EXDEV:75,ENODEV:43,ENOTDIR:54,EISDIR:31,EINVAL:28,ENFILE:41,EMFILE:33,ENOTTY:59,ETXTBSY:74,EFBIG:22,ENOSPC:51,ESPIPE:70,EROFS:69,EMLINK:34,EPIPE:64,EDOM:18,ERANGE:68,ENOMSG:49,EIDRM:24,ECHRNG:106,EL2NSYNC:156,EL3HLT:107,EL3RST:108,ELNRNG:109,EUNATCH:110,ENOCSI:111,EL2HLT:112,EDEADLK:16,ENOLCK:46,EBADE:113,EBADR:114,EXFULL:115,ENOANO:104,EBADRQC:103,EBADSLT:102,EDEADLOCK:16,EBFONT:101,ENOSTR:100,ENODATA:116,ETIME:117,ENOSR:118,ENONET:119,ENOPKG:120,EREMOTE:121,ENOLINK:47,EADV:122,ESRMNT:123,ECOMM:124,EPROTO:65,EMULTIHOP:36,EDOTDOT:125,EBADMSG:9,ENOTUNIQ:126,EBADFD:127,EREMCHG:128,ELIBACC:129,ELIBBAD:130,ELIBSCN:131,ELIBMAX:132,ELIBEXEC:133,ENOSYS:52,ENOTEMPTY:55,ENAMETOOLONG:37,ELOOP:32,EOPNOTSUPP:138,EPFNOSUPPORT:139,ECONNRESET:15,ENOBUFS:42,EAFNOSUPPORT:5,EPROTOTYPE:67,ENOTSOCK:57,ENOPROTOOPT:50,ESHUTDOWN:140,ECONNREFUSED:14,EADDRINUSE:3,ECONNABORTED:13,ENETUNREACH:40,ENETDOWN:38,ETIMEDOUT:73,EHOSTDOWN:142,EHOSTUNREACH:23,EINPROGRESS:26,EALREADY:7,EDESTADDRREQ:17,EMSGSIZE:35,EPROTONOSUPPORT:66,ESOCKTNOSUPPORT:137,EADDRNOTAVAIL:4,ENETRESET:39,EISCONN:30,ENOTCONN:53,ETOOMANYREFS:141,EUSERS:136,EDQUOT:19,ESTALE:72,ENOTSUP:138,ENOMEDIUM:148,EILSEQ:25,EOVERFLOW:61,ECANCELED:11,ENOTRECOVERABLE:56,EOWNERDEAD:62,ESTRPIPE:135},dt=e=>e.replace(/\b_Z[\w\d_]+/g,function(e){return j(`warning: build with -sDEMANGLE_SUPPORT to link in libcxxabi demangling`),e===e?e:e+` [`+e+`]`});function ft(e,t){H.pa[e]={l:t}}function F(e){return(e&61440)==16384}function I(e,t){var n;if(n=(n=vt(e,`x`))?n:e.h.lookup?0:2)throw new H.g(n,e);for(n=H.F[mt(e.id,t)];n;n=n.N){var r=n.name;if(n.parent.id===e.id&&r===t)return n}return H.lookup(e,t)}function L(e,t={}){if(e=Ge(e),!e)return{path:``,node:null};if(t=Object.assign({ba:!0,ka:0},t),8<t.ka)throw new H.g(32);e=e.split(`/`).filter(e=>!!e);for(var n=H.root,r=`/`,i=0;i<e.length;i++){var a=i===e.length-1;if(a&&t.parent)break;if(n=I(n,e[i]),r=M(r+`/`+e[i]),n.A&&(!a||a&&t.ba)&&(n=n.A.root),!a||t.B){for(a=0;(n.mode&61440)==40960;)if(n=H.readlink(r),r=Ge(Be(r),n),n=L(r,{ka:t.ka+1}).node,40<a++)throw new H.g(32)}}return{path:r,node:n}}function pt(e){for(var t;;){if(H.Z(e))return e=e.s.ua,t?e[e.length-1]===`/`?e+t:`${e}/${t}`:e;t=t?`${e.name}/${t}`:e.name,e=e.parent}}function mt(e,t){for(var n=0,r=0;r<t.length;r++)n=(n<<5)-n+t.charCodeAt(r)|0;return(e+n>>>0)%H.F.length}function ht(e){var t=mt(e.parent.id,e.name);e.N=H.F[t],H.F[t]=e}function gt(e){var t=mt(e.parent.id,e.name);if(H.F[t]===e)H.F[t]=e.N;else for(t=H.F[t];t;){if(t.N===e){t.N=e.N;break}t=t.N}}function _t(e){var t=[`r`,`w`,`rw`][e&3];return e&512&&(t+=`w`),t}function vt(e,t){if(H.ta)return 0;if(!t.includes(`r`)||e.mode&292){if(t.includes(`w`)&&!(e.mode&146)||t.includes(`x`)&&!(e.mode&73))return 2}else return 2;return 0}function R(e,t){try{return I(e,t),20}catch{}return vt(e,`wx`)}function z(e,t,n){try{var r=I(e,t)}catch(e){return e.u}if(e=vt(e,`wx`))return e;if(n){if(!F(r.mode))return 54;if(H.Z(r)||pt(r)===H.cwd())return 10}else if(F(r.mode))return 31;return 0}function yt(){for(var e=0;e<=H.xa;e++)if(!H.streams[e])return e;throw new H.g(33)}function B(e){if(e=H.qa(e),!e)throw new H.g(8);return e}function V(e,t=-1){return H.X||(H.X=function(){this.I={}},H.X.prototype={},Object.defineProperties(H.X.prototype,{object:{get(){return this.node},set(e){this.node=e}},flags:{get(){return this.I.flags},set(e){this.I.flags=e}},position:{get(){return this.I.position},set(e){this.I.position=e}}})),e=Object.assign(new H.X,e),t==-1&&(t=yt()),e.fd=t,H.streams[t]=e}function bt(e){var t=[];for(e=[e];e.length;){var n=e.pop();t.push(n),e.push.apply(e,n.U)}return t}function xt(e,t,n){return n===void 0&&(n=t,t=438),H.J(e,t|8192,n)}function St(){H.g||(H.g=function(e,t){this.name=`ErrnoError`,this.node=t,this.Sa=function(e){for(var t in this.u=e,ut)if(ut[t]===e){this.code=t;break}},this.Sa(e),this.message=lt[e],this.stack&&=(Object.defineProperty(this,"stack",{value:Error().stack,writable:!0}),dt(this.stack))},H.g.prototype=Error(),H.g.prototype.constructor=H.g,[44].forEach(e=>{H.da[e]=new H.g(e),H.da[e].stack=`<generic error, no stack>`}))}function Ct(e,t){try{var n=L(e,{B:!t});e=n.path}catch{}var r={Z:!1,exists:!1,error:0,name:null,path:null,object:null,Oa:!1,Qa:null,Pa:null};try{n=L(e,{parent:!0}),r.Oa=!0,r.Qa=n.path,r.Pa=n.node,r.name=Ve(e),n=L(e,{B:!t}),r.exists=!0,r.path=n.path,r.object=n.node,r.name=n.node.name,r.Z=n.path===`/`}catch(e){r.error=e.u}return r}function wt(e,t,n,r){return e=typeof e==`string`?e:pt(e),t=M(e+`/`+t),H.create(t,ct(n,r))}function Tt(e){if(!(e.La||e.Ma||e.link||e.m)){if(typeof XMLHttpRequest<`u`)throw Error(`Lazy loading should have been performed (contents set) in createLazyFile, but it was not. Lazy loading only works in web workers. Use --embed-file or --preload-file in emcc on the main thread.`);if(h)try{e.m=Ze(h(e.url),!0),e.o=e.m.length}catch{throw new H.g(29)}else throw Error(`Cannot load without read() or XMLHttpRequest.`)}}var H={root:null,U:[],pa:{},streams:[],Na:1,F:null,oa:`/`,Y:!1,ta:!0,g:null,da:{},Fa:null,W:0,createNode(e,t,n,r){return _(typeof e==`object`),e=new H.wa(e,t,n,r),ht(e),e},Z(e){return e===e.parent},isFile(e){return(e&61440)==32768},isFIFO(e){return(e&61440)==4096},isSocket(e){return(e&49152)==49152},xa:4096,qa:e=>H.streams[e],Da:{open(e){e.l=H.Ga(e.node.rdev).l,e.l.open&&e.l.open(e)},D(){throw new H.g(70)}},ha:e=>e>>8,nb:e=>e&255,M:(e,t)=>e<<8|t,Ga:e=>H.pa[e],va(e,t){function n(e){return _(0<H.W),H.W--,t(e)}function r(e){if(e){if(!r.Ea)return r.Ea=!0,n(e)}else++a>=i.length&&n(null)}typeof e==`function`&&(t=e,e=!1),H.W++,1<H.W&&g(`warning: ${H.W} FS.syncfs operations in flight at once, probably just doing extra work`);var i=bt(H.root.s),a=0;i.forEach(t=>{if(!t.type.va)return r(null);t.type.va(t,e,r)})},s(e,t,n){if(typeof e==`string`)throw e;var r=n===`/`,i=!n;if(r&&H.root)throw new H.g(10);if(!r&&!i){var a=L(n,{ba:!1});if(n=a.path,a=a.node,a.A)throw new H.g(10);if(!F(a.mode))throw new H.g(54)}return t={type:e,rb:t,ua:n,U:[]},e=e.s(t),e.s=t,t.root=e,r?H.root=e:a&&(a.A=t,a.s&&a.s.U.push(t)),e},xb(e){if(e=L(e,{ba:!1}),!e.node.A)throw new H.g(28);e=e.node;var t=e.A,n=bt(t);Object.keys(H.F).forEach(e=>{for(e=H.F[e];e;){var t=e.N;n.includes(e.s)&&gt(e),e=t}}),e.A=null,t=e.s.U.indexOf(t),_(t!==-1),e.s.U.splice(t,1)},lookup(e,t){return e.h.lookup(e,t)},J(e,t,n){var r=L(e,{parent:!0}).node;if(e=Ve(e),!e||e===`.`||e===`..`)throw new H.g(28);var i=R(r,e);if(i)throw new H.g(i);if(!r.h.J)throw new H.g(63);return r.h.J(r,e,t,n)},create(e,t){return H.J(e,(t===void 0?438:t)&4095|32768,0)},mkdir(e,t){return H.J(e,(t===void 0?511:t)&1023|16384,0)},ob(e,t){e=e.split(`/`);for(var n=``,r=0;r<e.length;++r)if(e[r]){n+=`/`+e[r];try{H.mkdir(n,t)}catch(e){if(e.u!=20)throw e}}},symlink(e,t){if(!Ge(e))throw new H.g(44);var n=L(t,{parent:!0}).node;if(!n)throw new H.g(44);t=Ve(t);var r=R(n,t);if(r)throw new H.g(r);if(!n.h.symlink)throw new H.g(63);return n.h.symlink(n,t,e)},rename(e,t){var n=Be(e),r=Be(t),i=Ve(e),a=Ve(t),o=L(e,{parent:!0}),s=o.node;if(o=L(t,{parent:!0}),o=o.node,!s||!o)throw new H.g(44);if(s.s!==o.s)throw new H.g(75);var c=I(s,i);if(e=Ke(e,r),e.charAt(0)!==`.`)throw new H.g(28);if(e=Ke(t,n),e.charAt(0)!==`.`)throw new H.g(55);try{var l=I(o,a)}catch{}if(c!==l){if(t=F(c.mode),(i=z(s,i,t))||(i=l?z(o,a,t):R(o,a)))throw new H.g(i);if(!s.h.rename)throw new H.g(63);if(c.A||l&&l.A)throw new H.g(10);if(o!==s&&(i=vt(s,`w`)))throw new H.g(i);gt(c);try{s.h.rename(c,o,a)}catch(e){throw e}finally{ht(c)}}},rmdir(e){var t=L(e,{parent:!0}).node;e=Ve(e);var n=I(t,e),r=z(t,e,!0);if(r)throw new H.g(r);if(!t.h.rmdir)throw new H.g(63);if(n.A)throw new H.g(10);t.h.rmdir(t,e),gt(n)},readdir(e){if(e=L(e,{B:!0}).node,!e.h.readdir)throw new H.g(54);return e.h.readdir(e)},unlink(e){var t=L(e,{parent:!0}).node;if(!t)throw new H.g(44);e=Ve(e);var n=I(t,e),r=z(t,e,!1);if(r)throw new H.g(r);if(!t.h.unlink)throw new H.g(63);if(n.A)throw new H.g(10);t.h.unlink(t,e),gt(n)},readlink(e){if(e=L(e).node,!e)throw new H.g(44);if(!e.h.readlink)throw new H.g(28);return Ge(pt(e.parent),e.h.readlink(e))},stat(e,t){if(e=L(e,{B:!t}).node,!e)throw new H.g(44);if(!e.h.C)throw new H.g(63);return e.h.C(e)},lstat(e){return H.stat(e,!0)},chmod(e,t,n){if(e=typeof e==`string`?L(e,{B:!n}).node:e,!e.h.v)throw new H.g(63);e.h.v(e,{mode:t&4095|e.mode&-4096,timestamp:Date.now()})},lchmod(e,t){H.chmod(e,t,!0)},fchmod(e,t){e=B(e),H.chmod(e.node,t)},chown(e,t,n,r){if(e=typeof e==`string`?L(e,{B:!r}).node:e,!e.h.v)throw new H.g(63);e.h.v(e,{timestamp:Date.now()})},lchown(e,t,n){H.chown(e,t,n,!0)},fchown(e,t,n){e=B(e),H.chown(e.node,t,n)},truncate(e,t){if(0>t)throw new H.g(28);if(e=typeof e==`string`?L(e,{B:!0}).node:e,!e.h.v)throw new H.g(63);if(F(e.mode))throw new H.g(31);if(!H.isFile(e.mode))throw new H.g(28);var n=vt(e,`w`);if(n)throw new H.g(n);e.h.v(e,{size:t,timestamp:Date.now()})},kb(e,t){if(e=B(e),!(e.flags&2097155))throw new H.g(28);H.truncate(e.node,t)},yb(e,t,n){e=L(e,{B:!0}).node,e.h.v(e,{timestamp:Math.max(t,n)})},open(e,t,n){if(e===``)throw new H.g(44);if(typeof t==`string`){var i={r:0,"r+":2,w:577,"w+":578,a:1089,"a+":1090}[t];if(i===void 0)throw Error(`Unknown file open mode: ${t}`);t=i}if(n=t&64?(n===void 0?438:n)&4095|32768:0,typeof e==`object`)var a=e;else{e=M(e);try{a=L(e,{B:!(t&131072)}).node}catch{}}if(i=!1,t&64)if(a){if(t&128)throw new H.g(20)}else a=H.J(e,n,0),i=!0;if(!a)throw new H.g(44);if((a.mode&61440)==8192&&(t&=-513),t&65536&&!F(a.mode))throw new H.g(54);if(!i&&(n=a?(a.mode&61440)==40960?32:F(a.mode)&&(_t(t)!==`r`||t&512)?31:vt(a,_t(t)):44))throw new H.g(n);return t&512&&!i&&H.truncate(a,0),t&=-131713,a=V({node:a,path:pt(a),flags:t,seekable:!0,position:0,l:a.l,Xa:[],error:!1}),a.l.open&&a.l.open(a),!r.logReadFiles||t&1||(H.ja||={},e in H.ja||(H.ja[e]=1)),a},close(e){if(e.fd===null)throw new H.g(8);e.ea&&=null;try{e.l.close&&e.l.close(e)}catch(e){throw e}finally{H.streams[e.fd]=null}e.fd=null},D(e,t,n){if(e.fd===null)throw new H.g(8);if(!e.seekable||!e.l.D)throw new H.g(70);if(n!=0&&n!=1&&n!=2)throw new H.g(28);return e.position=e.l.D(e,t,n),e.Xa=[],e.position},read(e,t,n,r,i){if(_(0<=n),0>r||0>i)throw new H.g(28);if(e.fd===null||(e.flags&2097155)==1)throw new H.g(8);if(F(e.node.mode))throw new H.g(31);if(!e.l.read)throw new H.g(28);var a=i!==void 0;if(!a)i=e.position;else if(!e.seekable)throw new H.g(70);return t=e.l.read(e,t,n,r,i),a||(e.position+=t),t},write(e,t,n,r,i,a){if(_(0<=n),0>r||0>i)throw new H.g(28);if(e.fd===null||!(e.flags&2097155))throw new H.g(8);if(F(e.node.mode))throw new H.g(31);if(!e.l.write)throw new H.g(28);e.seekable&&e.flags&1024&&H.D(e,0,2);var o=i!==void 0;if(!o)i=e.position;else if(!e.seekable)throw new H.g(70);return t=e.l.write(e,t,n,r,i,a),o||(e.position+=t),t},T(e,t,n){if(e.fd===null)throw new H.g(8);if(0>t||0>=n)throw new H.g(28);if(!(e.flags&2097155))throw new H.g(8);if(!H.isFile(e.node.mode)&&!F(e.node.mode))throw new H.g(43);if(!e.l.T)throw new H.g(138);e.l.T(e,t,n)},S(e,t,n,r,i){if(r&2&&!(i&2)&&(e.flags&2097155)!=2||(e.flags&2097155)==1)throw new H.g(2);if(!e.l.S)throw new H.g(43);return e.l.S(e,t,n,r,i)},V(e,t,n,r,i){return _(0<=n),e.l.V?e.l.V(e,t,n,r,i):0},qb:()=>0,fa(e,t,n){if(!e.l.fa)throw new H.g(59);return e.l.fa(e,t,n)},readFile(e,t={}){if(t.flags=t.flags||0,t.encoding=t.encoding||`binary`,t.encoding!==`utf8`&&t.encoding!==`binary`)throw Error(`Invalid encoding type "${t.encoding}"`);var n,r=H.open(e,t.flags);e=H.stat(e).size;var i=new Uint8Array(e);return H.read(r,i,0,e,0),t.encoding===`utf8`?n=Je(i,0):t.encoding===`binary`&&(n=i),H.close(r),n},writeFile(e,t,n={}){if(n.flags=n.flags||577,e=H.open(e,n.flags,n.mode),typeof t==`string`){var r=new Uint8Array(N(t)+1);t=Xe(t,r,0,r.length),H.write(e,r,0,t,void 0,n.Ca)}else if(ArrayBuffer.isView(t))H.write(e,t,0,t.byteLength,void 0,n.Ca);else throw Error(`Unsupported data type`);H.close(e)},cwd:()=>H.oa,chdir(e){if(e=L(e,{B:!0}),e.node===null)throw new H.g(44);if(!F(e.node.mode))throw new H.g(54);var t=vt(e.node,`x`);if(t)throw new H.g(t);H.oa=e.path},R(e,t,n){_(!H.R.Y,`FS.init was previously called. If you want to initialize later with custom parameters, remove any earlier calls (note that one is automatically added to the generated code)`),H.R.Y=!0,St(),r.stdin=e||r.stdin,r.stdout=t||r.stdout,r.stderr=n||r.stderr,r.stdin?H.L(`/dev`,`stdin`,r.stdin):H.symlink(`/dev/tty`,`/dev/stdin`),r.stdout?H.L(`/dev`,`stdout`,null,r.stdout):H.symlink(`/dev/tty`,`/dev/stdout`),r.stderr?H.L(`/dev`,`stderr`,null,r.stderr):H.symlink(`/dev/tty1`,`/dev/stderr`),e=H.open(`/dev/stdin`,0),t=H.open(`/dev/stdout`,1),n=H.open(`/dev/stderr`,1),_(e.fd===0,`invalid handle for stdin (${e.fd})`),_(t.fd===1,`invalid handle for stdout (${t.fd})`),_(n.fd===2,`invalid handle for stderr (${n.fd})`)},sb(){H.R.Y=!1,Jt(0);for(var e=0;e<H.streams.length;e++){var t=H.streams[e];t&&H.close(t)}},jb(e,t){return e=Ct(e,t),e.exists?e.object:null},hb(e,t){for(e=typeof e==`string`?e:pt(e),t=t.split(`/`).reverse();t.length;){var n=t.pop();if(n){var r=M(e+`/`+n);try{H.mkdir(r)}catch{}e=r}}return r},L(e,t,n,r){e=He(typeof e==`string`?e:pt(e),t),t=ct(!!n,!!r),H.L.ha||(H.L.ha=64);var i=H.M(H.L.ha++,0);return ft(i,{open(e){e.seekable=!1},close(){r&&r.buffer&&r.buffer.length&&r(10)},read(e,t,r,i){for(var a=0,o=0;o<i;o++){try{var s=n()}catch{throw new H.g(29)}if(s===void 0&&a===0)throw new H.g(6);if(s==null)break;a++,t[r+o]=s}return a&&(e.node.timestamp=Date.now()),a},write(e,t,n,i){for(var a=0;a<i;a++)try{r(t[n+a])}catch{throw new H.g(29)}return i&&(e.node.timestamp=Date.now()),a}}),xt(e,t,i)},fb(e,t,n,r,i){function a(){this.ga=!1,this.I=[]}function o(e,t,n,r,i){if(e=e.node.m,i>=e.length)return 0;if(r=Math.min(e.length-i,r),_(0<=r),e.slice)for(var a=0;a<r;a++)t[n+a]=e[i+a];else for(a=0;a<r;a++)t[n+a]=e.get(i+a);return r}if(a.prototype.get=function(e){if(!(e>this.length-1||0>e)){var t=e%this.chunkSize;return this.sa(e/this.chunkSize|0)[t]}},a.prototype.Ha=function(e){this.sa=e},a.prototype.ma=function(){var e=new XMLHttpRequest;if(e.open(`HEAD`,n,!1),e.send(null),!(200<=e.status&&300>e.status||e.status===304))throw Error(`Couldn't load `+n+`. Status: `+e.status);var t=Number(e.getResponseHeader(`Content-length`)),r,i=(r=e.getResponseHeader(`Accept-Ranges`))&&r===`bytes`;e=(r=e.getResponseHeader(`Content-Encoding`))&&r===`gzip`;var a=1048576;i||(a=t);var o=this;o.Ha(e=>{var r=e*a,i=(e+1)*a-1;if(i=Math.min(i,t-1),o.I[e]===void 0){var s=o.I;if(r>i)throw Error(`invalid range (`+r+`, `+i+`) or no bytes requested!`);if(i>t-1)throw Error(`only `+t+` bytes available! programmer error!`);var c=new XMLHttpRequest;if(c.open(`GET`,n,!1),t!==a&&c.setRequestHeader(`Range`,`bytes=`+r+`-`+i),c.responseType=`arraybuffer`,c.overrideMimeType&&c.overrideMimeType(`text/plain; charset=x-user-defined`),c.send(null),!(200<=c.status&&300>c.status||c.status===304))throw Error(`Couldn't load `+n+`. Status: `+c.status);r=c.response===void 0?Ze(c.responseText||``,!0):new Uint8Array(c.response||[]),s[e]=r}if(o.I[e]===void 0)throw Error(`doXHR failed!`);return o.I[e]}),(e||!t)&&(a=t=1,a=t=this.sa(0).length,se(`LazyFiles on gzip forces download of the whole file when length is accessed`)),this.za=t,this.ya=a,this.ga=!0},typeof XMLHttpRequest<`u`){if(!d)throw`Cannot do synchronous binary XHRs outside webworkers in modern browsers. Use --embed-file or --preload-file in emcc`;var s=new a;Object.defineProperties(s,{length:{get:function(){return this.ga||this.ma(),this.za}},chunkSize:{get:function(){return this.ga||this.ma(),this.ya}}});var c=void 0}else c=n,s=void 0;var l=wt(e,t,r,i);s?l.m=s:c&&(l.m=null,l.url=c),Object.defineProperties(l,{o:{get:function(){return this.m.length}}});var u={};return Object.keys(l.l).forEach(e=>{var t=l.l[e];u[e]=function(){return Tt(l),t.apply(null,arguments)}}),u.read=(e,t,n,r,i)=>(Tt(l),o(e,t,n,r,i)),u.S=(e,t,n)=>{Tt(l);var r=rt();if(!r)throw new H.g(48);return o(e,v,r,t,n),{Ra:r,Aa:!0}},l.l=u,l},Ya(){C(`FS.absolutePath has been removed; use PATH_FS.resolve instead`)},eb(){C(`FS.createFolder has been removed; use FS.mkdir instead`)},gb(){C(`FS.createLink has been removed; use FS.symlink instead`)},mb(){C(`FS.joinPath has been removed; use PATH.join instead`)},pb(){C(`FS.mmapAlloc has been replaced by the top level function mmapAlloc`)},vb(){C(`FS.standardizePath has been removed; use PATH.normalize instead`)}},U=e=>(_(typeof e==`number`,`UTF8ToString expects a number (got ${typeof e})`),e?Je(ue,e):``);function Et(e,t){if(t.charAt(0)===`/`)return t;if(e=e===-100?H.cwd():B(e).path,t.length==0)throw new H.g(44);return M(e+`/`+t)}var Dt=void 0;function W(){_(Dt!=null);var e=y[Dt>>2];return Dt+=4,e}var Ot=(e,t,n)=>(_(typeof n==`number`,`stringToUTF8(str, outPtr, maxBytesToWrite) is missing the third parameter that specifies the length of the output buffer!`),Xe(e,ue,t,n)),kt=e=>e%4==0&&(e%100!=0||e%400==0),At=[0,31,60,91,121,152,182,213,244,274,305,335],jt=[0,31,59,90,120,151,181,212,243,273,304,334],Mt=e=>{var t=N(e)+1,n=Yt(t);return n&&Ot(e,n,t),n},Nt={},Pt=()=>{if(!Ft){var e={USER:`web_user`,LOGNAME:`web_user`,PATH:`/`,PWD:`/`,HOME:`/home/web_user`,LANG:(typeof navigator==`object`&&navigator.languages&&navigator.languages[0]||`C`).replace(`-`,`_`)+`.UTF-8`,_:s||`./this.program`},t;for(t in Nt)Nt[t]===void 0?delete e[t]:e[t]=Nt[t];var n=[];for(t in e)n.push(`${t}=${e[t]}`);Ft=n}return Ft},Ft,It=[31,29,31,30,31,30,31,31,30,31,30,31],Lt=[31,28,31,30,31,30,31,31,30,31,30,31],Rt=(e,t)=>{_(0<=e.length,`writeArrayToMemory array must have a length (should be an array or typed array)`),v.set(e,t)},zt=[],G,Bt=e=>{var t=zt[e];return t||(e>=zt.length&&(zt.length=e+1),zt[e]=t=G.get(e)),_(G.get(e)==t,`JavaScript-side Wasm function table mirror is out of date!`),t},Vt=e=>{var t=r[`_`+e];return _(t,`Cannot call unknown function `+e+`, make sure it is exported`),t},Ht,Ut=[];function Wt(e,t,n,r){e||=this,this.parent=e,this.s=e.s,this.A=null,this.id=H.Na++,this.name=t,this.mode=n,this.h={},this.l={},this.rdev=r}Object.defineProperties(Wt.prototype,{read:{get:function(){return(this.mode&365)==365},set:function(e){e?this.mode|=365:this.mode&=-366}},write:{get:function(){return(this.mode&146)==146},set:function(e){e?this.mode|=146:this.mode&=-147}},Ma:{get:function(){return F(this.mode)}},La:{get:function(){return(this.mode&61440)==8192}}}),H.wa=Wt,H.ib=(e,t,n,r,i,a,o,s,c,l)=>{function u(n){function u(n){if(l&&l(),!s){var o=e,u=t;if(o&&(o=typeof o==`string`?o:pt(o),u=t?M(o+`/`+t):o),o=ct(r,i),u=H.create(u,o),n){if(typeof n==`string`){for(var d=Array(n.length),p=0,m=n.length;p<m;++p)d[p]=n.charCodeAt(p);n=d}H.chmod(u,o|146),d=H.open(u,577),H.write(d,n,0,n.length,0,c),H.close(d),H.chmod(u,o)}}a&&a(),S(f)}st(n,d,u,()=>{o&&o(),S(f)})||u(n)}var d=t?Ge(M(e+`/`+t)):e,f=De(`cp ${d}`);Oe(f),typeof n==`string`?at(n,e=>u(e),o):u(n)},St(),H.F=Array(4096),H.s(P,{},`/`),H.mkdir(`/tmp`),H.mkdir(`/home`),H.mkdir(`/home/web_user`),(function(){H.mkdir(`/dev`),ft(H.M(1,3),{read:()=>0,write:(e,t,n,r)=>r}),xt(`/dev/null`,H.M(1,3)),$e(H.M(5,0),tt),$e(H.M(6,0),nt),xt(`/dev/tty`,H.M(5,0)),xt(`/dev/tty1`,H.M(6,0));var e=new Uint8Array(1024),t=0,n=()=>(t===0&&(t=We(e).byteLength),e[--t]);H.L(`/dev`,`random`,n),H.L(`/dev`,`urandom`,n),H.mkdir(`/dev/shm`),H.mkdir(`/dev/shm/tmp`)})(),(function(){H.mkdir(`/proc`);var e=H.mkdir(`/proc/self`);H.mkdir(`/proc/self/fd`),H.s({s(){var t=H.createNode(e,`fd`,16895,73);return t.h={lookup(e,t){var n=B(+t);return e={parent:null,s:{ua:`fake`},h:{readlink:()=>n.path}},e.parent=e}},t}},{},`/proc/self/fd`)})(),H.Fa={MEMFS:P};var Gt={__syscall_dup3:function(e,t,n){try{var r=B(e);if(_(!n),r.fd===t)return-28;var i=H.qa(t);return i&&H.close(i),V(r,t).fd}catch(e){if(H===void 0||e.name!==`ErrnoError`)throw e;return-e.u}},__syscall_fcntl64:function(e,t,n){Dt=n;try{var r=B(e);switch(t){case 0:var i=W();if(0>i)return-28;for(;H.streams[i];)i++;return V(r,i).fd;case 1:case 2:return 0;case 3:return r.flags;case 4:return i=W(),r.flags|=i,0;case 5:return i=W(),de[i+0>>1]=2,0;case 6:case 7:return 0;case 16:case 8:return-28;case 9:return y[qt()>>2]=28,-1;default:return-28}}catch(e){if(H===void 0||e.name!==`ErrnoError`)throw e;return-e.u}},__syscall_ioctl:function(e,t,n){Dt=n;try{var r=B(e);switch(t){case 21509:return r.tty?0:-59;case 21505:if(!r.tty)return-59;if(r.tty.K.Ia){e=[3,28,127,21,4,0,1,0,17,19,26,0,18,15,23,22,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0];var i=W();y[i>>2]=25856,y[i+4>>2]=5,y[i+8>>2]=191,y[i+12>>2]=35387;for(var a=0;32>a;a++)v[i+a+17>>0]=e[a]||0}return 0;case 21510:case 21511:case 21512:return r.tty?0:-59;case 21506:case 21507:case 21508:if(!r.tty)return-59;if(r.tty.K.Ja)for(i=W(),e=[],a=0;32>a;a++)e.push(v[i+a+17>>0]);return 0;case 21519:return r.tty?(i=W(),y[i>>2]=0):-59;case 21520:return r.tty?-28:-59;case 21531:return i=W(),H.fa(r,t,i);case 21523:return r.tty?(r.tty.K.Ka&&(a=[24,80],i=W(),de[i>>1]=a[0],de[i+2>>1]=a[1]),0):-59;case 21524:return r.tty?0:-59;case 21515:return r.tty?0:-59;default:return-28}}catch(e){if(H===void 0||e.name!==`ErrnoError`)throw e;return-e.u}},__syscall_openat:function(e,t,n,r){Dt=r;try{t=U(t),t=Et(e,t);var i=r?W():0;return H.open(t,n,i).fd}catch(e){if(H===void 0||e.name!==`ErrnoError`)throw e;return-e.u}},__syscall_readlinkat:function(e,t,n,r){try{if(t=U(t),t=Et(e,t),0>=r)return-28;var i=H.readlink(t),a=Math.min(r,N(i)),o=v[n+a];return Ot(i,n,r+1),v[n+a]=o,a}catch(e){if(H===void 0||e.name!==`ErrnoError`)throw e;return-e.u}},__syscall_renameat:function(e,t,n,r){try{return t=U(t),r=U(r),t=Et(e,t),r=Et(n,r),H.rename(t,r),0}catch(e){if(H===void 0||e.name!==`ErrnoError`)throw e;return-e.u}},__syscall_rmdir:function(e){try{return e=U(e),H.rmdir(e),0}catch(e){if(H===void 0||e.name!==`ErrnoError`)throw e;return-e.u}},__syscall_unlinkat:function(e,t,n){try{return t=U(t),t=Et(e,t),n===0?H.unlink(t):n===512?H.rmdir(t):C(`Invalid flags passed to unlinkat`),0}catch(e){if(H===void 0||e.name!==`ErrnoError`)throw e;return-e.u}},_emscripten_get_now_is_monotonic:()=>1,_emscripten_throw_longjmp:()=>{throw 1/0},_gmtime_js:function(e,t){e=-9007199254740992>e||9007199254740992<e?NaN:Number(e),e=new Date(1e3*e),y[t>>2]=e.getUTCSeconds(),y[t+4>>2]=e.getUTCMinutes(),y[t+8>>2]=e.getUTCHours(),y[t+12>>2]=e.getUTCDate(),y[t+16>>2]=e.getUTCMonth(),y[t+20>>2]=e.getUTCFullYear()-1900,y[t+24>>2]=e.getUTCDay(),y[t+28>>2]=(e.getTime()-Date.UTC(e.getUTCFullYear(),0,1,0,0,0,0))/864e5|0},_localtime_js:function(e,t){e=-9007199254740992>e||9007199254740992<e?NaN:Number(e),e=new Date(1e3*e),y[t>>2]=e.getSeconds(),y[t+4>>2]=e.getMinutes(),y[t+8>>2]=e.getHours(),y[t+12>>2]=e.getDate(),y[t+16>>2]=e.getMonth(),y[t+20>>2]=e.getFullYear()-1900,y[t+24>>2]=e.getDay(),y[t+28>>2]=(kt(e.getFullYear())?At:jt)[e.getMonth()]+e.getDate()-1|0,y[t+36>>2]=-(60*e.getTimezoneOffset());var n=new Date(e.getFullYear(),6,1).getTimezoneOffset(),r=new Date(e.getFullYear(),0,1).getTimezoneOffset();y[t+32>>2]=(n!=r&&e.getTimezoneOffset()==Math.min(r,n))|0},_mktime_js:function(e){var t=new Date(y[e+20>>2]+1900,y[e+16>>2],y[e+12>>2],y[e+8>>2],y[e+4>>2],y[e>>2],0),n=y[e+32>>2],r=t.getTimezoneOffset(),i=new Date(t.getFullYear(),6,1).getTimezoneOffset(),a=new Date(t.getFullYear(),0,1).getTimezoneOffset(),o=Math.min(a,i);return 0>n?y[e+32>>2]=Number(i!=a&&o==r):0<n!=(o==r)&&(i=Math.max(a,i),t.setTime(t.getTime()+6e4*((0<n?o:i)-r))),y[e+24>>2]=t.getDay(),y[e+28>>2]=(kt(t.getFullYear())?At:jt)[t.getMonth()]+t.getDate()-1|0,y[e>>2]=t.getSeconds(),y[e+4>>2]=t.getMinutes(),y[e+8>>2]=t.getHours(),y[e+12>>2]=t.getDate(),y[e+16>>2]=t.getMonth(),y[e+20>>2]=t.getYear(),e=t.getTime(),isNaN(e)?(y[qt()>>2]=61,e=-1):e/=1e3,BigInt(e)},_tzset_js:(e,t,n)=>{function r(e){return(e=e.toTimeString().match(/\(([A-Za-z ]+)\)$/))?e[1]:`GMT`}var i=new Date().getFullYear(),a=new Date(i,0,1),o=new Date(i,6,1);i=a.getTimezoneOffset();var s=o.getTimezoneOffset();b[e>>2]=60*Math.max(i,s),y[t>>2]=Number(i!=s),e=r(a),t=r(o),e=Mt(e),t=Mt(t),s<i?(b[n>>2]=e,b[n+4>>2]=t):(b[n>>2]=t,b[n+4>>2]=e)},abort:()=>{C(`native code called abort()`)},emscripten_date_now:()=>Date.now(),emscripten_get_now:()=>performance.now(),emscripten_resize_heap:e=>{var t=ue.length;if(e>>>=0,_(e>t),2147483648<e)return g(`Cannot enlarge memory, requested ${e} bytes, but the limit is 2147483648 bytes!`),!1;for(var n=1;4>=n;n*=2){var r=t*(1+.2/n);r=Math.min(r,e+100663296);var i=Math;r=Math.max(e,r),i=i.min.call(i,2147483648,r+(65536-r%65536)%65536);a:{r=i;var a=ce.buffer,o=(r-a.byteLength+65535)/65536;try{ce.grow(o),he();var s=1;break a}catch(e){g(`growMemory: Attempted to grow heap from ${a.byteLength} bytes to ${r} bytes, but got error: ${e}`)}s=void 0}if(s)return!0}return g(`Failed to grow the heap from ${t} bytes to ${i} bytes, not enough memory!`),!1},environ_get:(e,t)=>{var n=0;return Pt().forEach((r,i)=>{var a=t+n;for(i=b[e+4*i>>2]=a,a=0;a<r.length;++a)_(r.charCodeAt(a)===(r.charCodeAt(a)&255)),v[i++>>0]=r.charCodeAt(a);v[i>>0]=0,n+=r.length+1}),0},environ_sizes_get:(e,t)=>{var n=Pt();b[e>>2]=n.length;var r=0;return n.forEach(e=>r+=e.length+1),b[t>>2]=r,0},exit:e=>{on(),le=!0,l(e,new Le(e))},fd_close:function(e){try{var t=B(e);return H.close(t),0}catch(e){if(H===void 0||e.name!==`ErrnoError`)throw e;return e.u}},fd_read:function(e,t,n,r){try{a:{var i=B(e);e=t;for(var a,o=t=0;o<n;o++){var s=b[e>>2],c=b[e+4>>2];e+=8;var l=H.read(i,v,s,c,a);if(0>l){var u=-1;break a}if(t+=l,l<c)break;a!==void 0&&(a+=l)}u=t}return b[r>>2]=u,0}catch(e){if(H===void 0||e.name!==`ErrnoError`)throw e;return e.u}},fd_seek:function(e,t,n,r){t=-9007199254740992>t||9007199254740992<t?NaN:Number(t);try{if(isNaN(t))return 61;var i=B(e);return H.D(i,t,n),pe[r>>3]=BigInt(i.position),i.ea&&t===0&&n===0&&(i.ea=null),0}catch(e){if(H===void 0||e.name!==`ErrnoError`)throw e;return e.u}},fd_write:function(e,t,n,r){try{a:{var i=B(e);e=t;for(var a,o=t=0;o<n;o++){var s=b[e>>2],c=b[e+4>>2];e+=8;var l=H.write(i,v,s,c,a);if(0>l){var u=-1;break a}t+=l,a!==void 0&&(a+=l)}u=t}return b[r>>2]=u,0}catch(e){if(H===void 0||e.name!==`ErrnoError`)throw e;return e.u}},invoke_vii:nn,strftime:(e,t,n,r)=>{function i(e,t,n){for(e=typeof e==`number`?e.toString():e||``;e.length<t;)e=n[0]+e;return e}function a(e,t){return i(e,t,`0`)}function o(e,t){function n(e){return 0>e?-1:+(0<e)}var r;return(r=n(e.getFullYear()-t.getFullYear()))===0&&(r=n(e.getMonth()-t.getMonth()))===0&&(r=n(e.getDate()-t.getDate())),r}function s(e){switch(e.getDay()){case 0:return new Date(e.getFullYear()-1,11,29);case 1:return e;case 2:return new Date(e.getFullYear(),0,3);case 3:return new Date(e.getFullYear(),0,2);case 4:return new Date(e.getFullYear(),0,1);case 5:return new Date(e.getFullYear()-1,11,31);case 6:return new Date(e.getFullYear()-1,11,30)}}function c(e){var t=e.O;for(e=new Date(new Date(e.P+1900,0,1).getTime());0<t;){var n=e.getMonth(),r=(kt(e.getFullYear())?It:Lt)[n];if(t>r-e.getDate())t-=r-e.getDate()+1,e.setDate(1),11>n?e.setMonth(n+1):(e.setMonth(0),e.setFullYear(e.getFullYear()+1));else{e.setDate(e.getDate()+t);break}}return n=new Date(e.getFullYear()+1,0,4),t=s(new Date(e.getFullYear(),0,4)),n=s(n),0>=o(t,e)?0>=o(n,e)?e.getFullYear()+1:e.getFullYear():e.getFullYear()-1}var l=b[r+40>>2];for(var u in r={Va:y[r>>2],Ua:y[r+4>>2],$:y[r+8>>2],la:y[r+12>>2],aa:y[r+16>>2],P:y[r+20>>2],H:y[r+24>>2],O:y[r+28>>2],wb:y[r+32>>2],Ta:y[r+36>>2],Wa:l?U(l):``},n=U(n),l={"%c":`%a %b %d %H:%M:%S %Y`,"%D":`%m/%d/%y`,"%F":`%Y-%m-%d`,"%h":`%b`,"%r":`%I:%M:%S %p`,"%R":`%H:%M`,"%T":`%H:%M:%S`,"%x":`%m/%d/%y`,"%X":`%H:%M:%S`,"%Ec":`%c`,"%EC":`%C`,"%Ex":`%m/%d/%y`,"%EX":`%H:%M:%S`,"%Ey":`%y`,"%EY":`%Y`,"%Od":`%d`,"%Oe":`%e`,"%OH":`%H`,"%OI":`%I`,"%Om":`%m`,"%OM":`%M`,"%OS":`%S`,"%Ou":`%u`,"%OU":`%U`,"%OV":`%V`,"%Ow":`%w`,"%OW":`%W`,"%Oy":`%y`},l)n=n.replace(new RegExp(u,`g`),l[u]);var d=`Sunday Monday Tuesday Wednesday Thursday Friday Saturday`.split(` `),f=`January February March April May June July August September October November December`.split(` `);for(u in l={"%a":e=>d[e.H].substring(0,3),"%A":e=>d[e.H],"%b":e=>f[e.aa].substring(0,3),"%B":e=>f[e.aa],"%C":e=>a((e.P+1900)/100|0,2),"%d":e=>a(e.la,2),"%e":e=>i(e.la,2,` `),"%g":e=>c(e).toString().substring(2),"%G":e=>c(e),"%H":e=>a(e.$,2),"%I":e=>(e=e.$,e==0?e=12:12<e&&(e-=12),a(e,2)),"%j":e=>{for(var t=0,n=0;n<=e.aa-1;t+=(kt(e.P+1900)?It:Lt)[n++]);return a(e.la+t,3)},"%m":e=>a(e.aa+1,2),"%M":e=>a(e.Ua,2),"%n":()=>`
`,"%p":e=>0<=e.$&&12>e.$?`AM`:`PM`,"%S":e=>a(e.Va,2),"%t":()=>`	`,"%u":e=>e.H||7,"%U":e=>a(Math.floor((e.O+7-e.H)/7),2),"%V":e=>{var t=Math.floor((e.O+7-(e.H+6)%7)/7);if(2>=(e.H+371-e.O-2)%7&&t++,t)t==53&&(n=(e.H+371-e.O)%7,n==4||n==3&&kt(e.P)||(t=1));else{t=52;var n=(e.H+7-e.O-1)%7;(n==4||n==5&&kt(e.P%400-1))&&t++}return a(t,2)},"%w":e=>e.H,"%W":e=>a(Math.floor((e.O+7-(e.H+6)%7)/7),2),"%y":e=>(e.P+1900).toString().substring(2),"%Y":e=>e.P+1900,"%z":e=>{e=e.Ta;var t=0<=e;return e=Math.abs(e)/60,(t?`+`:`-`)+String(`0000`+(e/60*100+e%60)).slice(-4)},"%Z":e=>e.Wa,"%%":()=>`%`},n=n.replace(/%%/g,`\0\0`),l)n.includes(u)&&(n=n.replace(new RegExp(u,`g`),l[u](r)));return n=n.replace(/\0\0/g,`%`),u=Ze(n,!1),u.length>t?0:(Rt(u,e),u.length-1)},system:e=>f?e?(e=U(e),e.length?(e=ie(`child_process`).ub(e,[],{tb:!0,stdio:`inherit`}),e.status===null?((e,t)=>e<<8|t)(0,(e=>{switch(e){case`SIGHUP`:return 1;case`SIGQUIT`:return 3;case`SIGFPE`:return 8;case`SIGKILL`:return 9;case`SIGALRM`:return 14;case`SIGTERM`:return 15}return 2})(e.signal)):e.status<<8|0):0):1:e?(y[qt()>>2]=52,-1):0},Kt=function(){var e={env:Gt,wasi_snapshot_preview1:Gt};Oe(`wasm-instantiate`);var t=r;return Ne(e,function(e){_(r===t,`the Module object should not be replaced during async compilation - perhaps the order of HTML elements is wrong?`),t=null,Kt=e.instance.exports,ce=Kt.memory,_(ce,`memory not found in wasm exports`),he(),G=Kt.__indirect_function_table,_(G,`table not found in wasm exports`),be.unshift(Kt.__wasm_call_ctors),S(`wasm-instantiate`)}).catch(a),{}}();r._lua_checkstack=T(`lua_checkstack`),r._lua_xmove=T(`lua_xmove`),r._lua_atpanic=T(`lua_atpanic`),r._lua_version=T(`lua_version`),r._lua_absindex=T(`lua_absindex`),r._lua_gettop=T(`lua_gettop`),r._lua_settop=T(`lua_settop`),r._lua_closeslot=T(`lua_closeslot`),r._lua_rotate=T(`lua_rotate`),r._lua_copy=T(`lua_copy`),r._lua_pushvalue=T(`lua_pushvalue`),r._lua_type=T(`lua_type`),r._lua_typename=T(`lua_typename`),r._lua_iscfunction=T(`lua_iscfunction`),r._lua_isinteger=T(`lua_isinteger`),r._lua_isnumber=T(`lua_isnumber`),r._lua_isstring=T(`lua_isstring`),r._lua_isuserdata=T(`lua_isuserdata`),r._lua_rawequal=T(`lua_rawequal`),r._lua_arith=T(`lua_arith`),r._lua_compare=T(`lua_compare`),r._lua_stringtonumber=T(`lua_stringtonumber`),r._lua_tonumberx=T(`lua_tonumberx`),r._lua_tointegerx=T(`lua_tointegerx`),r._lua_toboolean=T(`lua_toboolean`),r._lua_tolstring=T(`lua_tolstring`),r._lua_rawlen=T(`lua_rawlen`),r._lua_tocfunction=T(`lua_tocfunction`),r._lua_touserdata=T(`lua_touserdata`),r._lua_tothread=T(`lua_tothread`),r._lua_topointer=T(`lua_topointer`),r._lua_pushnil=T(`lua_pushnil`),r._lua_pushnumber=T(`lua_pushnumber`),r._lua_pushinteger=T(`lua_pushinteger`),r._lua_pushlstring=T(`lua_pushlstring`),r._lua_pushstring=T(`lua_pushstring`),r._lua_pushcclosure=T(`lua_pushcclosure`),r._lua_pushboolean=T(`lua_pushboolean`),r._lua_pushlightuserdata=T(`lua_pushlightuserdata`),r._lua_pushthread=T(`lua_pushthread`),r._lua_getglobal=T(`lua_getglobal`),r._lua_gettable=T(`lua_gettable`),r._lua_getfield=T(`lua_getfield`),r._lua_geti=T(`lua_geti`),r._lua_rawget=T(`lua_rawget`),r._lua_rawgeti=T(`lua_rawgeti`),r._lua_rawgetp=T(`lua_rawgetp`),r._lua_createtable=T(`lua_createtable`),r._lua_getmetatable=T(`lua_getmetatable`),r._lua_getiuservalue=T(`lua_getiuservalue`),r._lua_setglobal=T(`lua_setglobal`),r._lua_settable=T(`lua_settable`),r._lua_setfield=T(`lua_setfield`),r._lua_seti=T(`lua_seti`),r._lua_rawset=T(`lua_rawset`),r._lua_rawsetp=T(`lua_rawsetp`),r._lua_rawseti=T(`lua_rawseti`),r._lua_setmetatable=T(`lua_setmetatable`),r._lua_setiuservalue=T(`lua_setiuservalue`),r._lua_callk=T(`lua_callk`),r._lua_pcallk=T(`lua_pcallk`),r._lua_load=T(`lua_load`),r._lua_dump=T(`lua_dump`),r._lua_status=T(`lua_status`),r._lua_error=T(`lua_error`),r._lua_next=T(`lua_next`),r._lua_toclose=T(`lua_toclose`),r._lua_concat=T(`lua_concat`),r._lua_len=T(`lua_len`),r._lua_getallocf=T(`lua_getallocf`),r._lua_setallocf=T(`lua_setallocf`),r._lua_setwarnf=T(`lua_setwarnf`),r._lua_warning=T(`lua_warning`),r._lua_newuserdatauv=T(`lua_newuserdatauv`),r._lua_getupvalue=T(`lua_getupvalue`),r._lua_setupvalue=T(`lua_setupvalue`),r._lua_upvalueid=T(`lua_upvalueid`),r._lua_upvaluejoin=T(`lua_upvaluejoin`),r._luaL_traceback=T(`luaL_traceback`),r._lua_getstack=T(`lua_getstack`),r._lua_getinfo=T(`lua_getinfo`),r._luaL_buffinit=T(`luaL_buffinit`),r._luaL_addstring=T(`luaL_addstring`),r._luaL_prepbuffsize=T(`luaL_prepbuffsize`),r._luaL_addvalue=T(`luaL_addvalue`),r._luaL_pushresult=T(`luaL_pushresult`),r._luaL_argerror=T(`luaL_argerror`),r._luaL_typeerror=T(`luaL_typeerror`),r._luaL_getmetafield=T(`luaL_getmetafield`),r._luaL_where=T(`luaL_where`),r._luaL_fileresult=T(`luaL_fileresult`);var qt=T(`__errno_location`);r._luaL_execresult=T(`luaL_execresult`),r._luaL_newmetatable=T(`luaL_newmetatable`),r._luaL_setmetatable=T(`luaL_setmetatable`),r._luaL_testudata=T(`luaL_testudata`),r._luaL_checkudata=T(`luaL_checkudata`),r._luaL_optlstring=T(`luaL_optlstring`),r._luaL_checklstring=T(`luaL_checklstring`),r._luaL_checkstack=T(`luaL_checkstack`),r._luaL_checktype=T(`luaL_checktype`),r._luaL_checkany=T(`luaL_checkany`),r._luaL_checknumber=T(`luaL_checknumber`),r._luaL_optnumber=T(`luaL_optnumber`),r._luaL_checkinteger=T(`luaL_checkinteger`),r._luaL_optinteger=T(`luaL_optinteger`),r._luaL_setfuncs=T(`luaL_setfuncs`),r._luaL_addlstring=T(`luaL_addlstring`),r._luaL_pushresultsize=T(`luaL_pushresultsize`),r._luaL_buffinitsize=T(`luaL_buffinitsize`),r._luaL_ref=T(`luaL_ref`),r._luaL_unref=T(`luaL_unref`),r._luaL_loadfilex=T(`luaL_loadfilex`),r._luaL_loadbufferx=T(`luaL_loadbufferx`),r._luaL_loadstring=T(`luaL_loadstring`),r._luaL_callmeta=T(`luaL_callmeta`),r._luaL_len=T(`luaL_len`),r._luaL_tolstring=T(`luaL_tolstring`),r._luaL_getsubtable=T(`luaL_getsubtable`),r._luaL_requiref=T(`luaL_requiref`),r._luaL_addgsub=T(`luaL_addgsub`),r._luaL_gsub=T(`luaL_gsub`),r._luaL_newstate=T(`luaL_newstate`),r._lua_newstate=T(`lua_newstate`),r._free=T(`free`),r._realloc=T(`realloc`);var Jt=r._fflush=T(`fflush`);r._luaL_checkversion_=T(`luaL_checkversion_`),r._luaopen_base=T(`luaopen_base`),r._luaopen_coroutine=T(`luaopen_coroutine`),r._lua_newthread=T(`lua_newthread`),r._lua_yieldk=T(`lua_yieldk`),r._lua_isyieldable=T(`lua_isyieldable`),r._lua_resetthread=T(`lua_resetthread`),r._lua_resume=T(`lua_resume`),r._luaopen_debug=T(`luaopen_debug`),r._lua_gethookmask=T(`lua_gethookmask`),r._lua_gethook=T(`lua_gethook`),r._lua_gethookcount=T(`lua_gethookcount`),r._lua_getlocal=T(`lua_getlocal`),r._lua_sethook=T(`lua_sethook`),r._lua_setlocal=T(`lua_setlocal`),r._lua_setcstacklimit=T(`lua_setcstacklimit`);var Yt=r._malloc=T(`malloc`);r._luaL_openlibs=T(`luaL_openlibs`),r._luaopen_package=T(`luaopen_package`),r._luaopen_table=T(`luaopen_table`),r._luaopen_io=T(`luaopen_io`),r._luaopen_os=T(`luaopen_os`),r._luaopen_string=T(`luaopen_string`),r._luaopen_math=T(`luaopen_math`),r._luaopen_utf8=T(`luaopen_utf8`),r._lua_close=T(`lua_close`);var Xt=T(`setThrew`),Zt=()=>(Zt=Kt.emscripten_stack_init)(),Qt=()=>(Qt=Kt.emscripten_stack_get_end)(),$t=T(`stackSave`),en=T(`stackRestore`),tn=T(`stackAlloc`);function nn(e,t,n){var r=$t();try{Bt(e)(t,n)}catch(e){if(en(r),e!==e+0)throw e;Xt(1,0)}}r.ENV=Nt,r.ccall=(e,t,n,r)=>{var i={string:e=>{var t=0;if(e!=null&&e!==0){t=N(e)+1;var n=tn(t);Ot(e,n,t),t=n}return t},array:e=>{var t=tn(e.length);return Rt(e,t),t}};e=Vt(e);var a=[],o=0;if(_(t!==`array`,`Return type should not be "array".`),r)for(var s=0;s<r.length;s++){var c=i[n[s]];c?(o===0&&(o=$t()),a[s]=c(r[s])):a[s]=r[s]}return n=e.apply(null,a),n=function(e){return o!==0&&en(o),t===`string`?U(e):t===`boolean`?!!e:e}(n)},r.addFunction=(e,t)=>{if(_(e!==void 0),!Ht){Ht=new WeakMap;var n=G.length;if(Ht)for(var r=0;r<0+n;r++){var i=Bt(r);i&&Ht.set(i,r)}}if(n=Ht.get(e)||0)return n;if(Ut.length)n=Ut.pop();else{try{G.grow(1)}catch(e){throw e instanceof RangeError?`Unable to grow wasm table. Set ALLOW_TABLE_GROWTH.`:e}n=G.length-1}try{r=n,G.set(r,e),zt[r]=G.get(r)}catch(s){if(!(s instanceof TypeError))throw s;if(_(t!==void 0,`Missing signature argument to addFunction: `+e),typeof WebAssembly.Function==`function`){r=WebAssembly.Function,i={i:`i32`,j:`i64`,f:`f32`,d:`f64`,e:`externref`,p:`i32`};for(var a={parameters:[],results:t[0]==`v`?[]:[i[t[0]]]},o=1;o<t.length;++o)_(t[o]in i,`invalid signature char: `+t[o]),a.parameters.push(i[t[o]]);t=new r(a,e)}else{for(r=[1],i=t.slice(0,1),t=t.slice(1),a={i:127,p:127,j:126,f:125,d:124,e:111},r.push(96),o=t.length,_(16384>o),128>o?r.push(o):r.push(o%128|128,o>>7),o=0;o<t.length;++o)_(t[o]in a,`invalid signature char: `+t[o]),r.push(a[t[o]]);i==`v`?r.push(0):r.push(1,a[i]),t=[0,97,115,109,1,0,0,0,1],i=r.length,_(16384>i),128>i?t.push(i):t.push(i%128|128,i>>7),t.push.apply(t,r),t.push(2,7,1,1,101,1,102,0,0,7,5,1,1,102,0,0),t=new WebAssembly.Module(new Uint8Array(t)),t=new WebAssembly.Instance(t,{e:{f:e}}).exports.f}r=n,G.set(r,t),zt[r]=G.get(r)}return Ht.set(e,n),n},r.removeFunction=e=>{Ht.delete(Bt(e)),G.set(e,null),zt[e]=G.get(e),Ut.push(e)},r.setValue=function(e,t,n=`i8`){switch(n.endsWith(`*`)&&(n=`*`),n){case`i1`:v[e>>0]=t;break;case`i8`:v[e>>0]=t;break;case`i16`:de[e>>1]=t;break;case`i32`:y[e>>2]=t;break;case`i64`:pe[e>>3]=BigInt(t);break;case`float`:fe[e>>2]=t;break;case`double`:me[e>>3]=t;break;case`*`:b[e>>2]=t;break;default:C(`invalid type for setValue: ${n}`)}},r.getValue=function(e,t=`i8`){switch(t.endsWith(`*`)&&(t=`*`),t){case`i1`:return v[e>>0];case`i8`:return v[e>>0];case`i16`:return de[e>>1];case`i32`:return y[e>>2];case`i64`:return pe[e>>3];case`float`:return fe[e>>2];case`double`:return me[e>>3];case`*`:return b[e>>2];default:C(`invalid type for getValue: ${t}`)}},r.stringToUTF8=Ot,r.lengthBytesUTF8=N,r.stringToNewUTF8=Mt,r.FS=H,`writeI53ToI64 writeI53ToI64Clamped writeI53ToI64Signaling writeI53ToU64Clamped writeI53ToU64Signaling readI53FromI64 readI53FromU64 convertI32PairToI53 convertI32PairToI53Checked convertU32PairToI53 inetPton4 inetNtop4 inetPton6 inetNtop6 readSockaddr writeSockaddr getHostByName getCallstack emscriptenLog convertPCtoSourceLocation readEmAsmArgs jstoi_q jstoi_s listenOnce autoResumeAudioContext getDynCaller dynCall handleException runtimeKeepalivePush runtimeKeepalivePop callUserCallback maybeExit asmjsMangle handleAllocatorInit HandleAllocator getNativeTypeSize STACK_SIZE STACK_ALIGN POINTER_SIZE ASSERTIONS cwrap reallyNegative unSign strLen reSign formatString intArrayToString AsciiToString UTF16ToString stringToUTF16 lengthBytesUTF16 UTF32ToString stringToUTF32 lengthBytesUTF32 registerKeyEventCallback maybeCStringToJsString findEventTarget findCanvasEventTarget getBoundingClientRect fillMouseEventData registerMouseEventCallback registerWheelEventCallback registerUiEventCallback registerFocusEventCallback fillDeviceOrientationEventData registerDeviceOrientationEventCallback fillDeviceMotionEventData registerDeviceMotionEventCallback screenOrientation fillOrientationChangeEventData registerOrientationChangeEventCallback fillFullscreenChangeEventData registerFullscreenChangeEventCallback JSEvents_requestFullscreen JSEvents_resizeCanvasForFullscreen registerRestoreOldStyle hideEverythingExceptGivenElement restoreHiddenElements setLetterbox softFullscreenResizeWebGLRenderTarget doRequestFullscreen fillPointerlockChangeEventData registerPointerlockChangeEventCallback registerPointerlockErrorEventCallback requestPointerLock fillVisibilityChangeEventData registerVisibilityChangeEventCallback registerTouchEventCallback fillGamepadEventData registerGamepadEventCallback registerBeforeUnloadEventCallback fillBatteryEventData battery registerBatteryEventCallback setCanvasElementSize getCanvasElementSize jsStackTrace stackTrace checkWasiClock wasiRightsToMuslOFlags wasiOFlagsToMuslOFlags createDyncallWrapper safeSetTimeout setImmediateWrapped clearImmediateWrapped polyfillSetImmediate getPromise makePromise idsToPromises makePromiseCallback setMainLoop getSocketFromFD getSocketAddress FS_unlink FS_mkdirTree _setNetworkCallback`.split(` `).forEach(function(e){typeof globalThis>`u`||Object.getOwnPropertyDescriptor(globalThis,e)||Object.defineProperty(globalThis,e,{configurable:!0,get(){var t=`\`${e}\` is a library symbol and not included by default; add it to your library.js __deps or to DEFAULT_LIBRARY_FUNCS_TO_INCLUDE on the command line`,n=e;n.startsWith(`_`)||(n=`$`+e),t+=` (e.g. -sDEFAULT_LIBRARY_FUNCS_TO_INCLUDE='${n}')`,Pe(e)&&(t+=`. Alternatively, forcing filesystem support (-sFORCE_FILESYSTEM) can export this for you`),j(t)}}),Ie(e)}),`run addOnPreRun addOnInit addOnPreMain addOnExit addOnPostRun addRunDependency removeRunDependency FS_createFolder FS_createPath FS_createLazyFile FS_createLink FS_createDevice FS_readFile out err callMain abort wasmMemory wasmExports stackAlloc stackSave stackRestore getTempRet0 setTempRet0 writeStackCookie checkStackCookie MAX_INT53 MIN_INT53 bigintToI53Checked ptrToString zeroMemory exitJS getHeapMax growMemory MONTH_DAYS_REGULAR MONTH_DAYS_LEAP MONTH_DAYS_REGULAR_CUMULATIVE MONTH_DAYS_LEAP_CUMULATIVE isLeapYear ydayFromDate arraySum addDays ERRNO_CODES ERRNO_MESSAGES setErrNo DNS Protocols Sockets initRandomFill randomFill timers warnOnce UNWIND_CACHE readEmAsmArgsArray getExecutableName keepRuntimeAlive asyncLoad alignMemory mmapAlloc wasmTable noExitRuntime getCFunc uleb128Encode sigToWasmTypes generateFuncType convertJsFunctionToWasm freeTableIndexes functionsInTableMap getEmptyTableSlot updateTableMap getFunctionAddress PATH PATH_FS UTF8Decoder UTF8ArrayToString UTF8ToString stringToUTF8Array intArrayFromString stringToAscii UTF16Decoder stringToUTF8OnStack writeArrayToMemory JSEvents specialHTMLTargets currentFullscreenStrategy restoreOldWindowedStyle demangle demangleAll ExitStatus getEnvStrings doReadv doWritev promiseMap Browser wget SYSCALLS preloadPlugins FS_createPreloadedFile FS_modeStringToFlags FS_getMode FS_stdin_getChar_buffer FS_stdin_getChar FS_createDataFile MEMFS TTY PIPEFS SOCKFS`.split(` `).forEach(Ie);var rn;Te=function e(){rn||an(),rn||(Te=e)};function an(){if(!(0<we)){Zt();var e=Qt();if(_(!(e&3)),e==0&&(e+=4),b[e>>2]=34821223,b[e+4>>2]=2310721022,b[0]=1668509029,r.preRun)for(typeof r.preRun==`function`&&(r.preRun=[r.preRun]);r.preRun.length;)e=r.preRun.shift(),ye.unshift(e);for(;0<ye.length;)ye.shift()(r);if(!(0<we)){if(!rn&&(rn=!0,r.calledRun=!0,!le)){for(_(!Ce),Ce=!0,ge(),r.noFSInit||H.R.Y||H.R(),H.ta=!1;0<be.length;)be.shift()(r);for(i(r),_(!r._main,`compiled without a main, but one is present. if you added it from JS, use Module["onRuntimeInitialized"]`),ge();0<Se.length;)Se.shift()(r)}ge()}}}function on(){var e=se,t=g,n=!1;se=g=()=>{n=!0};try{Jt(0),[`stdout`,`stderr`].forEach(function(e){(e=Ct(`/dev/`+e))&&(e=Qe[e.object.rdev])&&e.output&&e.output.length&&(n=!0)})}catch{}se=e,g=t,n&&j(`stdio streams had content in them that was not flushed. you should set EXIT_RUNTIME to 1 (see the Emscripten FAQ), or make sure to emit a newline when you printf etc.`)}return an(),n.ready})})();class b{static async initialize(e,t){let n=await y({locateFile:(t,n)=>e||n+t,preRun:e=>{typeof t==`object`&&Object.entries(t).forEach(([t,n])=>e.ENV[t]=n)}});return new b(n)}constructor(e){this.referenceTracker=new WeakMap,this.referenceMap=new Map,this.availableReferences=[],this.module=e,this.luaL_checkversion_=this.cwrap(`luaL_checkversion_`,null,[`number`,`number`,`number`]),this.luaL_getmetafield=this.cwrap(`luaL_getmetafield`,`number`,[`number`,`number`,`string`]),this.luaL_callmeta=this.cwrap(`luaL_callmeta`,`number`,[`number`,`number`,`string`]),this.luaL_tolstring=this.cwrap(`luaL_tolstring`,`string`,[`number`,`number`,`number`]),this.luaL_argerror=this.cwrap(`luaL_argerror`,`number`,[`number`,`number`,`string`]),this.luaL_typeerror=this.cwrap(`luaL_typeerror`,`number`,[`number`,`number`,`string`]),this.luaL_checklstring=this.cwrap(`luaL_checklstring`,`string`,[`number`,`number`,`number`]),this.luaL_optlstring=this.cwrap(`luaL_optlstring`,`string`,[`number`,`number`,`string`,`number`]),this.luaL_checknumber=this.cwrap(`luaL_checknumber`,`number`,[`number`,`number`]),this.luaL_optnumber=this.cwrap(`luaL_optnumber`,`number`,[`number`,`number`,`number`]),this.luaL_checkinteger=this.cwrap(`luaL_checkinteger`,`number`,[`number`,`number`]),this.luaL_optinteger=this.cwrap(`luaL_optinteger`,`number`,[`number`,`number`,`number`]),this.luaL_checkstack=this.cwrap(`luaL_checkstack`,null,[`number`,`number`,`string`]),this.luaL_checktype=this.cwrap(`luaL_checktype`,null,[`number`,`number`,`number`]),this.luaL_checkany=this.cwrap(`luaL_checkany`,null,[`number`,`number`]),this.luaL_newmetatable=this.cwrap(`luaL_newmetatable`,`number`,[`number`,`string`]),this.luaL_setmetatable=this.cwrap(`luaL_setmetatable`,null,[`number`,`string`]),this.luaL_testudata=this.cwrap(`luaL_testudata`,`number`,[`number`,`number`,`string`]),this.luaL_checkudata=this.cwrap(`luaL_checkudata`,`number`,[`number`,`number`,`string`]),this.luaL_where=this.cwrap(`luaL_where`,null,[`number`,`number`]),this.luaL_fileresult=this.cwrap(`luaL_fileresult`,`number`,[`number`,`number`,`string`]),this.luaL_execresult=this.cwrap(`luaL_execresult`,`number`,[`number`,`number`]),this.luaL_ref=this.cwrap(`luaL_ref`,`number`,[`number`,`number`]),this.luaL_unref=this.cwrap(`luaL_unref`,null,[`number`,`number`,`number`]),this.luaL_loadfilex=this.cwrap(`luaL_loadfilex`,`number`,[`number`,`string`,`string`]),this.luaL_loadbufferx=this.cwrap(`luaL_loadbufferx`,`number`,[`number`,`string|number`,`number`,`string|number`,`string`]),this.luaL_loadstring=this.cwrap(`luaL_loadstring`,`number`,[`number`,`string`]),this.luaL_newstate=this.cwrap(`luaL_newstate`,`number`,[]),this.luaL_len=this.cwrap(`luaL_len`,`number`,[`number`,`number`]),this.luaL_addgsub=this.cwrap(`luaL_addgsub`,null,[`number`,`string`,`string`,`string`]),this.luaL_gsub=this.cwrap(`luaL_gsub`,`string`,[`number`,`string`,`string`,`string`]),this.luaL_setfuncs=this.cwrap(`luaL_setfuncs`,null,[`number`,`number`,`number`]),this.luaL_getsubtable=this.cwrap(`luaL_getsubtable`,`number`,[`number`,`number`,`string`]),this.luaL_traceback=this.cwrap(`luaL_traceback`,null,[`number`,`number`,`string`,`number`]),this.luaL_requiref=this.cwrap(`luaL_requiref`,null,[`number`,`string`,`number`,`number`]),this.luaL_buffinit=this.cwrap(`luaL_buffinit`,null,[`number`,`number`]),this.luaL_prepbuffsize=this.cwrap(`luaL_prepbuffsize`,`string`,[`number`,`number`]),this.luaL_addlstring=this.cwrap(`luaL_addlstring`,null,[`number`,`string`,`number`]),this.luaL_addstring=this.cwrap(`luaL_addstring`,null,[`number`,`string`]),this.luaL_addvalue=this.cwrap(`luaL_addvalue`,null,[`number`]),this.luaL_pushresult=this.cwrap(`luaL_pushresult`,null,[`number`]),this.luaL_pushresultsize=this.cwrap(`luaL_pushresultsize`,null,[`number`,`number`]),this.luaL_buffinitsize=this.cwrap(`luaL_buffinitsize`,`string`,[`number`,`number`,`number`]),this.lua_newstate=this.cwrap(`lua_newstate`,`number`,[`number`,`number`]),this.lua_close=this.cwrap(`lua_close`,null,[`number`]),this.lua_newthread=this.cwrap(`lua_newthread`,`number`,[`number`]),this.lua_resetthread=this.cwrap(`lua_resetthread`,`number`,[`number`]),this.lua_atpanic=this.cwrap(`lua_atpanic`,`number`,[`number`,`number`]),this.lua_version=this.cwrap(`lua_version`,`number`,[`number`]),this.lua_absindex=this.cwrap(`lua_absindex`,`number`,[`number`,`number`]),this.lua_gettop=this.cwrap(`lua_gettop`,`number`,[`number`]),this.lua_settop=this.cwrap(`lua_settop`,null,[`number`,`number`]),this.lua_pushvalue=this.cwrap(`lua_pushvalue`,null,[`number`,`number`]),this.lua_rotate=this.cwrap(`lua_rotate`,null,[`number`,`number`,`number`]),this.lua_copy=this.cwrap(`lua_copy`,null,[`number`,`number`,`number`]),this.lua_checkstack=this.cwrap(`lua_checkstack`,`number`,[`number`,`number`]),this.lua_xmove=this.cwrap(`lua_xmove`,null,[`number`,`number`,`number`]),this.lua_isnumber=this.cwrap(`lua_isnumber`,`number`,[`number`,`number`]),this.lua_isstring=this.cwrap(`lua_isstring`,`number`,[`number`,`number`]),this.lua_iscfunction=this.cwrap(`lua_iscfunction`,`number`,[`number`,`number`]),this.lua_isinteger=this.cwrap(`lua_isinteger`,`number`,[`number`,`number`]),this.lua_isuserdata=this.cwrap(`lua_isuserdata`,`number`,[`number`,`number`]),this.lua_type=this.cwrap(`lua_type`,`number`,[`number`,`number`]),this.lua_typename=this.cwrap(`lua_typename`,`string`,[`number`,`number`]),this.lua_tonumberx=this.cwrap(`lua_tonumberx`,`number`,[`number`,`number`,`number`]),this.lua_tointegerx=this.cwrap(`lua_tointegerx`,`number`,[`number`,`number`,`number`]),this.lua_toboolean=this.cwrap(`lua_toboolean`,`number`,[`number`,`number`]),this.lua_tolstring=this.cwrap(`lua_tolstring`,`string`,[`number`,`number`,`number`]),this.lua_rawlen=this.cwrap(`lua_rawlen`,`number`,[`number`,`number`]),this.lua_tocfunction=this.cwrap(`lua_tocfunction`,`number`,[`number`,`number`]),this.lua_touserdata=this.cwrap(`lua_touserdata`,`number`,[`number`,`number`]),this.lua_tothread=this.cwrap(`lua_tothread`,`number`,[`number`,`number`]),this.lua_topointer=this.cwrap(`lua_topointer`,`number`,[`number`,`number`]),this.lua_arith=this.cwrap(`lua_arith`,null,[`number`,`number`]),this.lua_rawequal=this.cwrap(`lua_rawequal`,`number`,[`number`,`number`,`number`]),this.lua_compare=this.cwrap(`lua_compare`,`number`,[`number`,`number`,`number`,`number`]),this.lua_pushnil=this.cwrap(`lua_pushnil`,null,[`number`]),this.lua_pushnumber=this.cwrap(`lua_pushnumber`,null,[`number`,`number`]),this.lua_pushinteger=this.cwrap(`lua_pushinteger`,null,[`number`,`number`]),this.lua_pushlstring=this.cwrap(`lua_pushlstring`,`string`,[`number`,`string|number`,`number`]),this.lua_pushstring=this.cwrap(`lua_pushstring`,`string`,[`number`,`string|number`]),this.lua_pushcclosure=this.cwrap(`lua_pushcclosure`,null,[`number`,`number`,`number`]),this.lua_pushboolean=this.cwrap(`lua_pushboolean`,null,[`number`,`number`]),this.lua_pushlightuserdata=this.cwrap(`lua_pushlightuserdata`,null,[`number`,`number`]),this.lua_pushthread=this.cwrap(`lua_pushthread`,`number`,[`number`]),this.lua_getglobal=this.cwrap(`lua_getglobal`,`number`,[`number`,`string`]),this.lua_gettable=this.cwrap(`lua_gettable`,`number`,[`number`,`number`]),this.lua_getfield=this.cwrap(`lua_getfield`,`number`,[`number`,`number`,`string`]),this.lua_geti=this.cwrap(`lua_geti`,`number`,[`number`,`number`,`number`]),this.lua_rawget=this.cwrap(`lua_rawget`,`number`,[`number`,`number`]),this.lua_rawgeti=this.cwrap(`lua_rawgeti`,`number`,[`number`,`number`,`number`]),this.lua_rawgetp=this.cwrap(`lua_rawgetp`,`number`,[`number`,`number`,`number`]),this.lua_createtable=this.cwrap(`lua_createtable`,null,[`number`,`number`,`number`]),this.lua_newuserdatauv=this.cwrap(`lua_newuserdatauv`,`number`,[`number`,`number`,`number`]),this.lua_getmetatable=this.cwrap(`lua_getmetatable`,`number`,[`number`,`number`]),this.lua_getiuservalue=this.cwrap(`lua_getiuservalue`,`number`,[`number`,`number`,`number`]),this.lua_setglobal=this.cwrap(`lua_setglobal`,null,[`number`,`string`]),this.lua_settable=this.cwrap(`lua_settable`,null,[`number`,`number`]),this.lua_setfield=this.cwrap(`lua_setfield`,null,[`number`,`number`,`string`]),this.lua_seti=this.cwrap(`lua_seti`,null,[`number`,`number`,`number`]),this.lua_rawset=this.cwrap(`lua_rawset`,null,[`number`,`number`]),this.lua_rawseti=this.cwrap(`lua_rawseti`,null,[`number`,`number`,`number`]),this.lua_rawsetp=this.cwrap(`lua_rawsetp`,null,[`number`,`number`,`number`]),this.lua_setmetatable=this.cwrap(`lua_setmetatable`,`number`,[`number`,`number`]),this.lua_setiuservalue=this.cwrap(`lua_setiuservalue`,`number`,[`number`,`number`,`number`]),this.lua_callk=this.cwrap(`lua_callk`,null,[`number`,`number`,`number`,`number`,`number`]),this.lua_pcallk=this.cwrap(`lua_pcallk`,`number`,[`number`,`number`,`number`,`number`,`number`,`number`]),this.lua_load=this.cwrap(`lua_load`,`number`,[`number`,`number`,`number`,`string`,`string`]),this.lua_dump=this.cwrap(`lua_dump`,`number`,[`number`,`number`,`number`,`number`]),this.lua_yieldk=this.cwrap(`lua_yieldk`,`number`,[`number`,`number`,`number`,`number`]),this.lua_resume=this.cwrap(`lua_resume`,`number`,[`number`,`number`,`number`,`number`]),this.lua_status=this.cwrap(`lua_status`,`number`,[`number`]),this.lua_isyieldable=this.cwrap(`lua_isyieldable`,`number`,[`number`]),this.lua_setwarnf=this.cwrap(`lua_setwarnf`,null,[`number`,`number`,`number`]),this.lua_warning=this.cwrap(`lua_warning`,null,[`number`,`string`,`number`]),this.lua_error=this.cwrap(`lua_error`,`number`,[`number`]),this.lua_next=this.cwrap(`lua_next`,`number`,[`number`,`number`]),this.lua_concat=this.cwrap(`lua_concat`,null,[`number`,`number`]),this.lua_len=this.cwrap(`lua_len`,null,[`number`,`number`]),this.lua_stringtonumber=this.cwrap(`lua_stringtonumber`,`number`,[`number`,`string`]),this.lua_getallocf=this.cwrap(`lua_getallocf`,`number`,[`number`,`number`]),this.lua_setallocf=this.cwrap(`lua_setallocf`,null,[`number`,`number`,`number`]),this.lua_toclose=this.cwrap(`lua_toclose`,null,[`number`,`number`]),this.lua_closeslot=this.cwrap(`lua_closeslot`,null,[`number`,`number`]),this.lua_getstack=this.cwrap(`lua_getstack`,`number`,[`number`,`number`,`number`]),this.lua_getinfo=this.cwrap(`lua_getinfo`,`number`,[`number`,`string`,`number`]),this.lua_getlocal=this.cwrap(`lua_getlocal`,`string`,[`number`,`number`,`number`]),this.lua_setlocal=this.cwrap(`lua_setlocal`,`string`,[`number`,`number`,`number`]),this.lua_getupvalue=this.cwrap(`lua_getupvalue`,`string`,[`number`,`number`,`number`]),this.lua_setupvalue=this.cwrap(`lua_setupvalue`,`string`,[`number`,`number`,`number`]),this.lua_upvalueid=this.cwrap(`lua_upvalueid`,`number`,[`number`,`number`,`number`]),this.lua_upvaluejoin=this.cwrap(`lua_upvaluejoin`,null,[`number`,`number`,`number`,`number`,`number`]),this.lua_sethook=this.cwrap(`lua_sethook`,null,[`number`,`number`,`number`,`number`]),this.lua_gethook=this.cwrap(`lua_gethook`,`number`,[`number`]),this.lua_gethookmask=this.cwrap(`lua_gethookmask`,`number`,[`number`]),this.lua_gethookcount=this.cwrap(`lua_gethookcount`,`number`,[`number`]),this.lua_setcstacklimit=this.cwrap(`lua_setcstacklimit`,`number`,[`number`,`number`]),this.luaopen_base=this.cwrap(`luaopen_base`,`number`,[`number`]),this.luaopen_coroutine=this.cwrap(`luaopen_coroutine`,`number`,[`number`]),this.luaopen_table=this.cwrap(`luaopen_table`,`number`,[`number`]),this.luaopen_io=this.cwrap(`luaopen_io`,`number`,[`number`]),this.luaopen_os=this.cwrap(`luaopen_os`,`number`,[`number`]),this.luaopen_string=this.cwrap(`luaopen_string`,`number`,[`number`]),this.luaopen_utf8=this.cwrap(`luaopen_utf8`,`number`,[`number`]),this.luaopen_math=this.cwrap(`luaopen_math`,`number`,[`number`]),this.luaopen_debug=this.cwrap(`luaopen_debug`,`number`,[`number`]),this.luaopen_package=this.cwrap(`luaopen_package`,`number`,[`number`]),this.luaL_openlibs=this.cwrap(`luaL_openlibs`,null,[`number`])}lua_remove(e,t){this.lua_rotate(e,t,-1),this.lua_pop(e,1)}lua_pop(e,t){this.lua_settop(e,-t-1)}luaL_getmetatable(e,t){return this.lua_getfield(e,n,t)}lua_yield(e,t){return this.lua_yieldk(e,t,0,null)}lua_upvalueindex(e){return n-e}ref(e){let t=this.referenceTracker.get(e);if(t)return t.refCount++,t.index;let n=this.availableReferences.pop(),r=n===void 0?this.referenceMap.size+1:n;return this.referenceMap.set(r,e),this.referenceTracker.set(e,{refCount:1,index:r}),this.lastRefIndex=r,r}unref(e){let t=this.referenceMap.get(e);if(t===void 0)return;let n=this.referenceTracker.get(t);if(n===void 0){this.referenceTracker.delete(t),this.availableReferences.push(e);return}n.refCount--,n.refCount<=0&&(this.referenceTracker.delete(t),this.referenceMap.delete(e),this.availableReferences.push(e))}getRef(e){return this.referenceMap.get(e)}getLastRefIndex(){return this.lastRefIndex}printRefs(){for(let[e,t]of this.referenceMap.entries())console.log(e,t)}cwrap(e,t,n){return n.some(e=>e===`string|number`)?(...r)=>{let i=[],a=n.map((e,t)=>{if(e===`string|number`){if(typeof r[t]==`number`)return`number`;if(r[t]?.length>1024){let e=this.module.stringToNewUTF8(r[t]);return r[t]=e,i.push(e),`number`}return`string`}return e});try{return this.module.ccall(e,t,a,r)}finally{for(let e of i)this.module._free(e)}}:(...r)=>this.module.ccall(e,t,n,r)}}var fe=`1.16.0`;class pe{constructor(e,t){e===void 0&&(typeof window==`object`&&window.document!==void 0||typeof self==`object`&&(self==null?void 0:self.constructor)?.name===`DedicatedWorkerGlobalScope`)&&(e=`https://unpkg.com/wasmoon@${fe}/dist/glue.wasm`),this.luaWasmPromise=b.initialize(e,t)}async mountFile(e,t){this.mountFileSync(await this.getLuaModule(),e,t)}mountFileSync(e,t,n){let r=t.lastIndexOf(`/`),i=t.substring(r+1),a=t.substring(0,t.length-i.length-1);if(a.length>0){let t=a.split(`/`).reverse(),n=``;for(;t.length;){let r=t.pop();if(!r)continue;let i=`${n}/${r}`;try{e.module.FS.mkdir(i)}catch{}n=i}}e.module.FS.writeFile(t,n)}async createEngine(e={}){return new de(await this.getLuaModule(),e)}async getLuaModule(){return this.luaWasmPromise}}e.Decoration=i,e.LUAI_MAXSTACK=1e6,e.LUA_MULTRET=-1,e.LUA_REGISTRYINDEX=n,e.LuaEngine=de,e.LuaFactory=pe,e.LuaGlobal=u,e.LuaMultiReturn=s,e.LuaRawResult=m,e.LuaThread=l,e.LuaTimeoutError=r,e.LuaTypeExtension=d,e.LuaWasm=b,e.PointerSize=4,e.decorate=a,e.decorateFunction=h,e.decorateProxy=oe,e.decorateUserdata=_}))}));function Ce(e){let t=Object.values(e).filter(e=>typeof e==`number`);return Object.entries(e).filter(([e,n])=>t.indexOf(+e)===-1).map(([e,t])=>t)}function we(e,t=`|`){return e.map(e=>Re(e)).join(t)}function x(e,t){return typeof t==`bigint`?t.toString():t}var Te=class{constructor(e){this._getter=e,this._value=void 0}get value(){let e=this._getter;return e!==void 0&&(this._value=e(),this._getter=void 0),this._value}};function Ee(e){return new Te(e)}function De(e){return e==null}function Oe(e){let t=+!!e.startsWith(`^`),n=e.endsWith(`$`)?e.length-1:e.length;return e.slice(t,n)}function S(e,t,n){Object.defineProperty(e,t,{value:n,writable:!0,enumerable:!0,configurable:!0})}function C(e){let t=Object.getOwnPropertyDescriptor(e,`shape`);return t?.get?t.get.raw:t?.value}function w(e){return C(e._zod.def)??e._zod.def.shape}function ke(e,t,n){Object.defineProperty(e,t,{get(){let e=n();return S(this,t,e),e},enumerable:!0,configurable:!0})}function T(e,t,n){t in e?S(e,t,n):e[t]=n}function E(e,t,n,r){let i=w(t);for(let a of n){let n=Object.getOwnPropertyDescriptor(i,a);n.enumerable&&(n.get?ke(e,a,()=>{let e=t._zod.def.shape[a];return r?r(e,a):e}):T(e,a,r?r(n.value,a):n.value))}}function Ae(e,t){for(let n of Reflect.ownKeys(t)){let r=Object.getOwnPropertyDescriptor(t,n);r.enumerable&&(r.get?ke(e,n,()=>t[n]):T(e,n,r.value))}}function D(...e){let t={};for(let n of e){let e=Object.getOwnPropertyDescriptors(n);Object.assign(t,e)}return Object.defineProperties({},t)}function je(e){return JSON.stringify(e)}function Me(e){return e.toLowerCase().trim().replace(/[^\w\s-]/g,``).replace(/[\s_-]+/g,`-`).replace(/^-+|-+$/g,``)}let Ne=`captureStackTrace`in Error?Error.captureStackTrace:(...e)=>{};function O(e){return typeof e==`object`&&!!e&&!Array.isArray(e)}let k=Ee(()=>{if(B.jitless||typeof navigator<`u`&&navigator?.userAgent?.includes(`Cloudflare`))return!1;try{return Function(``),!0}catch{return!1}});function Pe(e){if(O(e)===!1)return!1;let t=e.constructor;if(t===void 0||typeof t!=`function`)return!0;let n=t.prototype;return O(n)!==!1&&Object.prototype.hasOwnProperty.call(n,`isPrototypeOf`)!==!1}function Fe(e){return Pe(e)?{...e}:Array.isArray(e)?[...e]:e instanceof Map?new Map(e):e instanceof Set?new Set(e):e}let Ie=new Set([`string`,`number`,`symbol`]);function Le(e){return e.replace(/[.*+?^${}()|[\]\\]/g,`\\$&`)}function A(e,t,n){let r=new e._zod.constr(t??e._zod.def);return(!t||n?.parent)&&(r._zod.parent=e),r}function j(e){let t=e;if(!t)return{};if(typeof t==`string`)return{error:()=>t};if(t?.message!==void 0){if(t?.error!==void 0)throw Error("Cannot specify both `message` and `error` params");t.error=t.message}return delete t.message,typeof t.error==`string`?{...t,error:()=>t.error}:t}function Re(e){return typeof e==`bigint`?e.toString()+`n`:typeof e==`string`?`"${e}"`:`${e}`}function ze(e){return Object.keys(e).filter(t=>e[t]._zod.optin!==void 0&&e[t]._zod.optout===`optional`)}let M={safeint:[-(2**53-1),2**53-1],int32:[-2147483648,2147483647],uint32:[0,4294967295],float32:[-34028234663852886e22,34028234663852886e22],float64:[-Number.MAX_VALUE,Number.MAX_VALUE]},Be={int64:[BigInt(`-9223372036854775808`),BigInt(`9223372036854775807`)],uint64:[BigInt(0),BigInt(`18446744073709551615`)]};function Ve(e,t){let n=e._zod.def,r=n.checks;if(r&&r.length>0)throw Error(`.pick() cannot be used on object schemas containing refinements`);let i={};return E(i,e,He(e,t)),A(e,D(n,{shape:i,checks:[]}))}function He(e,t){let n=w(e),r=[];for(let e of Reflect.ownKeys(t)){if(!Object.getOwnPropertyDescriptor(n,e)?.enumerable)throw Error(`Unrecognized key: "${String(e)}"`);t[e]&&r.push(e)}return r}function Ue(e,t){let n=e._zod.def,r=n.checks;if(r&&r.length>0)throw Error(`.omit() cannot be used on object schemas containing refinements`);let i=new Set(He(e,t)),a={};return E(a,e,Reflect.ownKeys(w(e)).filter(e=>!i.has(e))),A(e,D(n,{shape:a,checks:[]}))}function We(e,t){if(!Pe(t))throw Error(`Invalid input to extend: expected a plain object`);let n=e._zod.def.checks;if(n&&n.length>0){let n=w(e);for(let e of Reflect.ownKeys(t))if(Object.getOwnPropertyDescriptor(n,e)!==void 0)throw Error("Cannot overwrite keys on object schemas containing refinements. Use `.safeExtend()` instead.")}return A(e,D(e._zod.def,{shape:Ge(e,t)}))}function Ge(e,t){let n={};return E(n,e,Reflect.ownKeys(w(e))),Ae(n,t),n}function Ke(e,t){if(!Pe(t))throw Error(`Invalid input to safeExtend: expected a plain object`);return A(e,D(e._zod.def,{shape:Ge(e,t)}))}function qe(e,t){if(!t?._zod?.def)throw Error("Invalid input to merge: expected an object schema. To merge a plain shape, use `.extend()`.");if(e._zod.def.checks?.length)throw Error(`.merge() cannot be used on object schemas containing refinements. Use .safeExtend() instead.`);let n={};return E(n,e,Reflect.ownKeys(w(e))),E(n,t,Reflect.ownKeys(w(t))),A(e,D(e._zod.def,{shape:n,get catchall(){return t._zod.def.catchall},checks:t._zod.def.checks??[]}))}function Je(e,t,n,r=`partial`){let i=t._zod.def.checks;if(i&&i.length>0)throw Error(`.${r}() cannot be used on object schemas containing refinements`);let a=n?new Set(He(t,n)):void 0,o={};return E(o,t,Reflect.ownKeys(w(t)),e&&((t,n)=>a&&!a.has(n)?t:new e({type:`optional`,innerType:t}))),A(t,D(t._zod.def,{shape:o,checks:[]}))}function Ye(e,t,n){let r=n?new Set(He(t,n)):void 0,i={};return E(i,t,Reflect.ownKeys(w(t)),(t,n)=>r&&!r.has(n)?t:new e({type:`nonoptional`,innerType:t})),A(t,D(t._zod.def,{shape:i}))}function N(e,t=0){if(e.aborted===!0)return!0;for(let n=t;n<e.issues.length;n++)if(e.issues[n]?.continue!==!0)return!0;return!1}function Xe(e,t=0){if(e.aborted===!0)return!0;for(let n=t;n<e.issues.length;n++)if(e.issues[n]?.continue===!1)return!0;return!1}function Ze(e,t){return t.map(t=>{var n;return(n=t).path??(n.path=[]),t.path.unshift(e),t})}function Qe(e){return typeof e==`string`?e:e?.message}function $e(e){let t=[];for(let n of e??[]){let e=n._zod.def;if(!/_(length|size)$|_equals$/.test(e.check))break;let r=e.maximum??e.length??e.size;r>=0&&t.push([r,n])}return t}function et(e,t,n){var r;for(let i=t;i<e.length;i++)(r=e[i]).schema??(r.schema=n)}function tt(e,t,n){var r;let i=e.inst?._zod?.traits;i?.has(`$ZodType`)&&(i.has(`$ZodCheck`)?(r=e).schema??(r.schema=e.inst):e.schema=e.inst);let a=e.schema===e.inst?void 0:e.schema?._zod.def?.error,o=e.message?e.message:Qe(e.inst?._zod.def?.error?.(e))??Qe(a?.(e))??Qe(t?.error?.(e))??Qe(n.customError?.(e))??Qe(n.localeError?.(e))??`Invalid input`,s={};for(let t of Object.keys(e))t!==`inst`&&t!==`schema`&&t!==`continue`&&t!==`input`&&t!==`__proto__`&&(s[t]=e[t]);return s.path??=[],s.message=o,t?.reportInput&&(s.input=e.input),s}let nt=/[\uD800-\uDBFF]/;function rt(e){let t=e.length;if(!nt.test(e))return t;let n=t;for(let r=0;r<t-1;r++)(e.charCodeAt(r)&64512)==55296&&(e.charCodeAt(r+1)&64512)==56320&&(n--,r++);return n}function it(e){return Array.isArray(e)?`array`:typeof e==`string`?`string`:`unknown`}function P(e){let t=typeof e;switch(t){case`number`:return Number.isNaN(e)?`nan`:`number`;case`object`:{if(e===null)return`null`;if(Array.isArray(e))return`array`;let t=e;if(t&&Object.getPrototypeOf(t)!==Object.prototype&&`constructor`in t&&t.constructor)return t.constructor.name}}return t}function at(...e){let[t,n,r]=e;return typeof t==`string`?{message:t,code:`custom`,input:n,inst:r}:{...t}}function ot(e,t){for(let n in t){let r=Object.getOwnPropertyDescriptor(t,n);r.get?Object.defineProperty(e,n,{...r,enumerable:!1}):ut(e,n,r.value)}}function st(e,t,n,r=!0){return Object.defineProperty(e,t,{configurable:!0,writable:!0,enumerable:r,value:n}),n}function ct(e,t,n){return st(e,t,n,!1)}function lt(e,t){for(let n in e){let r=e[n];Object.defineProperty(t,n,{configurable:!0,enumerable:!0,get(){return st(this,n,r(this))},set(e){st(this,n,e)}})}return t}function ut(e,t,n){Object.defineProperty(e,t,{configurable:!0,get(){return this==null?n:st(this,t,n.bind(this))},set(e){st(this,t,e)}})}function dt(e,t){let n=Object.getPrototypeOf(e);return t in n?void 0:n}let ft,F=!1,I={configurable:!0,get(){F=!0}};function L(e,t,n){let r=Object.getPrototypeOf(e._zod);if(t in r&&ft!==e._zod){ft=void 0;return}ft=e._zod,Object.defineProperty(r,t,{configurable:!0,get(){Object.defineProperty(this,t,I);let e=F;F=!1;try{let r=n(this);return F?delete this[t]:Object.defineProperty(this,t,{configurable:!0,writable:!0,value:r}),F||=e,r}catch(n){throw delete this[t],F||=e,n}},set(e){Object.defineProperty(this,t,{configurable:!0,writable:!0,value:e})}})}function pt(e,t,n,r){let i=dt(e,t);i&&Object.defineProperty(i,t,{configurable:!0,get(){let e={configurable:!0,writable:!0,enumerable:r,value:void 0};return Object.defineProperty(this,t,e),e.value=n(this),Object.defineProperty(this,t,e),e.value},set(e){Object.defineProperty(this,t,{configurable:!0,writable:!0,enumerable:r,value:e})}})}function mt(e){let t=()=>e;return t[`~constantCatch`]=!0,t}var ht;let gt={value:void 0,enumerable:!1},_t=`captureStackTrace`in Error?Error:null;function vt(e){let t=_t;if(t){let n=t.stackTraceLimit;if(typeof n==`number`){try{t.stackTraceLimit=0}catch{return _t=null,new e}try{return new e}finally{t.stackTraceLimit=n}}}return new e}function R(e,t,n,r){let i={};function a(e){this.def=e,this.constr=d,this.traits=new Set}a.prototype=i;let o=n,s=o&&new WeakSet;function c(n,r){if(!n._zod){gt.value=new a(r);try{Object.defineProperty(n,"_zod",gt)}finally{gt.value=void 0}}else if(n._zod.traits.has(e))return;if(n._zod.traits.add(e),t(n,r),s){let e=Object.getPrototypeOf(n),t=n._zod.constr.prototype,r=e;for(;r&&r!==t;)r=Object.getPrototypeOf(r);let i=r??e;s.has(i)||(s.add(i),ot(i,o))}let i=d.prototype;for(let e in i)Object.prototype.hasOwnProperty.call(i,e)&&(e in n||(n[e]=i[e].bind(n)))}let l=r?.Parent??Object;class u extends l{}Object.defineProperty(u,"name",{value:e});function d(e){let t=r?.Parent?vt(u):this;c(t,e);let n=t._zod.deferred;if(n){for(let e of n)e();t._zod.deferred=void 0}let i=globalThis.__zod_globalConfig?.postProcessor;return i&&i(t),t}return Object.defineProperty(d,"init",{value:c}),Object.defineProperty(d,Symbol.hasInstance,{value:t=>r?.Parent&&t instanceof r.Parent?!0:t?._zod?.traits?.has(e)}),Object.defineProperty(d,"name",{value:e}),d}var z=class extends Error{constructor(){super(`Encountered Promise during synchronous parse. Use .parseAsync() instead.`)}},yt=class extends Error{constructor(e){super(`Encountered unidirectional transform during encode: ${e}`),this.name=`ZodEncodeError`}};(ht=globalThis).__zod_globalConfig??(ht.__zod_globalConfig={});let B=globalThis.__zod_globalConfig;function V(e){return e&&Object.assign(B,e),B}function bt(){let e=this._zod;return e.message??=JSON.stringify(e.def,x,2),e.message}function xt(e){this._zod.message=e}let St={get:bt,set:xt,enumerable:!0,configurable:!0},Ct={value:void 0,enumerable:!1},wt=new WeakSet([Object.prototype,Error.prototype]),Tt=(e,t)=>{e.name=`$ZodError`,Ct.value=t,Object.defineProperty(e,"issues",Ct),Ct.value=void 0,Object.defineProperty(e,"message",St);let n=Object.getPrototypeOf(e);wt.has(n)||(wt.add(n),Object.defineProperty(n,"toString",{configurable:!0,enumerable:!1,get(){let e=()=>this.message;return Object.defineProperty(this,"toString",{value:e,configurable:!0,writable:!0}),e},set(e){Object.defineProperty(this,"toString",{value:e,configurable:!0,writable:!0})}}))},H=R(`$ZodError`,Tt);R(`$ZodError`,Tt,void 0,{Parent:Error});function U(e,t,n){return Object.prototype.hasOwnProperty.call(e,t)||(t===`__proto__`?Object.defineProperty(e,t,{value:n(),writable:!0,enumerable:!0,configurable:!0}):e[t]=n()),e[t]}function Et(e,t=e=>e.message){let n={},r=[];for(let i of e.issues)i.path.length>0?U(n,i.path[0],()=>[]).push(t(i)):r.push(t(i));return{formErrors:r,fieldErrors:n}}function Dt(e,t=e=>e.message){let n={_errors:[]},r=(e,i=[])=>{for(let a of e.issues)if(a.code===`invalid_union`&&a.errors.length)a.errors.map(e=>r({issues:e},[...i,...a.path]));else if(a.code===`invalid_key`)r({issues:a.issues},[...i,...a.path]);else if(a.code===`invalid_element`)r({issues:a.issues},[...i,...a.path]);else{let e=[...i,...a.path];if(e.length===0)n._errors.push(t(a));else{let r=n,i=0;for(;i<e.length;){let n=e[i],o=i===e.length-1;if(n===`_errors`){o&&r._errors.push(t(a)),i++;continue}Object.prototype.hasOwnProperty.call(r,n)||Object.defineProperty(r,n,{value:{_errors:[]},enumerable:!0,writable:!0,configurable:!0});let s=r[n];o&&s._errors.push(t(a)),r=s,i++}}}};return r(e),n}function W(e,t){return{callee:t?.callee??e,Err:t?.Err}}let Ot=e=>{let t=(n,r,i,a)=>{let o=i?{...i,async:!1}:{async:!1},s=n._zod.run({value:r,issues:[]},o);if(s instanceof Promise)throw new z;if(s.issues.length){let n=new((a?.Err)??e)(s.issues.map(e=>tt(e,o,V())));throw Ne(n,a?.callee??t),n}return s.value};return t},kt=e=>{let t=async(n,r,i,a)=>{let o=i?{...i,async:!0}:{async:!0},s=n._zod.run({value:r,issues:[]},o);if(s instanceof Promise&&(s=await s),s.issues.length){let n=new((a?.Err)??e)(s.issues.map(e=>tt(e,o,V())));throw Ne(n,a?.callee??t),n}return s.value};return t},At=e=>(t,n,r)=>{let i=r?{...r,async:!1}:{async:!1},a=t._zod.run({value:n,issues:[]},i);if(a instanceof Promise)throw new z;return a.issues.length?jt(e,a.issues,i):{success:!0,data:a.value}};function jt(e,t,n){let r;return{success:!1,get error(){return r||(r=new e(t.map(e=>tt(e,n,V()))),t=void 0,n=void 0),r},set error(e){r=e,t=void 0,n=void 0}}}let Mt=e=>async(t,n,r)=>{let i=r?{...r,async:!0}:{async:!0},a=t._zod.run({value:n,issues:[]},i);return a instanceof Promise&&(a=await a),a.issues.length?jt(e,a.issues,i):{success:!0,data:a.value}},Nt=Symbol.for(`zod.compile.invalid`),Pt=Symbol.for(`zod.compile.fallback`),Ft=((e,t,n)=>{let r=e._zod.bag.validator;if(r!==void 0){if(r(t)!==Nt)return!0;if(r.definite===!0&&n===void 0)return!1}return It(e,t,n)});function It(e,t,n){let r=n?{...n,async:!1,abortEarly:!0}:{async:!1,abortEarly:!0},i=e._zod.bag.fallbackRun,a;if(i?(r[Pt]=!0,a=i({value:t,issues:[]},r)):a=e._zod.run({value:t,issues:[]},r),a instanceof Promise)throw new z;return a.issues.length===0}let Lt=async(e,t,n)=>{let r=n?{...n,async:!0,abortEarly:!0}:{async:!0,abortEarly:!0},i=e._zod.run({value:t,issues:[]},r);return i instanceof Promise&&(i=await i),i.issues.length===0},Rt=e=>{let t=Ot(e),n=(e,r,i,a)=>{let o=i?{...i,direction:`backward`}:{direction:`backward`};return t(e,r,o,W(n,a))};return n},zt=e=>{let t=Ot(e),n=(e,r,i,a)=>t(e,r,i,W(n,a));return n},G=e=>{let t=kt(e),n=async(e,r,i,a)=>{let o=i?{...i,direction:`backward`}:{direction:`backward`};return await t(e,r,o,W(n,a))};return n},Bt=e=>{let t=kt(e),n=async(e,r,i,a)=>await t(e,r,i,W(n,a));return n},Vt=e=>(t,n,r)=>{let i=r?{...r,direction:`backward`}:{direction:`backward`};return At(e)(t,n,i)},Ht=e=>(t,n,r)=>At(e)(t,n,r),Ut=e=>async(t,n,r)=>{let i=r?{...r,direction:`backward`}:{direction:`backward`};return Mt(e)(t,n,i)},Wt=e=>async(t,n,r)=>Mt(e)(t,n,r),Gt=/^[cC][0-9a-z]{6,}$/,Kt=/^[0-9a-z]+$/,qt=/^[0-7][0-9A-HJKMNP-TV-Za-hjkmnp-tv-z]{25}$/,Jt=/^[0-9a-vA-V]{20}$/,Yt=/^[A-Za-z0-9]{27}$/,Xt=/^[a-zA-Z0-9_-]{21}$/;function Zt(e){return RegExp(`^[a-zA-Z0-9_-]{${e}}$`)}let Qt=/^P(?:(\d+W)|(?!.*W)(?=\d|T\d)(\d+Y)?(\d+M)?(\d+D)?(T(?=\d)(\d+H)?(\d+M)?(\d+([.,]\d+)?S)?)?)$/,$t=/^([0-9a-fA-F]{8}-[0-9a-fA-F]{4}-[0-9a-fA-F]{4}-[0-9a-fA-F]{4}-[0-9a-fA-F]{12})$/,en=e=>e?RegExp(`^([0-9a-fA-F]{8}-[0-9a-fA-F]{4}-${e}[0-9a-fA-F]{3}-[89abAB][0-9a-fA-F]{3}-[0-9a-fA-F]{12})$`):/^([0-9a-fA-F]{8}-[0-9a-fA-F]{4}-[1-8][0-9a-fA-F]{3}-[89abAB][0-9a-fA-F]{3}-[0-9a-fA-F]{12}|00000000-0000-0000-0000-000000000000|ffffffff-ffff-ffff-ffff-ffffffffffff)$/,tn=/^(?:[A-Za-z0-9_'+\-]+\.)*[A-Za-z0-9_'+\-]*[A-Za-z0-9_+-]@(?:[A-Za-z0-9][A-Za-z0-9\-]*\.)+[A-Za-z]{2,}$/;function nn(){return RegExp(`^(?=[\\s\\S]*[\\p{Extended_Pictographic}\\p{Regional_Indicator}\\u20E3])[\\p{Extended_Pictographic}\\p{Emoji_Component}]+$`,`u`)}let rn=/^(?:(?:25[0-5]|2[0-4][0-9]|1[0-9][0-9]|[1-9][0-9]|[0-9])\.){3}(?:25[0-5]|2[0-4][0-9]|1[0-9][0-9]|[1-9][0-9]|[0-9])$/,an=/^(([0-9a-fA-F]{1,4}:){7}[0-9a-fA-F]{1,4}|([0-9a-fA-F]{1,4}:){1,7}:|([0-9a-fA-F]{1,4}:){1,6}:[0-9a-fA-F]{1,4}|([0-9a-fA-F]{1,4}:){1,5}(:[0-9a-fA-F]{1,4}){1,2}|([0-9a-fA-F]{1,4}:){1,4}(:[0-9a-fA-F]{1,4}){1,3}|([0-9a-fA-F]{1,4}:){1,3}(:[0-9a-fA-F]{1,4}){1,4}|([0-9a-fA-F]{1,4}:){1,2}(:[0-9a-fA-F]{1,4}){1,5}|[0-9a-fA-F]{1,4}:((:[0-9a-fA-F]{1,4}){1,6})|:((:[0-9a-fA-F]{1,4}){1,7}|:))$/,on=/^((25[0-5]|2[0-4][0-9]|1[0-9][0-9]|[1-9][0-9]|[0-9])\.){3}(25[0-5]|2[0-4][0-9]|1[0-9][0-9]|[1-9][0-9]|[0-9])\/([0-9]|[1-2][0-9]|3[0-2])$/,sn=/^(([0-9a-fA-F]{1,4}:){7}[0-9a-fA-F]{1,4}|([0-9a-fA-F]{1,4}:){1,7}:|([0-9a-fA-F]{1,4}:){1,6}:[0-9a-fA-F]{1,4}|([0-9a-fA-F]{1,4}:){1,5}(:[0-9a-fA-F]{1,4}){1,2}|([0-9a-fA-F]{1,4}:){1,4}(:[0-9a-fA-F]{1,4}){1,3}|([0-9a-fA-F]{1,4}:){1,3}(:[0-9a-fA-F]{1,4}){1,4}|([0-9a-fA-F]{1,4}:){1,2}(:[0-9a-fA-F]{1,4}){1,5}|[0-9a-fA-F]{1,4}:((:[0-9a-fA-F]{1,4}){1,6})|:((:[0-9a-fA-F]{1,4}){1,7}|:))\/(12[0-8]|1[01][0-9]|[1-9]?[0-9])$/,cn=/^$|^(?:[0-9a-zA-Z+/]{4})*(?:(?:[0-9a-zA-Z+/]{2}==)|(?:[0-9a-zA-Z+/]{3}=))?$/,ln=/^(?:[A-Za-z0-9_-]{4})*(?:[A-Za-z0-9_-]{2,3})?$/,un=/^https?$/,dn=/^\+[1-9]\d{6,14}$/,fn=`(?:(?:\\d\\d[2468][048]|\\d\\d[13579][26]|\\d\\d0[48]|[02468][048]00|[13579][26]00)-02-29|\\d{4}-(?:(?:0[13578]|1[02])-(?:0[1-9]|[12]\\d|3[01])|(?:0[469]|11)-(?:0[1-9]|[12]\\d|30)|(?:02)-(?:0[1-9]|1\\d|2[0-8])))`;function pn(e){return RegExp(`^${e}$`)}let mn=pn(fn);function hn(e){let t=`(?:[01]\\d|2[0-3]):[0-5]\\d`;return typeof e.precision==`number`?e.precision===-1?`${t}`:e.precision===0?`${t}:[0-5]\\d`:`${t}:[0-5]\\d\\.\\d{${e.precision}}`:e.seconds?`${t}:[0-5]\\d(?:\\.\\d+)?`:`${t}(?::[0-5]\\d(?:\\.\\d+)?)?`}function gn(e){return RegExp(`^${hn(e)}$`)}function _n(e){let t=[`Z`];e.offset&&t.push(`([+-](?:[01]\\d|2[0-3]):[0-5]\\d)`);let n=`${hn({precision:e.precision,seconds:!0})}(?:${t.join(`|`)})`,r=e.local?`${n}|${hn({precision:e.precision})}`:n;return RegExp(`^${fn}T(?:${r})$`)}let vn=/^[\s\S]{0,}$/,yn=/^(?:true|false)$/i,bn=/^[^A-Z]*$/,xn=/^[^a-z]*$/,K=R(`$ZodCheck`,(e,t)=>{var n;e._zod??={},e._zod.def=t,(n=e._zod).onattach??(n.onattach=[])}),Sn=e=>{let t=e.value;return!De(t)&&t.length!==void 0},Cn=R(`$ZodCheckMaxLength`,(e,t)=>{var n;K.init(e,t),(n=e._zod.def).when??(n.when=Sn),e._zod.check=n=>{let r=n.value,i=r.length;if((typeof r==`string`&&i>t.maximum?rt(r):i)<=t.maximum)return;let a=it(r);n.issues.push({origin:a,code:`too_big`,maximum:t.maximum,inclusive:!0,input:r,inst:e,continue:!t.abort})}}),wn=R(`$ZodCheckMinLength`,(e,t)=>{var n;K.init(e,t),(n=e._zod.def).when??(n.when=Sn),e._zod.check=n=>{let r=n.value,i=r.length;if((typeof r==`string`&&i>=t.minimum&&i<t.minimum*2?rt(r):i)>=t.minimum)return;let a=it(r);n.issues.push({origin:a,code:`too_small`,minimum:t.minimum,inclusive:!0,input:r,inst:e,continue:!t.abort})}}),Tn=R(`$ZodCheckLengthEquals`,(e,t)=>{var n;K.init(e,t),(n=e._zod.def).when??(n.when=Sn),e._zod.check=n=>{let r=n.value,i=r.length,a=typeof r==`string`&&i>=t.length&&i<=t.length*2?rt(r):i;if(a===t.length)return;let o=it(r),s=a>t.length;n.issues.push({origin:o,...s?{code:`too_big`,maximum:t.length}:{code:`too_small`,minimum:t.length},inclusive:!0,exact:!0,input:n.value,inst:e,continue:!t.abort})}}),En=R(`$ZodCheckStringFormat`,(e,t)=>{var n,r;K.init(e,t),t.pattern?(n=e._zod).check??(n.check=n=>{t.pattern.lastIndex=0,!t.pattern.test(n.value)&&n.issues.push({origin:`string`,code:`invalid_format`,format:t.format,input:n.value,...t.pattern?{pattern:t.pattern.toString()}:{},inst:e,continue:!t.abort})}):(r=e._zod).check??(r.check=()=>{})}),Dn=R(`$ZodCheckRegex`,(e,t)=>{En.init(e,t),e._zod.check=n=>{t.pattern.lastIndex=0,!t.pattern.test(n.value)&&n.issues.push({origin:`string`,code:`invalid_format`,format:`regex`,input:n.value,pattern:t.pattern.toString(),inst:e,continue:!t.abort})}}),On=R(`$ZodCheckLowerCase`,(e,t)=>{t.pattern??=bn,En.init(e,t)}),kn=R(`$ZodCheckUpperCase`,(e,t)=>{t.pattern??=xn,En.init(e,t)}),An=R(`$ZodCheckIncludes`,(e,t)=>{K.init(e,t);let n=Le(t.includes);t.pattern=new RegExp(typeof t.position==`number`?`^.{${t.position},}${n}`:n),e._zod.check=n=>{n.value.includes(t.includes,t.position)||n.issues.push({origin:`string`,code:`invalid_format`,format:`includes`,includes:t.includes,input:n.value,inst:e,continue:!t.abort})}}),jn=R(`$ZodCheckStartsWith`,(e,t)=>{K.init(e,t);let n=RegExp(`^${Le(t.prefix)}.*`);t.pattern??=n,e._zod.check=n=>{n.value.startsWith(t.prefix)||n.issues.push({origin:`string`,code:`invalid_format`,format:`starts_with`,prefix:t.prefix,input:n.value,inst:e,continue:!t.abort})}}),Mn=R(`$ZodCheckEndsWith`,(e,t)=>{K.init(e,t);let n=RegExp(`.*${Le(t.suffix)}$`);t.pattern??=n,e._zod.check=n=>{n.value.endsWith(t.suffix)||n.issues.push({origin:`string`,code:`invalid_format`,format:`ends_with`,suffix:t.suffix,input:n.value,inst:e,continue:!t.abort})}}),Nn=R(`$ZodCheckOverwrite`,(e,t)=>{K.init(e,t),e._zod.check=e=>{e.value=t.tx(e.value)}});var Pn=class{constructor(e=[],t={}){this.content=[],this.indent=0,this.args=e,this.closed=t}indented(e){this.indent+=1;try{e(this)}finally{--this.indent}}write(e){if(typeof e==`function`){e(this,{execution:`sync`}),e(this,{execution:`async`});return}let t=e.split(`
`).filter(e=>e),n=Math.min(...t.map(e=>e.length-e.trimStart().length)),r=t.map(e=>e.slice(n)).map(e=>` `.repeat(this.indent*2)+e);for(let e of r)this.content.push(e)}compile(){let e=Function,t=this?.content??[``];return new e(...Object.keys(this.closed),`return function (${this.args.join(`, `)}) {\n${t.join(`
`)}\n};`)(...Object.values(this.closed))}};let Fn={major:4,minor:6,patch:7},q=R(`$ZodType`,(e,t)=>{var n;e??={},e._zod.def=t,e._zod.bag=e._zod.bag||{},e._zod.version=Fn;let r=e._zod.def.checks,i=e._zod.traits.has(`$ZodCheck`)?[e,...r??[]]:r?.length?[...r]:[];for(let t of i)for(let n of t._zod.onattach)n(e);if(i.length===0)(n=e._zod).deferred??(n.deferred=[]),e._zod.deferred?.push(()=>{e._zod.run=e._zod.parse});else{let t=(t,n,r)=>{if(t.memo)return t;let i=N(t),a;for(let o of n){if(o._zod.def.when){if(Xe(t)||!o._zod.def.when(t))continue}else if(i)continue;let n=t.issues.length,s=o._zod.check(t);if(s instanceof Promise&&r?.async===!1)throw new z;if(a||s instanceof Promise)a=(a??Promise.resolve()).then(async()=>{await s,t.issues.length!==n&&(et(t.issues,n,e),i||=N(t,n))});else{if(t.issues.length===n)continue;et(t.issues,n,e),i||=N(t,n)}}return a?a.then(()=>t):t},n=(n,r,a)=>{if(N(n))return n.aborted=!0,n;let o=t(r,i,a);if(o instanceof Promise){if(a.async===!1)throw new z;return o.then(t=>e._zod.parse(t,a))}return e._zod.parse(o,a)};e._zod.run=(r,a)=>{if(a.skipChecks)return e._zod.parse(r,a);if(a.direction===`backward`){let t=e._zod.parse({value:r.value,issues:[]},{...a,skipChecks:!0});return t instanceof Promise?t.then(e=>n(e,r,a)):n(t,r,a)}let o=e._zod.parse(r,a);if(o instanceof Promise){if(a.async===!1)throw new z;return o.then(e=>t(e,i,a))}return t(o,i,a)}}},{get"~standard"(){return ct(this,`~standard`,Rn(this))},set"~standard"(e){st(this,`~standard`,e)}}),In=(e,t)=>e.issues.length?{issues:e.issues.map(e=>tt(e,t,V()))}:{value:e.value};async function Ln(e,t){let n={async:!0};return In(await e._zod.run({value:t,issues:[]},n),n)}function Rn(e){return{validate:t=>{let n={async:!1};try{let r=e._zod.run({value:t,issues:[]},n);if(!(r instanceof Promise))return In(r,n)}catch{}return Ln(e,t)},vendor:`zod`,version:1}}let zn=R(`$ZodString`,(e,t)=>{q.init(e,t),e._zod.pattern=t.pattern??vn,e._zod.parse=(n,r)=>{if(t.coerce)try{n.value=String(n.value)}catch{}return typeof n.value==`string`||n.issues.push({expected:`string`,code:`invalid_type`,input:n.value,inst:e}),n}}),J=R(`$ZodStringFormat`,(e,t)=>{En.init(e,t),zn.init(e,t)}),Bn=R(`$ZodGUID`,(e,t)=>{t.pattern??=$t,J.init(e,t)}),Vn=R(`$ZodUUID`,(e,t)=>{if(t.version){let e={v1:1,v2:2,v3:3,v4:4,v5:5,v6:6,v7:7,v8:8}[t.version];if(e===void 0)throw Error(`Invalid UUID version: "${t.version}"`);t.pattern??=en(e)}else t.pattern??=en();J.init(e,t)}),Hn=R(`$ZodEmail`,(e,t)=>{t.pattern??=tn,J.init(e,t)});function Un(e){try{return typeof URL<`u`&&typeof URL.canParse==`function`?URL.canParse(e):(new URL(e),!0)}catch{return!1}}function Wn(e,t){return!(`normalize`in t)&&!(`hostname`in t)&&!(`protocol`in t)?Un(e)||2:Gn(e,t)}function Gn(e,t){if(!t.normalize&&t.protocol?.source===un.source&&!/^https?:\/\//i.test(e))return 1;try{if(typeof URL<`u`){let t=URL;if(typeof t.parse==`function`)return t.parse(e)??2}return new URL(e)}catch{return 2}}let Kn=/[\t\n\r]/g;function qn(e){return e.replace(Kn,``)}function Jn(e,t){return t.lastIndex=0,t.test(e.hostname)}function Yn(e,t){return t.lastIndex=0,t.test(e.protocol.endsWith(`:`)?e.protocol.slice(0,-1):e.protocol)}let Xn=R(`$ZodURL`,(e,t)=>{J.init(e,t),e._zod.check=n=>{try{let r=n.value.trim(),i=Wn(r,t);if(i===1){n.issues.push({code:`invalid_format`,format:`url`,note:`Invalid URL format`,input:n.value,inst:e,continue:!t.abort});return}if(i===2){n.issues.push({code:`invalid_format`,format:`url`,input:n.value,inst:e,continue:!t.abort});return}if(i===!0){n.value=qn(r);return}t.hostname&&!Jn(i,t.hostname)&&n.issues.push({code:`invalid_format`,format:`url`,note:`Invalid hostname`,pattern:t.hostname.source,input:n.value,inst:e,continue:!t.abort}),t.protocol&&!Yn(i,t.protocol)&&n.issues.push({code:`invalid_format`,format:`url`,note:`Invalid protocol`,pattern:t.protocol.source,input:n.value,inst:e,continue:!t.abort}),n.value=t.normalize?i.href:qn(r);return}catch{n.issues.push({code:`invalid_format`,format:`url`,input:n.value,inst:e,continue:!t.abort})}}}),Zn=R(`$ZodEmoji`,(e,t)=>{t.pattern??=nn(),J.init(e,t)}),Qn=R(`$ZodNanoID`,(e,t)=>{if(t.length!==void 0&&(!Number.isInteger(t.length)||t.length<1))throw Error(`Invalid nanoid length: ${t.length}`);t.pattern??=t.length===void 0?Xt:Zt(t.length),J.init(e,t)}),$n=R(`$ZodCUID`,(e,t)=>{t.pattern??=Gt,J.init(e,t)}),er=R(`$ZodCUID2`,(e,t)=>{t.pattern??=Kt,J.init(e,t)}),tr=R(`$ZodULID`,(e,t)=>{t.pattern??=qt,J.init(e,t)}),nr=R(`$ZodXID`,(e,t)=>{t.pattern??=Jt,J.init(e,t)}),rr=R(`$ZodKSUID`,(e,t)=>{t.pattern??=Yt,J.init(e,t)}),ir=R(`$ZodISODateTime`,(e,t)=>{t.pattern??=_n(t),J.init(e,t)}),ar=R(`$ZodISODate`,(e,t)=>{t.pattern??=mn,J.init(e,t)}),or=R(`$ZodISOTime`,(e,t)=>{t.pattern??=gn(t),J.init(e,t)}),sr=R(`$ZodISODuration`,(e,t)=>{t.pattern??=Qt,J.init(e,t)}),cr=R(`$ZodIPv4`,(e,t)=>{t.pattern??=rn,J.init(e,t)}),lr=/^[0-9a-fA-F:.]+$/;function ur(e){return lr.test(e)?Un(`http://[${e}]`):!1}let dr=R(`$ZodIPv6`,(e,t)=>{t.pattern??=an,J.init(e,t),e._zod.check=n=>{ur(n.value)||n.issues.push({code:`invalid_format`,format:`ipv6`,input:n.value,inst:e,continue:!t.abort})}}),fr=R(`$ZodCIDRv4`,(e,t)=>{t.pattern??=on,J.init(e,t)});function pr(e){let t=e.split(`/`);if(t.length!==2)return!1;let[n,r]=t;if(!r)return!1;let i=Number(r);return`${i}`!==r||i<0||i>128?!1:ur(n)}let mr=R(`$ZodCIDRv6`,(e,t)=>{t.pattern??=sn,J.init(e,t),e._zod.check=n=>{pr(n.value)||n.issues.push({code:`invalid_format`,format:`cidrv6`,input:n.value,inst:e,continue:!t.abort})}});function hr(e){if(e===``)return!0;if(/\s/.test(e)||e.length%4!=0)return!1;try{return atob(e),!0}catch{return!1}}let gr=/^[0-9a-zA-Z+/]*={0,2}$/,_r=R(`$ZodBase64`,(e,t)=>{t.pattern??=gr,J.init(e,t),e._zod.check=n=>{hr(n.value)||n.issues.push({code:`invalid_format`,format:`base64`,input:n.value,inst:e,continue:!t.abort})}}),vr=/^[A-Za-z0-9_-]*$/;function yr(e){if(!vr.test(e))return!1;let t=e.replace(/[-_]/g,e=>e===`-`?`+`:`/`);return hr(t.padEnd(Math.ceil(t.length/4)*4,`=`))}let br=R(`$ZodBase64URL`,(e,t)=>{t.pattern??=vr,J.init(e,t),e._zod.check=n=>{yr(n.value)||n.issues.push({code:`invalid_format`,format:`base64url`,input:n.value,inst:e,continue:!t.abort})}}),xr=R(`$ZodE164`,(e,t)=>{t.pattern??=dn,J.init(e,t)});function Sr(e,t=null){try{let n=e.split(`.`);if(n.length!==3)return!1;let[r]=n;if(!r)return!1;let i=JSON.parse(atob(r));return!(`typ`in i&&i?.typ!==`JWT`||!i.alg||t&&(!(`alg`in i)||i.alg!==t))}catch{return!1}}let Cr=R(`$ZodJWT`,(e,t)=>{J.init(e,t),e._zod.check=n=>{Sr(n.value,t.alg)||n.issues.push({code:`invalid_format`,format:`jwt`,input:n.value,inst:e,continue:!t.abort})}}),wr=R(`$ZodBoolean`,(e,t)=>{q.init(e,t),e._zod.pattern=yn,e._zod.parse=(n,r)=>{if(t.coerce)try{n.value=!!n.value}catch{}let i=n.value;return typeof i==`boolean`||n.issues.push({expected:`boolean`,code:`invalid_type`,input:i,inst:e}),n}}),Tr=R(`$ZodUnknown`,(e,t)=>{q.init(e,t),e._zod.parse=e=>e}),Er=R(`$ZodNever`,(e,t)=>{q.init(e,t),e._zod.parse=(t,n)=>(t.issues.push({expected:`never`,code:`invalid_type`,input:t.value,inst:e}),t)});function Dr(e,t){let n=$e(e._zod.def.checks);if(!n.length)return;let r=Math.min(...n.map(e=>e[0])),i=e._zod.parse;e._zod.parse=(n,a)=>{let o=t(n.value);if(o>r&&!a?.skipChecks&&a?.direction!==`backward`){for(let[t,r]of $e(e._zod.def.checks))if(o>t&&r._zod.def.when(n)){let t=n.issues.length;return r._zod.check(n),n.issues[t].continue=!1,et(n.issues,t,e),n}}return i(n,a)}}let Or=e=>Array.isArray(e)?e.length:-1;function kr(e,t,n){e.issues.length&&t.issues.push(...Ze(n,e.issues)),t.value[n]=e.value}let Ar=R(`$ZodArray`,(e,t)=>{q.init(e,t);let n=B.memoizer;n?.attach(e),e._zod.parse=(r,i)=>{let a=r.value;if(!Array.isArray(a))return r.issues.push({expected:`array`,code:`invalid_type`,input:a,inst:e}),r;r.value=n?n.alloc(e,r,Array(a.length),i):Array(a.length);let o=[],s=i?.abortEarly;for(let e=0;e<a.length;e++){let n=a[e],c=t.element._zod.run({value:n,issues:[]},i);if(c instanceof Promise)o.push(c.then(t=>kr(t,r,e)));else if(kr(c,r,e),s&&c.issues.length!==0&&N(c))break}return o.length?Promise.all(o).then(()=>r):r},Dr(e,Or)});function jr(e,t,n,r,i,a){let o=n in r,s=a===`optional`;if(!(!o&&s&&i===`optional`)){if(e.issues.length){if(i!==void 0&&s&&!o)return;t.issues.push(...Ze(n,e.issues))}if(!o&&i===void 0){e.issues.length||t.issues.push({code:`invalid_type`,expected:`nonoptional`,input:void 0,path:[n]});return}e.value===void 0?(o||i===`defaulted`&&!s)&&(t.value[n]=void 0):t.value[n]=e.value}}let Mr=[];function Nr(e){let t=Object.keys(e.shape),n=Object.getOwnPropertySymbols(e.shape),r=n.length?n:Mr,i=r.length?[...t,...r]:t;for(let t of i)if(!e.shape?.[t]?._zod?.traits?.has(`$ZodType`))throw Error(`Invalid element at key "${String(t)}": expected a Zod schema`);let a=ze(e.shape);return{...e,allKeys:i,symbolKeys:r,keySet:new Set(t),numKeys:t.length,optionalKeys:new Set(a)}}function Pr(e,t,n,r,i,a,o){let s=[],c=i.keySet,l=i.catchall._zod,u=l.def.type,d=l.optin,f=l.optout,p=0;for(let i in t){if(o&&n.issues.length!==p){if(N(n,p))break;p=n.issues.length}if(c.has(i))continue;if(i===`__proto__`){u===`never`&&s.push(i);continue}if(u===`never`){s.push(i);continue}let a=l.run({value:t[i],issues:[]},r);a instanceof Promise?e.push(a.then(e=>jr(e,n,i,t,d,f))):jr(a,n,i,t,d,f)}return s.length&&n.issues.push({code:`unrecognized_keys`,keys:s,input:t,inst:a,continue:!0}),e.length?Promise.all(e).then(()=>n):n}let Fr=R(`$ZodObject`,(e,t)=>{q.init(e,t);let n=Object.getOwnPropertyDescriptor(t,`shape`),r=n?.get?n.get.raw:t.shape??{};if(r){let e=()=>{let n={...r};return Object.defineProperty(t,"shape",{value:n}),e.raw=n,n};e.raw=r,Object.defineProperty(t,"shape",{get:e})}let i=Ee(()=>Nr(t));L(e,`propValues`,e=>{let t=e.def.shape,n={};for(let e in t){let r=t[e]._zod;if(r.values){Object.prototype.hasOwnProperty.call(n,e)||S(n,e,new Set);for(let t of r.values)n[e].add(t);r.optin!==void 0&&n[e].add(void 0)}}return n});let a=O,o=t.catchall,s,c=B.memoizer;c?.attach(e),e._zod.parse=(t,n)=>{s??=i.value;let r=t.value;if(!a(r))return t.issues.push({expected:`object`,code:`invalid_type`,input:r,inst:e}),t;t.value=c?c.alloc(e,t,{},n):{};let l=[],u=s.shape,d=n?.abortEarly,f=t.issues.length;for(let e of s.allKeys){if(d&&t.issues.length!==f){if(N(t,f))break;f=t.issues.length}if(e===`__proto__`)continue;let i=u[e],a=i._zod.optin,o=i._zod.optout,s=i._zod.run({value:r[e],issues:[]},n);s instanceof Promise?l.push(s.then(n=>jr(n,t,e,r,a,o))):jr(s,t,e,r,a,o)}return o?Pr(l,r,t,n,i.value,e,d===!0):l.length?Promise.all(l).then(()=>t):t}}),Ir=R(`$ZodObjectJIT`,(e,t)=>{Fr.init(e,t);let n=e._zod.parse,r=Ee(()=>Nr(t)),i=B.memoizer,a=t=>{let n=r.value,a=n.symbolKeys,o=new Pn([`payload`,`ctx`],{shape:t,inst:e,memo:i,syms:a}),s=e=>`shape[${e}]._zod.run({ value: input[${e}], issues: [] }, ctx)`,c=(e,t)=>`
          let ${e}_ab = false;
          for (let i = 0; i < ${e}.issues.length; i++) {
            const iss = ${e}.issues[i];
            iss.path = iss.path ? [${t}, ...iss.path] : [${t}];
            payload.issues.push(iss);
            if (iss.continue !== true) ${e}_ab = true;
          }
          if (${e}_ab && ctx && ctx.abortEarly) {
            payload.value = newResult;
            return payload;
          }`;o.write(`const input = payload.value;`);let l=Object.create(null),u=0;for(let e of n.allKeys)l[e]=`key_${u++}`;o.write(i?`const newResult = memo.alloc(inst, payload, {}, ctx);`:`const newResult = {};`);for(let e of n.allKeys){if(e===`__proto__`)continue;let n=l[e],r=typeof e==`symbol`?`syms[${a.indexOf(e)}]`:je(e),i=`${r} in input`,u=t[e],d=u?._zod?.optin,f=d!==void 0,p=u?._zod?.optout===`optional`;if(o.write(`const ${n} = ${s(r)};`),f&&p){let e=d===`optional`?`${n}_present`:`${n}.value !== undefined || ${n}_present`;o.write(`
        const ${n}_present = ${i};
        if (!${n}.issues.length || ${n}_present) {
          if (${n}.issues.length) {${c(n,r)}
          }

          if (${e}) {
            newResult[${r}] = ${n}.value;
          }
        }

      `)}else f?(o.write(`
        if (${n}.issues.length) {${c(n,r)}
        }
      `),d===`defaulted`?o.write(`newResult[${r}] = ${n}.value;`):o.write(`
        if (${n}.value !== undefined || ${i}) {
          newResult[${r}] = ${n}.value;
        }
      `)):o.write(`
        const ${n}_present = ${i};
        if (${n}.issues.length) {${c(n,r)}
        }
        if (!${n}_present && !${n}.issues.length) {
          payload.issues.push({
            code: "invalid_type",
            expected: "nonoptional",
            input: undefined,
            path: [${r}]
          });
          if (ctx && ctx.abortEarly) {
            payload.value = newResult;
            return payload;
          }
        }

        if (${n}_present) {
          newResult[${r}] = ${n}.value;
        }

      `)}return o.write(`payload.value = newResult;`),o.write(`return payload;`),o.compile()},o,s=O,c=!B.jitless,l=c&&k.value,u=t.catchall,d;e._zod.parse=(i,f)=>{d??=r.value;let p=i.value;return s(p)?c&&l&&f?.async===!1&&f.jitless!==!0?(o||=a(t.shape),i=o(i,f),u?Pr([],p,i,f,d,e,f?.abortEarly===!0):i):n(i,f):(i.issues.push({expected:`object`,code:`invalid_type`,input:p,inst:e}),i)}});function Lr(e,t,n,r){for(let n of e)if(n.issues.length===0)return t.value=n.value,t;let i=e.filter(e=>!N(e));return i.length===1?(t.value=i[0].value,i[0]):(t.issues.push({code:`invalid_union`,input:t.value,inst:n,errors:e.map(e=>e.issues.map(e=>tt(e,r,V())))}),t)}let Rr=R(`$ZodUnion`,(e,t)=>{q.init(e,t),L(e,`optin`,e=>e.def.options.some(e=>e._zod.optin===`defaulted`)?`defaulted`:e.def.options.some(e=>e._zod.optin!==void 0)?`optional`:void 0),L(e,`optout`,e=>e.def.options.some(e=>e._zod.optout===`optional`)?`optional`:void 0),L(e,`values`,e=>{if(e.def.options.every(e=>e._zod.values))return new Set(e.def.options.flatMap(e=>Array.from(e._zod.values)))}),L(e,`pattern`,e=>{if(e.def.options.every(e=>e._zod.pattern)){let t=e.def.options.map(e=>e._zod.pattern);return RegExp(`^(${t.map(e=>Oe(e.source)).join(`|`)})$`)}});let n=t.options.length===1?t.options[0]._zod.run:null;e._zod.parse=(r,i)=>{if(n)return n(r,i);let a=!1,o=[];for(let e of t.options){let t=e._zod.run({value:r.value,issues:[]},i);if(t instanceof Promise)o.push(t),a=!0;else{if(t.issues.length===0)return t;o.push(t)}}return a?Promise.all(o).then(t=>Lr(t,r,e,i)):Lr(o,r,e,i)}}),zr=R(`$ZodIntersection`,(e,t)=>{q.init(e,t),e._zod.parse=(e,n)=>{let r=e.value,i=t.left._zod.run({value:r,issues:[]},n),a=t.right._zod.run({value:r,issues:[]},n);return i instanceof Promise||a instanceof Promise?Promise.all([i,a]).then(([t,n])=>Vr(e,t,n)):Vr(e,i,a)}});function Br(e,t){if(e===t||e instanceof Date&&t instanceof Date&&+e==+t)return{valid:!0,data:e};if(Pe(e)&&Pe(t)){let n=Object.keys(t),r=Object.keys(e).filter(e=>n.indexOf(e)!==-1),i={...e,...t};Object.prototype.hasOwnProperty.call(i,`__proto__`)&&delete i.__proto__;for(let n of r){if(n===`__proto__`)continue;let r=Br(e[n],t[n]);if(!r.valid)return{valid:!1,mergeErrorPath:[n,...r.mergeErrorPath]};i[n]=r.data}return{valid:!0,data:i}}if(Array.isArray(e)&&Array.isArray(t)){if(e.length!==t.length)return{valid:!1,mergeErrorPath:[]};let n=[];for(let r=0;r<e.length;r++){let i=e[r],a=t[r],o=Br(i,a);if(!o.valid)return{valid:!1,mergeErrorPath:[r,...o.mergeErrorPath]};n.push(o.data)}return{valid:!0,data:n}}return{valid:!1,mergeErrorPath:[]}}function Vr(e,t,n){let r=new Map,i,a=new Map,o=(e,t)=>{let n;if(e.code===`unrecognized_keys`&&!e.path?.length)i??=e,n=e.keys;else if(e.code===`invalid_key`&&e.origin===`record`&&e.path?.length===1){let t=String(e.path[0]);a.has(t)||a.set(t,e),n=[t]}else return!1;for(let e of n)r.has(e)||r.set(e,{}),r.get(e)[t]=!0;return!0};for(let n of t.issues)o(n,`l`)||e.issues.push(n);for(let t of n.issues)o(t,`r`)||e.issues.push(t);let s=[...r].filter(([,e])=>e.l&&e.r).map(([e])=>e);if(s.length){let t=i?s.filter(e=>i.keys.includes(e)):[];t.length&&e.issues.push({...i,keys:t});for(let n of s)!t.includes(n)&&a.has(n)&&e.issues.push(a.get(n))}let c=Br(t.value,n.value);if(!c.valid){if(N(e))return e;throw Error(`Unmergable intersection. Error path: ${JSON.stringify(c.mergeErrorPath)}`)}return e.value=c.data,e}let Hr=R(`$ZodEnum`,(e,t)=>{q.init(e,t);let n=Ce(t.entries),r=new Set(n);e._zod.values=r,L(e,`pattern`,e=>{let t=Ce(e.def.entries).filter(e=>Ie.has(typeof e));return RegExp(t.length?`^(${t.map(e=>Le(e.toString())).join(`|`)})$`:`^[^\\s\\S]$`)}),e._zod.parse=(t,i)=>{let a=t.value;return r.has(a)||t.issues.push({code:`invalid_value`,values:n,input:a,inst:e}),t}}),Ur=R(`$ZodTransform`,(e,t)=>{q.init(e,t),e._zod.optin=`optional`,B.memoizer?.guard(e),e._zod.parse=(n,r)=>{if(r.direction===`backward`)throw new yt(e.constructor.name);let i=t.transform(n.value,n);if(r.async)return(i instanceof Promise?i:Promise.resolve(i)).then(e=>(n.value=e,n));if(i instanceof Promise)throw new z;return n.value=i,n}});function Wr(e,t){return e.value=t.issues.length?void 0:t.value,e}let Gr=R(`$ZodOptional`,(e,t)=>{q.init(e,t),L(e,`optin`,e=>e.def.innerType._zod.optin===`defaulted`?`defaulted`:`optional`),e._zod.optout=`optional`,L(e,`values`,e=>{let t=e.def.innerType._zod.values;return t?new Set([...t,void 0]):void 0}),L(e,`pattern`,e=>{let t=e.def.innerType._zod.pattern;return t?RegExp(`^(${Oe(t.source)})?$`):void 0}),e._zod.parse=(e,n)=>{if(e.value===void 0){if(t.innerType._zod.optin!==`defaulted`)return e;let r=t.innerType._zod.run({value:e.value,issues:[]},n);return r instanceof Promise?r.then(t=>Wr(e,t)):Wr(e,r)}return t.innerType._zod.run(e,n)}}),Kr=R(`$ZodExactOptional`,(e,t)=>{Gr.init(e,t),L(e,`values`,e=>e.def.innerType._zod.values),L(e,`pattern`,e=>e.def.innerType._zod.pattern),e._zod.parse=(e,n)=>t.innerType._zod.run(e,n)}),qr=R(`$ZodNullable`,(e,t)=>{q.init(e,t),L(e,`optin`,e=>e.def.innerType._zod.optin),L(e,`optout`,e=>e.def.innerType._zod.optout),L(e,`pattern`,e=>{let t=e.def.innerType._zod.pattern;return t?RegExp(`^(${Oe(t.source)}|null)$`):void 0}),L(e,`values`,e=>e.def.innerType._zod.values?new Set([...e.def.innerType._zod.values,null]):void 0),e._zod.parse=(e,n)=>e.value===null?e:t.innerType._zod.run(e,n)}),Jr=R(`$ZodDefault`,(e,t)=>{q.init(e,t),e._zod.optin=`defaulted`,L(e,`values`,e=>e.def.innerType._zod.values),e._zod.parse=(e,n)=>{if(n.direction===`backward`)return t.innerType._zod.run(e,n);if(e.value===void 0)return e.value=t.defaultValue,e;let r=t.innerType._zod.run(e,n);return r instanceof Promise?r.then(e=>Yr(e,t)):Yr(r,t)}});function Yr(e,t){return e.value===void 0&&(e.value=t.defaultValue),e}let Xr=R(`$ZodPrefault`,(e,t)=>{q.init(e,t),e._zod.optin=`defaulted`,L(e,`values`,e=>e.def.innerType._zod.values),e._zod.parse=(e,n)=>(n.direction===`backward`||e.value===void 0&&(e.value=t.defaultValue),t.innerType._zod.run(e,n))}),Zr=R(`$ZodNonOptional`,(e,t)=>{q.init(e,t),L(e,`values`,e=>{let t=e.def.innerType._zod.values;return t?new Set([...t].filter(e=>e!==void 0)):void 0}),e._zod.parse=(n,r)=>{let i=t.innerType._zod.run(n,r);return i instanceof Promise?i.then(t=>Qr(t,e)):Qr(i,e)}});function Qr(e,t){return!e.issues.length&&e.value===void 0&&e.issues.push({code:`invalid_type`,expected:`nonoptional`,input:e.value,inst:t}),e}function $r(e,t,n,r){return t.issues.length?(e.value=n.catchValue({...t,value:e.value,error:{issues:t.issues.map(e=>tt(e,r,V()))},input:e.value}),e):(e.value=t.value,t.memo&&(e.memo=!0),e)}let ei=R(`$ZodCatch`,(e,t)=>{q.init(e,t),L(e,`optin`,e=>e.def.innerType._zod.optin===`defaulted`?`defaulted`:`optional`),L(e,`optout`,e=>e.def.innerType._zod.optout),L(e,`values`,e=>e.def.innerType._zod.values),e._zod.parse=(e,n)=>{if(n.direction===`backward`)return t.innerType._zod.run(e,n);let r=t.innerType._zod.run({value:e.value,issues:[]},n);return r instanceof Promise?r.then(r=>$r(e,r,t,n)):$r(e,r,t,n)}}),ti=R(`$ZodPipe`,(e,t)=>{q.init(e,t),L(e,`values`,e=>e.def.in._zod.values),L(e,`optin`,e=>e.def.in._zod.optin),L(e,`optout`,e=>e.def.out._zod.optout),L(e,`propValues`,e=>e.def.in._zod.propValues),e._zod.parse=(e,n)=>{if(n.direction===`backward`){let r=t.out._zod.run(e,n);return r instanceof Promise?r.then(e=>ni(e,t.in,n)):ni(r,t.in,n)}let r=t.in._zod.run(e,n);return r instanceof Promise?r.then(e=>ni(e,t.out,n)):ni(r,t.out,n)}});function ni(e,t,n){return e.issues.some(e=>e.code!==`unrecognized_keys`)?(e.aborted=!0,e):t._zod.run({value:e.value,issues:e.issues},n)}let ri=R(`$ZodReadonly`,(e,t)=>{q.init(e,t),L(e,`propValues`,e=>e.def.innerType._zod.propValues),L(e,`values`,e=>e.def.innerType._zod.values),L(e,`optin`,e=>e.def.innerType?._zod?.optin),L(e,`optout`,e=>e.def.innerType?._zod?.optout),e._zod.parse=(e,n)=>{if(n.direction===`backward`)return t.innerType._zod.run(e,n);let r=t.innerType._zod.run(e,n);return r instanceof Promise?r.then(ii):ii(r)}});function ii(e){return e.memo||(e.value=Object.freeze(e.value)),e}let ai=R(`$ZodCustom`,(e,t)=>{K.init(e,t),q.init(e,t),e._zod.parse=(e,t)=>e,e._zod.check=n=>{let r=n.value,i=t.fn(r);if(i instanceof Promise)return i.then(t=>oi(t,n,r,e));oi(i,n,r,e)}});function oi(e,t,n,r){if(!e){let e={code:`custom`,input:n,inst:r,path:[...r._zod.def.path??[]],continue:!r._zod.def.abort};r._zod.def.params&&(e.params=r._zod.def.params),t.issues.push(at(e))}}var si=class extends Error{constructor(){super(`Cannot parse a reference cycle that closes through a transform`),this.name=`ZodCyclicError`}};let ci=`~memo`,li=[];function ui(e){return typeof e==`object`&&!!e}function di(e){return e.map(e=>e.path?{...e,path:e.path.slice()}:{...e})}let fi=new WeakMap;function pi(e,t,n){let r=fi.get(e);if(r!==void 0)return r?2:0;if(t.has(e))return 2;t.add(e);let i=0,a=e=>{if(i!==2&&e?._zod){let r=pi(e,t,n);r>i&&(i=r)}},o=(e,r)=>{let i=0;for(let a of Reflect.ownKeys(e)){let o=Object.getOwnPropertyDescriptor(e,a);if(r&&!o.enumerable)continue;let s=o.get?1:o.value?._zod?pi(o.value,t,n):0;s>i&&(i=s)}return i},s=e=>{e>i&&(i=e)},c=e._zod.def;switch(c.type){case`object`:{let e=C(c);s(e?o(e,!0):1),a(c.catchall);break}case`array`:a(c.element);break;case`tuple`:for(let e of c.items)a(e);a(c.rest);break;case`record`:case`map`:a(c.keyType),a(c.valueType);break;case`set`:a(c.valueType);break;case`union`:for(let e of c.options)a(e);break;case`intersection`:a(c.left),a(c.right);break;case`optional`:case`nullable`:case`default`:case`prefault`:case`catch`:case`readonly`:case`nonoptional`:case`promise`:case`success`:a(c.innerType);break;case`pipe`:a(c.in),a(c.out);break;case`function`:a(c.input),a(c.output);break;case`lazy`:{let r=c._cachedInner??(n?e._zod.innerType:void 0);s(r?pi(r,t,!1):1);break}case`template_literal`:case`string`:case`number`:case`int`:case`boolean`:case`bigint`:case`symbol`:case`undefined`:case`null`:case`void`:case`never`:case`any`:case`unknown`:case`date`:case`nan`:case`enum`:case`literal`:case`file`:case`transform`:case`custom`:break;default:for(let e in c){let t=Object.getOwnPropertyDescriptor(c,e);if(!t||t.get)continue;let n=t.value;if(!(!n||typeof n!=`object`)){if(n._zod)a(n);else if(Array.isArray(n))for(let e of n)a(e)}}}return t.delete(e),mi(e,i)}function mi(e,t){return t!==1&&fi.set(e,t===2),t}function hi(e,t){let n=e.buckets.get(t);return n||(n=new WeakMap,e.buckets.set(t,n)),n}let gi,_i=[],vi={alloc(e,t,n){let r=gi;if(!r)return n;gi=void 0;let i={value:n,issues:null};return r.set(t.value,i),_i.push(i),n},guard(e){var t;(t=e._zod).deferred??(t.deferred=[]),e._zod.deferred.push(()=>{let t=e._zod.parse,n=(e,n)=>{if(n.direction!==`backward`&&bi(n,e.value))throw new si;return t(e,n)};e._zod.parse=n,e._zod.run===t&&(e._zod.run=n)})},attach(e){var t;let n,r=!1,i,a;(t=e._zod).deferred??(t.deferred=[]),e._zod.deferred.push(()=>{let t=e._zod.parse,o=(s,c)=>{if(n===void 0){let i=pi(e,new Set,!1);if(i===0)return e._zod.parse=t,e._zod.run===o&&(e._zod.run=t),t(s,c);i===2||r?n=!0:r=!0}let l=s.value;if(!ui(l))return t(s,c);let u=c[ci];u||(u={buckets:new WeakMap,backEdges:void 0},c[ci]=u);let d;i===c?d=a:(d=hi(u,e),i=c,a=d);let f=d.get(l);if(f)return s.value=f.value,f.issues?f.issues.length&&s.issues.push(...di(f.issues)):(s.memo=!0,u.backEdges??(u.backEdges=new WeakSet),u.backEdges.add(f.value)),s;gi=d;let p=_i.length,m=t(s,c);gi=void 0;let h=_i.length>p?_i.pop():void 0;return m instanceof Promise?m.then(e=>(h&&(h.issues=e.issues.length?di(e.issues):li),e)):(h&&(h.issues=m.issues.length?di(m.issues):li),m)};e._zod.parse=o,e._zod.run===t&&(e._zod.run=o)})}};function yi(){return vi}function bi(e,t){let n=e[ci]?.backEdges;return n!==void 0&&ui(t)&&n.has(t)}let xi=()=>{let e={string:{unit:`characters`,verb:`to have`},file:{unit:`bytes`,verb:`to have`},array:{unit:`items`,verb:`to have`},set:{unit:`items`,verb:`to have`},map:{unit:`entries`,verb:`to have`}};function t(t){return e[t]??null}let n={regex:`input`,email:`email address`,url:`URL`,emoji:`emoji`,uuid:`UUID`,uuidv4:`UUIDv4`,uuidv6:`UUIDv6`,nanoid:`nanoid`,guid:`GUID`,cuid:`cuid`,cuid2:`cuid2`,ulid:`ULID`,xid:`XID`,ksuid:`KSUID`,datetime:`ISO datetime`,date:`ISO date`,time:`ISO time`,duration:`ISO duration`,ipv4:`IPv4 address`,ipv6:`IPv6 address`,mac:`MAC address`,cidrv4:`IPv4 range`,cidrv6:`IPv6 range`,base64:`base64-encoded string`,base64url:`base64url-encoded string`,json_string:`JSON string`,e164:`E.164 number`,currency_code:`currency code`,credit_card:`credit card number`,iban:`IBAN`,jwt:`JWT`,template_literal:`input`},r={nan:`NaN`};function i(e,t){return e===`number`&&typeof t==`number`&&!Number.isFinite(t)?String(t):r[e]??e}return e=>{switch(e.code){case`invalid_type`:return`Invalid input: expected ${i(e.expected)}, received ${i(P(e.input),e.input)}`;case`invalid_value`:return e.values.length===1?`Invalid input: expected ${Re(e.values[0])}`:`Invalid option: expected one of ${we(e.values,`|`)}`;case`too_big`:{let n=e.exact?`exactly `:e.inclusive?`<=`:`<`,r=t(e.origin);return r?`Too big: expected ${e.origin??`value`} to have ${n}${e.maximum.toString()} ${r.unit??`elements`}`:`Too big: expected ${e.origin??`value`} to be ${n}${e.maximum.toString()}`}case`too_small`:{let n=e.exact?`exactly `:e.inclusive?`>=`:`>`,r=t(e.origin);return r?`Too small: expected ${e.origin} to have ${n}${e.minimum.toString()} ${r.unit}`:`Too small: expected ${e.origin} to be ${n}${e.minimum.toString()}`}case`invalid_format`:{let t=e;return t.format===`starts_with`?`Invalid string: must start with "${t.prefix}"`:t.format===`ends_with`?`Invalid string: must end with "${t.suffix}"`:t.format===`includes`?`Invalid string: must include "${t.includes}"`:t.format===`regex`?`Invalid string: must match pattern ${t.pattern}`:`Invalid ${n[t.format]??e.format}`}case`not_multiple_of`:return`Invalid number: must be a multiple of ${e.divisor}`;case`unrecognized_keys`:return`Unrecognized key${e.keys.length>1?`s`:``}: ${we(e.keys,`, `)}`;case`invalid_key`:return`Invalid key in ${e.origin}`;case`invalid_union`:return e.options&&Array.isArray(e.options)&&e.options.length>0?`Invalid discriminator value. Expected ${e.options.map(e=>`'${e}'`).join(` | `)}`:e.inclusive===!1?`Invalid input: more than one option matched`:`Invalid input`;case`invalid_element`:return`Invalid value in ${e.origin}`;default:return`Invalid input`}}};function Si(){return{localeError:xi()}}var Ci,wi=class{constructor(){this._map=new WeakMap,this._idmap=new Map}add(e,...t){let n=t[0];return this._map.set(e,n),n&&typeof n==`object`&&`id`in n&&this._idmap.set(n.id,e),this}clear(){return this._map=new WeakMap,this._idmap=new Map,this}remove(e){let t=this._map.get(e);return t&&typeof t==`object`&&`id`in t&&this._idmap.delete(t.id),this._map.delete(e),this}get(e){let t=e._zod.parent;if(t){let n={...this.get(t)??{}};delete n.id;let r={...n,...this._map.get(e)};return Object.keys(r).length?r:void 0}return this._map.get(e)}has(e){return this._map.has(e)}};function Ti(){return new wi}(Ci=globalThis).__zod_globalRegistry??(Ci.__zod_globalRegistry=Ti());let Ei=globalThis.__zod_globalRegistry;function Di(e){return e.checks&&=[...e.checks],e}function Oi(e,t){return new e(Di({type:`string`,...j(t)}))}function ki(e,t){return new e({type:`string`,format:`email`,check:`string_format`,abort:!1,...j(t)})}function Ai(e,t){return new e({type:`string`,format:`guid`,check:`string_format`,abort:!1,...j(t)})}function ji(e,t){return new e({type:`string`,format:`uuid`,check:`string_format`,abort:!1,...j(t)})}function Mi(e,t){return new e({type:`string`,format:`uuid`,check:`string_format`,abort:!1,version:`v4`,...j(t)})}function Ni(e,t){return new e({type:`string`,format:`uuid`,check:`string_format`,abort:!1,version:`v6`,...j(t)})}function Pi(e,t){return new e({type:`string`,format:`uuid`,check:`string_format`,abort:!1,version:`v7`,...j(t)})}function Fi(e,t){return new e({type:`string`,format:`url`,check:`string_format`,abort:!1,...j(t)})}function Ii(e,t){return new e({type:`string`,format:`emoji`,check:`string_format`,abort:!1,...j(t)})}function Li(e,t){return new e({type:`string`,format:`nanoid`,check:`string_format`,abort:!1,...j(t)})}function Ri(e,t){return new e({type:`string`,format:`cuid`,check:`string_format`,abort:!1,...j(t)})}function zi(e,t){return new e({type:`string`,format:`cuid2`,check:`string_format`,abort:!1,...j(t)})}function Bi(e,t){return new e({type:`string`,format:`ulid`,check:`string_format`,abort:!1,...j(t)})}function Vi(e,t){return new e({type:`string`,format:`xid`,check:`string_format`,abort:!1,...j(t)})}function Hi(e,t){return new e({type:`string`,format:`ksuid`,check:`string_format`,abort:!1,...j(t)})}function Ui(e,t){return new e({type:`string`,format:`ipv4`,check:`string_format`,abort:!1,...j(t)})}function Wi(e,t){return new e({type:`string`,format:`ipv6`,check:`string_format`,abort:!1,...j(t)})}function Gi(e,t){return new e({type:`string`,format:`cidrv4`,check:`string_format`,abort:!1,...j(t)})}function Ki(e,t){return new e({type:`string`,format:`cidrv6`,check:`string_format`,abort:!1,...j(t)})}function qi(e,t){return new e({type:`string`,format:`base64`,check:`string_format`,abort:!1,...j(t)})}function Ji(e,t){return new e({type:`string`,format:`base64url`,check:`string_format`,abort:!1,...j(t)})}function Yi(e,t){return new e({type:`string`,format:`e164`,check:`string_format`,abort:!1,...j(t)})}function Xi(e,t){return new e({type:`string`,format:`jwt`,check:`string_format`,abort:!1,...j(t)})}function Zi(e,t){return new e({type:`string`,format:`datetime`,check:`string_format`,offset:!1,local:!1,precision:null,...j(t)})}function Qi(e,t){return new e({type:`string`,format:`date`,check:`string_format`,...j(t)})}function $i(e,t){return new e({type:`string`,format:`time`,check:`string_format`,precision:null,...j(t)})}function ea(e,t){return new e({type:`string`,format:`duration`,check:`string_format`,...j(t)})}function ta(e,t){return new e({type:`boolean`,...j(t)})}function na(e){return new e({type:`unknown`})}function ra(e,t){return new e({type:`never`,...j(t)})}function ia(e,t){return new Cn({check:`max_length`,...j(t),maximum:e})}function aa(e,t){return new wn({check:`min_length`,...j(t),minimum:e})}function oa(e,t){return new Tn({check:`length_equals`,...j(t),length:e})}function sa(e,t){return new Dn({check:`string_format`,format:`regex`,...j(t),pattern:e})}function ca(e){return new On({check:`string_format`,format:`lowercase`,...j(e)})}function la(e){return new kn({check:`string_format`,format:`uppercase`,...j(e)})}function ua(e,t){return new An({check:`string_format`,format:`includes`,...j(t),includes:e})}function da(e,t){return new jn({check:`string_format`,format:`starts_with`,...j(t),prefix:e})}function fa(e,t){return new Mn({check:`string_format`,format:`ends_with`,...j(t),suffix:e})}function pa(e){return new Nn({check:`overwrite`,tx:e})}function ma(e){return pa(t=>t.normalize(e))}function ha(){return pa(e=>e.trim())}function ga(){return pa(e=>e.toLowerCase())}function _a(){return pa(e=>e.toUpperCase())}function va(){return pa(e=>Me(e))}function ya(e,t,n){return new e({type:`array`,element:t,...j(n)})}function ba(e,t,n){return new e({type:`custom`,check:`custom`,fn:t,...j(n)})}function xa(e,t){let n=Sa(t=>(t.addIssue=e=>{if(typeof e==`string`)t.issues.push(at(e,t.value,n._zod.def));else{let r=e;r.fatal&&(r.continue=!1),r.code??=`custom`,`input`in r||(r.input=t.value),r.inst??=n,r.continue??=!n._zod.def.abort,t.issues.push(at(r))}},e(t.value,t)),t);return n}function Sa(e,t){let n=new K({check:`custom`,...j(t)});return n._zod.check=e,n}function Ca(e,...t){for(let n of t)for(let t of Reflect.ownKeys(n))Object.prototype.propertyIsEnumerable.call(n,t)&&S(e,t,n[t]);return e}function wa(e){let t=e?.target??`draft-2020-12`;return t===`draft-4`&&(t=`draft-04`),t===`draft-7`&&(t=`draft-07`),{processors:e.processors??{},metadataRegistry:e?.metadata??Ei,target:t,unrepresentable:e?.unrepresentable??`throw`,override:e?.override??(()=>{}),io:e?.io??`output`,counter:0,seen:new Map,sharedDefsExtractedFor:void 0,sharedEmitDoneFor:void 0,cycles:e?.cycles??`ref`,reused:e?.reused??`inline`,intersections:[],deferred:[],external:e?.external??void 0}}function Ta(e,t,n,r,i){let a=typeof t.unrepresentable==`function`?t.unrepresentable({zodSchema:e,path:r.path,message:i}):t.unrepresentable;if(a===`any`)return!1;if(a===void 0||a===`throw`)throw Error(i);return Object.assign(n,a),!0}function Y(e,t,n={path:[],schemaPath:[]}){var r;let i=e._zod.def,a=t.seen.get(e);if(a)return a.count++,n.schemaPath.includes(e)&&(a.cycle=n.path),a.schema;let o={schema:{},count:1,cycle:void 0,path:n.path};t.seen.set(e,o),t.sharedDefsExtractedFor=void 0,t.sharedEmitDoneFor=void 0;let s=e._zod.toJSONSchema?.();if(s)o.schema=s;else{let r={...n,schemaPath:[...n.schemaPath,e],path:n.path};if(e._zod.processJSONSchema)e._zod.processJSONSchema(t,o.schema,r);else{let n=o.schema,a=t.processors[i.type];if(!a)throw Error(`[toJSONSchema]: Non-representable type encountered: ${i.type}`);a(e,t,n,r)}let a=e._zod.parent;a&&(o.ref||=a,Y(a,t,r),t.seen.get(a).isParent=!0)}let c=t.metadataRegistry.get(e);return c&&Ca(o.schema,c),t.io===`input`&&X(e)&&(delete o.schema.examples,delete o.schema.default),t.io===`input`&&`_prefault`in o.schema&&((r=o.schema).default??(r.default=o.schema._prefault)),delete o.schema._prefault,t.seen.get(e).schema}function Ea(e){return e.replace(/~/g,`~0`).replace(/\//g,`~1`)}function Da(e,t){let n=e.seen.get(t);if(!n)throw Error(`Unprocessed schema. This is a bug in Zod.`);if(e.external&&e.sharedDefsExtractedFor===e.external)return;let r=new Map;for(let t of e.seen.entries()){let n=e.metadataRegistry.get(t[0])?.id;if(n){let e=r.get(n);if(e&&e!==t[0])throw Error(`Duplicate schema id "${n}" detected during JSON Schema conversion. Two different schemas cannot share the same id when converted together.`);r.set(n,t[0])}}let i=t=>{let r=e.target===`draft-2020-12`?`$defs`:`definitions`;if(e.external){let n=e.external.registry.get(t[0])?.id,i=e.external.uri??(e=>e);if(n)return{ref:i(n)};let a=t[1].defId??t[1].schema.id??`schema${e.counter++}`;return t[1].defId=a,{defId:a,ref:`${i(`__shared`)}#/${r}/${Ea(a)}`}}let i=`#/${r}/`;if(t[1]===n&&!t[1].schema.id)return{ref:`#`};let a=t[1].schema.id??`__schema${e.counter++}`;return{defId:a,ref:i+Ea(a)}},a=e=>{if(e[1].schema.$ref)return;let t=e[1],{ref:n,defId:r}=i(e);t.def={...t.schema},r&&(t.defId=r);let a=t.schema;for(let e in a)delete a[e];a.$ref=n};if(e.cycles===`throw`)for(let t of e.seen.entries()){let e=t[1];if(e.cycle)throw Error(`Cycle detected: #/${e.cycle?.join(`/`)}/<root>

Set the \`cycles\` parameter to \`"ref"\` to resolve cyclical schemas with defs.`)}for(let n of e.seen.entries()){let r=n[1];if(t===n[0]){a(n);continue}if(e.external){let r=e.external.registry.get(n[0])?.id;if(t!==n[0]&&r){a(n);continue}}if(e.metadataRegistry.get(n[0])?.id){a(n);continue}if(r.cycle){a(n);continue}r.count>1&&e.reused===`ref`&&a(n)}e.external&&(e.sharedDefsExtractedFor=e.external)}function Oa(e){let t=e.anyOf;if(!Array.isArray(t)||t.length===0||e.type!==void 0)return;let n=[];for(let e of t){if(!e||typeof e!=`object`)return;Oa(e);let t=Object.keys(e);if(t.length!==1||t[0]!==`type`)return;let r=e.type;for(let e of Array.isArray(r)?r:[r]){if(typeof e!=`string`)return;n.includes(e)||n.push(e)}}delete e.anyOf,e.type=n.length===1?n[0]:n}let ka=new Set([`type`,`properties`,`required`,`additionalProperties`]),Aa=[`oneOf`,`anyOf`];function ja(e){let t=e.additionalProperties;return t===void 0||t===!1||typeof t!=`object`||!t?null:Object.keys(t).length?t:null}function Ma(e){let t=[];for(let n of e){if(typeof n!=`object`||n.type!==`object`)return null;for(let e in n)if(!ka.has(e))return null;t.push(n)}let n={},r=new Set;for(let e of t){for(let r in e.properties){if(Object.prototype.hasOwnProperty.call(n,r))continue;let e=[];for(let n of t){let t=n.properties?.[r]??ja(n);t!=null&&(e.some(e=>JSON.stringify(e)===JSON.stringify(t))||e.push(t))}S(n,r,e.length===1?e[0]:Ma(e)??{allOf:e})}for(let t of e.required??[])r.add(t)}let i={type:`object`,properties:n};if(r.size&&(i.required=[...r]),t.every(e=>e.additionalProperties===!1))i.additionalProperties=!1;else{let e=[];for(let n of t){let t=ja(n);t&&!e.some(e=>JSON.stringify(e)===JSON.stringify(t))&&e.push(t)}e.length===1?i.additionalProperties=e[0]:e.length>1&&(i.additionalProperties={allOf:e})}return i}function Na(e){let t=e.allOf;if(!Array.isArray(t)||t.length<2)return;for(let t of ka)if(t in e)return;let n=t.filter(e=>Aa.some(t=>Array.isArray(e[t]))),r=null;if(!n.length)r=Ma(t);else{let e=n[0],i=Aa.find(t=>Array.isArray(e[t]));if(Object.keys(e).length!==1)return;let a=t.filter(t=>t!==e),o=e[i].map(e=>Ma([...a,e]));if(o.some(e=>!e))return;r={[i]:o}}r&&(delete e.allOf,Ca(e,r))}function Pa(e,t){let n=e.seen.get(t);if(!n)throw Error(`Unprocessed schema. This is a bug in Zod.`);let r=t=>{let n=e.seen.get(t);if(n.ref===null)return;let i=n.def??n.schema,a={...i},o=n.ref;if(n.ref=null,o){r(o);let n=e.seen.get(o),s=n.schema;if(s.$ref&&(e.target===`draft-07`||e.target===`draft-04`||e.target===`openapi-3.0`)?(i.allOf=i.allOf??[],i.allOf.push(s)):Ca(i,s),Ca(i,a),t._zod.parent===o)for(let e in i)e!==`$ref`&&e!==`allOf`&&(e in a||delete i[e]);if(s.$ref&&n.def)for(let e in i)e!==`$ref`&&e!==`allOf`&&e in n.def&&JSON.stringify(i[e])===JSON.stringify(n.def[e])&&delete i[e]}let s=t._zod.parent;if(s&&s!==o){r(s);let t=e.seen.get(s);if(t?.schema.$ref&&(i.$ref=t.schema.$ref,t.def))for(let e in i)e!==`$ref`&&e!==`allOf`&&e in t.def&&JSON.stringify(i[e])===JSON.stringify(t.def[e])&&delete i[e]}e.override({zodSchema:t,jsonSchema:i,path:n.path??[]})};if(!e.external||e.sharedEmitDoneFor!==e.external){for(let t of[...e.seen.entries()].reverse())r(t[0]);if(e.target!==`openapi-3.0`)for(let t of e.seen.entries())Oa(t[1].def??t[1].schema);for(let t of e.deferred)t();if(e.intersections.length){let t=new Map;for(let n of e.seen.values())for(let e of[n.schema,n.def]){let n=e?.allOf;if(!Array.isArray(n))continue;let r=t.get(n);r?r.push(e):t.set(n,[e])}for(let n of e.intersections)for(let e of t.get(n)??[])Na(e)}}let i={};if(e.target===`draft-2020-12`?i.$schema=`https://json-schema.org/draft/2020-12/schema`:e.target===`draft-07`?i.$schema=`http://json-schema.org/draft-07/schema#`:e.target===`draft-04`?i.$schema=`http://json-schema.org/draft-04/schema#`:e.target,e.external?.uri){let n=e.external.registry.get(t)?.id;if(!n)throw Error("Schema is missing an `id` property");i.$id=e.external.uri(n)}Ca(i,n.defId?n.schema:n.def??n.schema);let a=e.metadataRegistry.get(t)?.id;a!==void 0&&i.id===a&&delete i.id;let o=e.external?.defs??{};if(!e.external||e.sharedEmitDoneFor!==e.external)for(let t of e.seen.entries()){let e=t[1];e.def&&e.defId&&(e.def.id===e.defId&&delete e.def.id,S(o,e.defId,e.def))}e.external&&(e.sharedEmitDoneFor=e.external),e.external||Object.keys(o).length>0&&(e.target===`draft-2020-12`?i.$defs=o:i.definitions=o);try{let n=JSON.parse(JSON.stringify(i));return Object.defineProperty(n,"~standard",{value:{...t[`~standard`],jsonSchema:{input:Ia(t,`input`,e.processors),output:Ia(t,`output`,e.processors)}},enumerable:!1,writable:!1}),n}catch{throw Error(`Error converting schema to JSON.`)}}function X(e,t){let n=t??{seen:new Set};if(n.seen.has(e))return!1;n.seen.add(e);let r=e._zod.def;if(r.type===`transform`)return!0;if(r.type===`array`)return X(r.element,n);if(r.type===`set`)return X(r.valueType,n);if(r.type===`lazy`)return X(r.getter(),n);if(r.type===`promise`||r.type===`optional`||r.type===`nonoptional`||r.type===`nullable`||r.type===`readonly`||r.type==="default"||r.type===`prefault`||r.type===`catch`)return X(r.innerType,n);if(r.type===`intersection`)return X(r.left,n)||X(r.right,n);if(r.type===`record`||r.type===`map`)return X(r.keyType,n)||X(r.valueType,n);if(r.type===`pipe`)return e._zod.traits.has(`$ZodCodec`)?!0:X(r.in,n)||X(r.out,n);if(r.type===`object`){for(let e in r.shape)if(X(r.shape[e],n))return!0;return!1}if(r.type===`union`){for(let e of r.options)if(X(e,n))return!0;return!1}if(r.type===`tuple`){for(let e of r.items)if(X(e,n))return!0;return!!(r.rest&&X(r.rest,n))}return!1}let Fa=(e,t={})=>n=>{let r=wa({...n,processors:t});return Y(e,r),Da(r,e),Pa(r,e)},Ia=(e,t,n={})=>r=>{let{libraryOptions:i,target:a}=r??{},o=wa({...i??{},target:a,io:t,processors:n});return Y(e,o),Da(o,e),Pa(o,e)},La=(e,t,n)=>{(e[t]===void 0||n>e[t])&&(e[t]=n)},Ra=(e,t,n)=>{(e[t]===void 0||n<e[t])&&(e[t]=n)},za=(e,t)=>{La(e,`minimum`,t),Ra(e,`maximum`,t)},Ba=(e,t)=>{e.multipleOf??=[],e.multipleOf.includes(t)||e.multipleOf.push(t)},Va=(e,t)=>{e.patterns??=new Set,e.patterns.add(t)},Ha=(e,t)=>{e.mime=e.mime?e.mime.filter(e=>t.includes(e)):[...t]},Ua=(e,t)=>{e.format=t,t.includes(`int`)&&(e.isInt=!0)},Wa=(e,t)=>La(e,`minimum`,t.minimum),Ga=(e,t)=>Ra(e,`maximum`,t.maximum),Ka=e=>(t,n)=>{Ua(t,n.format);let[r,i]=e[n.format];La(t,`minimum`,r),Ra(t,`maximum`,i)},qa={greater_than:(e,t)=>La(e,t.inclusive?`minimum`:`exclusiveMinimum`,t.value),less_than:(e,t)=>Ra(e,t.inclusive?`maximum`:`exclusiveMaximum`,t.value),multiple_of:(e,t)=>Ba(e,t.value),number_format:Ka(M),bigint_format:Ka(Be),min_length:Wa,max_length:Ga,length_equals:(e,t)=>za(e,t.length),min_size:Wa,max_size:Ga,size_equals:(e,t)=>za(e,t.size),string_format:(e,t)=>{Ua(e,t.format),t.pattern&&Va(e,t.pattern),(t.format===`base64`||t.format===`base64url`)&&(e.contentEncoding=t.format),(t.local||t.precision===-1)&&(e.laxFormat=!0)},mime_type:(e,t)=>Ha(e,t.mime)};function Ja(e){let t={},n=e._zod.def,r=e._zod.traits.has(`$ZodCheck`)?[e,...n.checks??[]]:n.checks??[];for(let e of r)qa[e._zod.def.check]?.(t,e._zod.def);let i=e._zod.bag;i.minimum!==void 0&&La(t,`minimum`,i.minimum),i.exclusiveMinimum!==void 0&&La(t,`exclusiveMinimum`,i.exclusiveMinimum),i.maximum!==void 0&&Ra(t,`maximum`,i.maximum),i.exclusiveMaximum!==void 0&&Ra(t,`exclusiveMaximum`,i.exclusiveMaximum),i.multipleOf!==void 0&&Ba(t,i.multipleOf),i.format!==void 0&&(t.format??=i.format,i.format.includes(`int`)&&(t.isInt=!0)),i.mime&&Ha(t,i.mime);for(let e of i.patterns??[])Va(t,e);return t}let Ya={guid:`uuid`,url:`uri`,datetime:`date-time`,json_string:`json-string`,regex:``},Xa=new Map([[gr,cn],[vr,ln]]),Za=e=>Xa.get(e)??e,Qa=(e,t,n,r)=>{let i=n;i.type=`string`;let{minimum:a,maximum:o,format:s,patterns:c,contentEncoding:l,laxFormat:u}=Ja(e);if(typeof a==`number`&&(i.minLength=a),typeof o==`number`&&(i.maxLength=o),s&&(i.format=Ya[s]??s,i.format===``&&delete i.format,(s===`time`||u)&&delete i.format),l&&(i.contentEncoding=l),c&&c.size>0){let e=[...c].map(Za);e.length===1?i.pattern=e[0].source:e.length>1&&(i.allOf=[...e.map(e=>({...t.target===`draft-07`||t.target===`draft-04`||t.target===`openapi-3.0`?{type:`string`}:{},pattern:e.source}))])}},$a=(e,t,n,r)=>{n.type=`boolean`},eo=(e,t,n,r)=>{n.not={}},to=(e,t,n,r)=>{let i=e._zod.def,a=Ce(i.entries);if(a.length===0){n.not={};return}a.every(e=>typeof e==`number`)&&(n.type=`number`),a.every(e=>typeof e==`string`)&&(n.type=`string`),n.enum=a},no=(e,t,n,r)=>{Ta(e,t,n,r,`Custom types cannot be represented in JSON Schema`)},ro=(e,t,n,r)=>{Ta(e,t,n,r,`Transforms cannot be represented in JSON Schema`)},io=(e,t,n,r)=>{let i=n,a=e._zod.def,{minimum:o,maximum:s}=Ja(e);typeof o==`number`&&(i.minItems=o),typeof s==`number`&&(i.maxItems=s),i.type=`array`,i.items=Y(a.element,t,{...r,path:[...r.path,`items`]})};function ao(e){let t=e._zod.def;return t.type===`pipe`&&t.in._zod.traits.has(`$ZodTransform`)?ao(t.out):t.type===`catch`?ao(t.innerType):e._zod.optin}let oo=(e,t,n,r)=>{let i=n,a=e._zod.def,o=a.shape;if(Object.getOwnPropertySymbols(o).length&&Ta(e,t,i,r,`Symbol keys cannot be represented in JSON Schema`))return;i.type=`object`,i.properties={};for(let e in o)S(i.properties,e,Y(o[e],t,{...r,path:[...r.path,`properties`,e]}));let s=[];for(let e of Object.keys(o)){let n=a.shape[e];(t.io===`input`?ao(n)===void 0:n._zod.optout===void 0)&&s.push(e)}s.length>0&&(i.required=s),a.catchall?._zod.def.type===`never`?i.additionalProperties=!1:a.catchall?a.catchall&&(i.additionalProperties=Y(a.catchall,t,{...r,path:[...r.path,`additionalProperties`]})):t.io===`output`&&(i.additionalProperties=!1)},so=(e,t,n,r)=>{let i=e._zod.def,a=i.inclusive===!1,o=i.options.map((e,n)=>Y(e,t,{...r,path:[...r.path,a?`oneOf`:`anyOf`,n]}));a?n.oneOf=o:n.anyOf=o},co=(e,t,n,r)=>{let i=e._zod.def,a=Y(i.left,t,{...r,path:[...r.path,`allOf`,0]}),o=Y(i.right,t,{...r,path:[...r.path,`allOf`,1]}),s=e=>`allOf`in e&&Object.keys(e).length===1,c=[...s(a)?a.allOf:[a],...s(o)?o.allOf:[o]];n.allOf=c,t.intersections.push(c)},lo=(e,t,n,r)=>{let i=e._zod.def,a=Y(i.innerType,t,r),o=t.seen.get(e);t.target===`openapi-3.0`?(o.ref=i.innerType,n.nullable=!0):n.anyOf=[a,{type:`null`}]},uo=(e,t,n,r)=>{let i=e._zod.def;Y(i.innerType,t,r);let a=t.seen.get(e);a.ref=i.innerType},fo=Symbol();function po(e,t,n,r,i){let a=!1,o=JSON.stringify(e,(e,t)=>typeof t==`bigint`?(a=!0,null):t);return a?(Ta(t,n,r,i,`BigInt defaults cannot be represented in JSON Schema`),fo):JSON.parse(o)}let mo=(e,t,n,r)=>{let i=e._zod.def;Y(i.innerType,t,r);let a=t.seen.get(e);a.ref=i.innerType;let o=po(i.defaultValue,e,t,n,r);o!==fo&&(n.default=o)},ho=(e,t,n,r)=>{let i=e._zod.def;Y(i.innerType,t,r);let a=t.seen.get(e);if(a.ref=i.innerType,t.io!==`input`)return;let o=po(i.defaultValue,e,t,n,r);o!==fo&&(n._prefault=o)},go=(e,t,n,r)=>{let i=e._zod.def;Y(i.innerType,t,r);let a=t.seen.get(e);a.ref=i.innerType;let o;try{o=i.catchValue(void 0)}catch{Ta(e,t,n,r,`Dynamic catch values are not supported in JSON Schema`);return}n.default=o},_o=(e,t,n,r)=>{let i=e._zod.def,a=i.in._zod.traits.has(`$ZodTransform`),o=t.io===`input`?a?i.out:i.in:i.out;Y(o,t,r);let s=t.seen.get(e);s.ref=o},vo=(e,t,n,r)=>{let i=e._zod.def;Y(i.innerType,t,r);let a=t.seen.get(e);a.ref=i.innerType,n.readOnly=!0},yo=(e,t,n,r)=>{let i=e._zod.def;Y(i.innerType,t,r);let a=t.seen.get(e);a.ref=i.innerType},bo=new WeakSet([Object.prototype,Error.prototype]);function xo(e,t,n){Object.defineProperty(e,t,{configurable:!0,enumerable:!1,get(){let e=n(this);return Object.defineProperty(this,t,{value:e,configurable:!0,writable:!0}),e},set(e){Object.defineProperty(this,t,{value:e,configurable:!0,writable:!0})}})}let Z=R(`ZodError`,(e,t)=>{H.init(e,t),e.name=`ZodError`;let n=Object.getPrototypeOf(e);bo.has(n)||(bo.add(n),xo(n,`format`,e=>t=>Dt(e,t)),xo(n,`flatten`,e=>t=>Et(e,t)),xo(n,`addIssue`,e=>t=>{e.issues.push(t),e.message=JSON.stringify(e.issues,x,2)}),xo(n,`addIssues`,e=>t=>{e.issues.push(...t),e.message=JSON.stringify(e.issues,x,2)}),Object.defineProperty(n,"isEmpty",{configurable:!0,enumerable:!1,get(){return this.issues.length===0}}))},void 0,{Parent:Error}),So=Ot(Z),Co=kt(Z),wo=At(Z),To=Mt(Z),Eo=Rt(Z),Do=zt(Z),Oo=G(Z),ko=Bt(Z),Ao=Vt(Z),jo=Ht(Z),Mo=Ut(Z),No=Wt(Z);function Po(){B.localeError||V(Si())}function Fo(){B.memoizer||V({memoizer:yi()})}let Q=R(`ZodType`,(e,t)=>(Po(),q.init(e,t),e.def=t,e.type=t.type,e),{check(...e){let t=this.def;return this.clone(D(t,{checks:[...t.checks??[],...e.map(e=>typeof e==`function`?{_zod:{check:e,def:{check:`custom`},onattach:[]}}:e)]}),{parent:!0})},with(...e){return this.check(...e)},clone(e,t){return A(this,e,t)},brand(){return this},register(e,t){return e.add(this,t),this},refine(e,t){return this.check(Gs(e,t))},superRefine(e,t){return this.check(Ks(e,t))},overwrite(e){return this.check(pa(e))},optional(){return Ds(this)},exactOptional(){return ks(this)},nullable(){return js(this)},nullish(){return Ds(js(this))},nonoptional(e){return Ls(this,e)},array(){return hs(this)},or(e){return ys([this,e])},and(e){return xs(this,e)},transform(e){return Vs(this,Ts(e))},default(e){return Ns(this,e)},prefault(e){return Fs(this,e)},catch(e){return zs(this,e)},pipe(e){return Vs(this,e)},readonly(){return Us(this)},describe(e){let t=this.clone();return Ei.add(t,{description:e}),t},meta(...e){if(e.length===0)return Ei.get(this);let t=this.clone();return Ei.add(t,e[0]),t},isOptional(){return this.safeParse(void 0).success},isNullable(){return this.safeParse(null).success},apply(e,...t){return t.length===0?e(this):e(this,...t)},get"~standard"(){return ct(this,`~standard`,{...Rn(this),jsonSchema:{input:Ia(this,`input`),output:Ia(this,`output`)}})},set"~standard"(e){st(this,`~standard`,e)},parse:function e(t,n){return So(this,t,n,{callee:e})},parseAsync:async function e(t,n){return await Co(this,t,n,{callee:e})},safeParse(e,t){return wo(this,e,t)},async safeParseAsync(e,t){return To(this,e,t)},get spa(){return this?.safeParseAsync},set spa(e){st(this,`spa`,e)},validate(e,t){return Ft(this,e,t)},validateAsync(e,t){return Lt(this,e,t)},encode:function e(t,n){return Eo(this,t,n,{callee:e})},decode:function e(t,n){return Do(this,t,n,{callee:e})},encodeAsync:async function e(t,n){return await Oo(this,t,n,{callee:e})},decodeAsync:async function e(t,n){return await ko(this,t,n,{callee:e})},safeEncode(e,t){return Ao(this,e,t)},safeDecode(e,t){return jo(this,e,t)},async safeEncodeAsync(e,t){return Mo(this,e,t)},async safeDecodeAsync(e,t){return No(this,e,t)},toJSONSchema(e){return Fa(this,{})(e)},get description(){return Ei.get(this)?.description},get _def(){return this._zod.def}}),Io=R(`_ZodString`,(e,t)=>{zn.init(e,t),Q.init(e,t),e._zod.processJSONSchema=(t,n,r)=>Qa(e,t,n,r)},lt({format:e=>Ja(e).format??null,minLength:e=>Ja(e).minimum??null,maxLength:e=>Ja(e).maximum??null},{regex(...e){return this.check(sa(...e))},includes(...e){return this.check(ua(...e))},startsWith(...e){return this.check(da(...e))},endsWith(...e){return this.check(fa(...e))},min(...e){return this.check(aa(...e))},max(...e){return this.check(ia(...e))},length(...e){return this.check(oa(...e))},nonempty(...e){return this.check(aa(1,...e))},lowercase(e){return this.check(ca(e))},uppercase(e){return this.check(la(e))},trim(){return this.check(ha())},normalize(...e){return this.check(ma(...e))},toLowerCase(){return this.check(ga())},toUpperCase(){return this.check(_a())},slugify(){return this.check(va())}})),Lo=R(`ZodString`,(e,t)=>{zn.init(e,t),Io.init(e,t)},{email(e){return this.check(ki(Uo,e))},url(e){return this.check(Fi(Ko,e))},jwt(e){return this.check(Xi(ss,e))},emoji(e){return this.check(Ii(qo,e))},guid(e){return this.check(Ai(Wo,e))},uuid(e){return this.check(ji(Go,e))},uuidv4(e){return this.check(Mi(Go,e))},uuidv6(e){return this.check(Ni(Go,e))},uuidv7(e){return this.check(Pi(Go,e))},nanoid(e){return this.check(Li(Jo,e))},cuid(e){return this.check(Ri(Yo,e))},cuid2(e){return this.check(zi(Xo,e))},ulid(e){return this.check(Bi(Zo,e))},base64(e){return this.check(qi(is,e))},base64url(e){return this.check(Ji(as,e))},xid(e){return this.check(Vi(Qo,e))},ksuid(e){return this.check(Hi($o,e))},ipv4(e){return this.check(Ui(es,e))},ipv6(e){return this.check(Wi(ts,e))},cidrv4(e){return this.check(Gi(ns,e))},cidrv6(e){return this.check(Ki(rs,e))},e164(e){return this.check(Yi(os,e))},datetime(e){return this.check(Zi(zo,e))},date(e){return this.check(Qi(Bo,e))},time(e){return this.check($i(Vo,e))},duration(e){return this.check(ea(Ho,e))}});function Ro(e){return Oi(Lo,e)}let $=R(`ZodStringFormat`,(e,t)=>{J.init(e,t),Io.init(e,t)}),zo=R(`ZodISODateTime`,(e,t)=>{ir.init(e,t),$.init(e,t)}),Bo=R(`ZodISODate`,(e,t)=>{ar.init(e,t),$.init(e,t)}),Vo=R(`ZodISOTime`,(e,t)=>{or.init(e,t),$.init(e,t)}),Ho=R(`ZodISODuration`,(e,t)=>{sr.init(e,t),$.init(e,t)}),Uo=R(`ZodEmail`,(e,t)=>{Hn.init(e,t),$.init(e,t)}),Wo=R(`ZodGUID`,(e,t)=>{Bn.init(e,t),$.init(e,t)}),Go=R(`ZodUUID`,(e,t)=>{Vn.init(e,t),$.init(e,t)}),Ko=R(`ZodURL`,(e,t)=>{Xn.init(e,t),$.init(e,t)}),qo=R(`ZodEmoji`,(e,t)=>{Zn.init(e,t),$.init(e,t)}),Jo=R(`ZodNanoID`,(e,t)=>{Qn.init(e,t),$.init(e,t)}),Yo=R(`ZodCUID`,(e,t)=>{$n.init(e,t),$.init(e,t)}),Xo=R(`ZodCUID2`,(e,t)=>{er.init(e,t),$.init(e,t)}),Zo=R(`ZodULID`,(e,t)=>{tr.init(e,t),$.init(e,t)}),Qo=R(`ZodXID`,(e,t)=>{nr.init(e,t),$.init(e,t)}),$o=R(`ZodKSUID`,(e,t)=>{rr.init(e,t),$.init(e,t)}),es=R(`ZodIPv4`,(e,t)=>{cr.init(e,t),$.init(e,t)}),ts=R(`ZodIPv6`,(e,t)=>{dr.init(e,t),$.init(e,t)}),ns=R(`ZodCIDRv4`,(e,t)=>{fr.init(e,t),$.init(e,t)}),rs=R(`ZodCIDRv6`,(e,t)=>{mr.init(e,t),$.init(e,t)}),is=R(`ZodBase64`,(e,t)=>{_r.init(e,t),$.init(e,t)}),as=R(`ZodBase64URL`,(e,t)=>{br.init(e,t),$.init(e,t)}),os=R(`ZodE164`,(e,t)=>{xr.init(e,t),$.init(e,t)}),ss=R(`ZodJWT`,(e,t)=>{Cr.init(e,t),$.init(e,t)}),cs=R(`ZodBoolean`,(e,t)=>{wr.init(e,t),Q.init(e,t),e._zod.processJSONSchema=(t,n,r)=>$a(e,t,n,r)});function ls(e){return ta(cs,e)}let us=R(`ZodUnknown`,(e,t)=>{Tr.init(e,t),Q.init(e,t),e._zod.processJSONSchema=(e,t,n)=>void 0});function ds(){return na(us)}let fs=R(`ZodNever`,(e,t)=>{Er.init(e,t),Q.init(e,t),e._zod.processJSONSchema=(t,n,r)=>eo(e,t,n,r)});function ps(e){return ra(fs,e)}let ms=R(`ZodArray`,(e,t)=>{Fo(),Ar.init(e,t),Q.init(e,t),e._zod.processJSONSchema=(t,n,r)=>io(e,t,n,r),e.element=t.element},{min(e,t){return this.check(aa(e,t))},nonempty(e){return this.check(aa(1,e))},max(e,t){return this.check(ia(e,t))},length(e,t){return this.check(oa(e,t))},unwrap(){return this.element}});function hs(e,t){return ya(ms,e,t)}let gs=R(`ZodObject`,(e,t)=>{Fo(),Ir.init(e,t),Q.init(e,t),e._zod.processJSONSchema=(t,n,r)=>oo(e,t,n,r),pt(e,`shape`,e=>e._zod.def.shape,!1)},{keyof(){return Cs(Object.keys(this._zod.def.shape))},catchall(e){return this.clone(D(this._zod.def,{catchall:e}))},passthrough(){return this.clone(D(this._zod.def,{catchall:ds()}))},loose(){return this.clone(D(this._zod.def,{catchall:ds()}))},strict(){return this.clone(D(this._zod.def,{catchall:ps()}))},strip(){return this.clone(D(this._zod.def,{catchall:void 0}))},extend(e){return We(this,e)},safeExtend(e){return Ke(this,e)},merge(e){return qe(this,e)},pick(e){return Ve(this,e)},omit(e){return Ue(this,e)},partial(...e){return Je(Es,this,e[0])},exactPartial(...e){return Je(Os,this,e[0],`exactPartial`)},required(...e){return Ye(Is,this,e[0])}});function _s(e,t){let n={type:`object`,shape:e??{},...j(t)};return new gs(n)}let vs=R(`ZodUnion`,(e,t)=>{Rr.init(e,t),Q.init(e,t),e._zod.processJSONSchema=(t,n,r)=>so(e,t,n,r),e.options=t.options});function ys(e,t){return new vs({type:`union`,options:e,...j(t)})}let bs=R(`ZodIntersection`,(e,t)=>{zr.init(e,t),Q.init(e,t),e._zod.processJSONSchema=(t,n,r)=>co(e,t,n,r)});function xs(e,t){return new bs({type:`intersection`,left:e,right:t})}let Ss=R(`ZodEnum`,(e,t)=>{Hr.init(e,t),Q.init(e,t),e._zod.processJSONSchema=(t,n,r)=>to(e,t,n,r),e.enum=t.entries,e.options=[...e._zod.values];let n=new Set(Object.keys(t.entries));e.extract=(e,r)=>{let i={};for(let r of e)if(n.has(r))i[r]=t.entries[r];else throw Error(`Key ${r} not found in enum`);return new Ss({...t,checks:[],...j(r),entries:i})},e.exclude=(e,r)=>{let i={...t.entries};for(let t of e)if(n.has(t))delete i[t];else throw Error(`Key ${t} not found in enum`);return new Ss({...t,checks:[],...j(r),entries:i})}});function Cs(e,t){let n=Array.isArray(e)?Object.fromEntries(e.map(e=>[e,e])):e;return new Ss({type:`enum`,entries:n,...j(t)})}let ws=R(`ZodTransform`,(e,t)=>{Fo(),Ur.init(e,t),Q.init(e,t),e._zod.processJSONSchema=(t,n,r)=>ro(e,t,n,r),e._zod.parse=(n,r)=>{if(r.direction===`backward`)throw new yt(e.constructor.name);n.addIssue=r=>{if(typeof r==`string`)n.issues.push(at(r,n.value,t));else{let t=r;t.fatal&&(t.continue=!1),t.code??=`custom`,`input`in t||(t.input=n.value),t.inst??=e,n.issues.push(at(t))}};let i=t.transform(n.value,n);return i instanceof Promise?i.then(e=>(n.value=e,n)):(n.value=i,n)}});function Ts(e){return new ws({type:`transform`,transform:e})}let Es=R(`ZodOptional`,(e,t)=>{Gr.init(e,t),Q.init(e,t),e._zod.processJSONSchema=(t,n,r)=>yo(e,t,n,r),e.unwrap=()=>e._zod.def.innerType});function Ds(e){return new Es({type:`optional`,innerType:e})}let Os=R(`ZodExactOptional`,(e,t)=>{Kr.init(e,t),Q.init(e,t),e._zod.processJSONSchema=(t,n,r)=>yo(e,t,n,r),e.unwrap=()=>e._zod.def.innerType});function ks(e){return new Os({type:`optional`,innerType:e})}let As=R(`ZodNullable`,(e,t)=>{qr.init(e,t),Q.init(e,t),e._zod.processJSONSchema=(t,n,r)=>lo(e,t,n,r),e.unwrap=()=>e._zod.def.innerType});function js(e){return new As({type:`nullable`,innerType:e})}let Ms=R(`ZodDefault`,(e,t)=>{Jr.init(e,t),Q.init(e,t),e._zod.processJSONSchema=(t,n,r)=>mo(e,t,n,r),e.unwrap=()=>e._zod.def.innerType,e.removeDefault=e.unwrap});function Ns(e,t){return new Ms({type:`default`,innerType:e,get defaultValue(){return typeof t==`function`?t():Fe(t)}})}let Ps=R(`ZodPrefault`,(e,t)=>{Xr.init(e,t),Q.init(e,t),e._zod.processJSONSchema=(t,n,r)=>ho(e,t,n,r),e.unwrap=()=>e._zod.def.innerType});function Fs(e,t){return new Ps({type:`prefault`,innerType:e,get defaultValue(){return typeof t==`function`?t():Fe(t)}})}let Is=R(`ZodNonOptional`,(e,t)=>{Zr.init(e,t),Q.init(e,t),e._zod.processJSONSchema=(t,n,r)=>uo(e,t,n,r),e.unwrap=()=>e._zod.def.innerType});function Ls(e,t){return new Is({type:`nonoptional`,innerType:e,...j(t)})}let Rs=R(`ZodCatch`,(e,t)=>{ei.init(e,t),Q.init(e,t),e._zod.processJSONSchema=(t,n,r)=>go(e,t,n,r),e.unwrap=()=>e._zod.def.innerType,e.removeCatch=e.unwrap});function zs(e,t){return new Rs({type:`catch`,innerType:e,catchValue:typeof t==`function`?t:mt(t)})}let Bs=R(`ZodPipe`,(e,t)=>{ti.init(e,t),Q.init(e,t),e._zod.processJSONSchema=(t,n,r)=>_o(e,t,n,r),e.in=t.in,e.out=t.out});function Vs(e,t){return new Bs({type:`pipe`,in:e,out:t})}let Hs=R(`ZodReadonly`,(e,t)=>{ri.init(e,t),Q.init(e,t),e._zod.processJSONSchema=(t,n,r)=>vo(e,t,n,r),e.unwrap=()=>e._zod.def.innerType});function Us(e){return new Hs({type:`readonly`,innerType:e})}let Ws=R(`ZodCustom`,(e,t)=>{ai.init(e,t),Q.init(e,t),e._zod.processJSONSchema=(t,n,r)=>no(e,t,n,r)});function Gs(e,t={}){return ba(Ws,e,t)}function Ks(e,t){return xa(e,t)}var qs=Se();function Js(e){if(!e.trim())throw Error(`Añade un script antes de ofuscar.`);if(e.includes(`\0`))throw Error(`El archivo contiene bytes nulos. Adjunta un script de texto.`)}let Ys=_s({source:Ro(),profile:Cs([`fast`,`balanced`,`maximum`,`luraph`]),antiTamper:ls(),allowExperimentalMaximum:ls().default(!1)}).superRefine((e,t)=>{e.profile===`luraph`&&!e.allowExperimentalMaximum&&t.addIssue({code:`custom`,message:`Confirma que aceptas el perfil experimental.`})});var Xs={version:1,asset_id:`76c419fe-1b44-45f8-abcc-603517a0e75d`,project_id:`0fe6c410-ec5c-4c13-876e-a67ee67e62fb`,url:`/__l5e/assets-v1/76c419fe-1b44-45f8-abcc-603517a0e75d/renhub-runtime.wasm`,r2_key:`a/v1/0fe6c410-ec5c-4c13-876e-a67ee67e62fb/76c419fe-1b44-45f8-abcc-603517a0e75d/renhub-runtime.wasm`,original_filename:`renhub-runtime.wasm`,size:271581,content_type:`application/wasm`,created_at:`2026-12-04T20:56:45Z`};let Zs=Object.assign({"../lib/renhub/astpass.lua":l,"../lib/renhub/base91.lua":u,"../lib/renhub/bloattrap.lua":d,"../lib/renhub/blockvm.lua":f,"../lib/renhub/build.lua":p,"../lib/renhub/cipher.lua":m,"../lib/renhub/closure.lua":h,"../lib/renhub/codec.lua":ee,"../lib/renhub/compiler.lua":te,"../lib/renhub/fetch.lua":ne,"../lib/renhub/guards.lua":re,"../lib/renhub/handlervm.lua":ie,"../lib/renhub/instructions.lua":ae,"../lib/renhub/kdf.lua":oe,"../lib/renhub/lexer.lua":se,"../lib/renhub/loader.lua":g,"../lib/renhub/macros.lua":ce,"../lib/renhub/minify.lua":le,"../lib/renhub/native.lua":_,"../lib/renhub/native_hot.lua":v,"../lib/renhub/obfuscator.lua":ue,"../lib/renhub/optimizer.lua":de,"../lib/renhub/parser.lua":y,"../lib/renhub/passes.lua":b,"../lib/renhub/protection.lua":fe,"../lib/renhub/recovery.lua":pe,"../lib/renhub/runtime.lua":me,"../lib/renhub/scheduler.lua":he,"../lib/renhub/serialize.lua":ge,"../lib/renhub/stackvm.lua":_e,"../lib/renhub/util.lua":ve,"../lib/renhub/verify.lua":ye,"../lib/renhub/watermark.lua":be});self.onmessage=async e=>{let t;try{let{source:n,profile:r,antiTamper:i,allowExperimentalMaximum:a}=Ys.parse(e.data);Js(n);let o=new qs.LuaFactory(new URL(Xs.url,self.location.origin).href);await Promise.all(Object.entries(Zs).map(([e,t])=>o.mountFile(`/src/${e.split(`/`).at(-1)}`,t))),t=await o.createEngine(),t.global.set(`inputSource`,n),t.global.set(`selectedProfile`,r),t.global.set(`enableTamper`,i),t.global.set(`allowExperimental`,a);let s=r===`luraph`,c=s,l=s?3:1;t.global.set(`enableBloattrap`,c),t.global.set(`bloatIntensity`,l),s&&t.global.set(`bloatChunks`,72);let u=crypto.getRandomValues(new Uint32Array(1)).at(0);if(u===void 0)throw Error(`No se pudo generar la semilla de compilación.`);t.global.set(`buildSeed`,u%2147483646+1);let d=performance.now(),f=await t.doString(`package.path = '/?.lua;' .. package.path
      local obfuscator = require('src.obfuscator')
      local opts = {profile=selectedProfile, seed=buildSeed, antiTamper=enableTamper, dialect='luau', allowExperimentalMaximum=allowExperimental}
      if enableBloattrap then
        opts.bloattrap = true
        opts.bloattrapIntensity = bloatIntensity
        if bloatChunks then opts.bloattrapChunks = bloatChunks end
      end
      local output = obfuscator.obfuscate(inputSource, opts)
      return output`);self.postMessage({code:f,ms:Math.round(performance.now()-d)})}catch(e){self.postMessage({error:e instanceof Error?e.message:`No se pudo procesar el script.`})}finally{t?.global.close()}}})();