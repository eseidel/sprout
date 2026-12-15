import Sprout.Syntax

/-!
# Parsing `.sprout` source

```
struct State { balance: Int, page: Page }
enum Page { Home, Confirm }

fn view(st: State) -> List<Draw> {
  let label = "$" ++ str(st.balance);
  if st.page == Page.Home { return [text(10, 54, label, Color.Black)]; }
  return [];
}
```

Comments start with `//`. Precedence, loosest first: `||`, `&&`, comparisons,
`++`, `+ -`, `* / %`, prefix `! - &`, then `.field`.
-/

namespace Sprout.Parse

inductive Tok where
  | ident (s : String)
  | int (n : Nat)
  | str (s : String)
  | sym (s : String)
  deriving Repr, BEq, Inhabited

def Tok.describe : Tok → String
  | .ident s => s!"'{s}'"
  | .int n => s!"number {n}"
  | .str s => s!"string \"{s}\""
  | .sym s => s!"'{s}'"

structure PTok where
  tok : Tok
  line : Nat
  col : Nat
  deriving Inhabited

def twoCharSyms : List String := ["->", "==", "!=", "<=", ">=", "&&", "||", "++"]
def oneCharSyms : String := "{}()[],:;.=<>+-*/%!&"

partial def tokenize (src : String) : Except String (Array PTok) :=
  go src.toList 1 1 #[]
where
  go : List Char → Nat → Nat → Array PTok → Except String (Array PTok)
  | [], _, _, acc => .ok acc
  | c :: cs, line, col, acc =>
    if c == '\n' then go cs (line + 1) 1 acc
    else if c.isWhitespace then go cs line (col + 1) acc
    else if c == '/' && cs.head? == some '/' then
      go (cs.dropWhile (· != '\n')) line col acc
    else if c.isDigit then
      let (ds, rest) := (c :: cs).span Char.isDigit
      go rest line (col + ds.length) (acc.push ⟨.int (String.ofList ds).toNat!, line, col⟩)
    else if c.isAlpha || c == '_' then
      let (w, rest) := (c :: cs).span fun d => d.isAlphanum || d == '_'
      go rest line (col + w.length) (acc.push ⟨.ident (String.ofList w), line, col⟩)
    else if c == '"' then
      let (s, rest) := cs.span (fun d => d != '"' && d != '\n')
      match rest with
      | '"' :: rest => go rest line (col + s.length + 2) (acc.push ⟨.str (String.ofList s), line, col⟩)
      | _ => .error s!"{line}:{col}: unterminated string"
    else
      let two := match cs with
        | d :: _ => String.ofList [c, d]
        | [] => ""
      if twoCharSyms.contains two then
        go cs.tail line (col + 2) (acc.push ⟨.sym two, line, col⟩)
      else if oneCharSyms.contains c then
        go cs line (col + 1) (acc.push ⟨.sym c.toString, line, col⟩)
      else .error s!"{line}:{col}: unexpected character '{c}'"

structure PState where
  toks : Array PTok
  pos : Nat := 0

abbrev P := StateT PState (Except String)

def peek : P (Option Tok) := do
  let s ← get
  return s.toks[s.pos]?.map (·.tok)

def peek2 : P (Option Tok) := do
  let s ← get
  return s.toks[s.pos + 1]?.map (·.tok)

def advance : P Unit := modify fun s => { s with pos := s.pos + 1 }

def fail {α} (msg : String) : P α := do
  let s ← get
  let where_ := match s.toks[s.pos]? with
    | some t => s!"{t.line}:{t.col}"
    | none => "end of file"
  throw s!"{where_}: {msg}"

def next : P Tok := do
  match ← peek with
  | some t => advance; return t
  | none => fail "unexpected end of file"

def expect (s : String) : P Unit := do
  match ← peek with
  | some (.sym t) => if t == s then advance else fail s!"expected '{s}', got '{t}'"
  | some t => fail s!"expected '{s}', got {t.describe}"
  | none => fail s!"expected '{s}', got end of file"

def accept (s : String) : P Bool := do
  match ← peek with
  | some (.sym t) => if t == s then advance; return true else return false
  | _ => return false

def ident : P String := do
  match ← next with
  | .ident s => return s
  | t => fail s!"expected a name, got {t.describe}"

def keywords : List String := ["uses", "module", "import", "pub", "for", "in", "screen", "promise", "fn", "let", "if", "else", "return", "struct", "enum", "inout",
  "true", "false"]

def isUpper (s : String) : Bool := s.front.isUpper

partial def parseTy : P Ty := do
  match ← ident with
  | "List" => do
    expect "<"
    let t ← parseTy
    expect ">"
    return .list t
  | "Int" => return .int
  | "Bool" => return .bool
  | "String" => return .string
  | "Draw" => return .draw
  | "Fn" => return .fn
  | "Unit" => return .unit
  | n => return .named n

/-- `a, b, c` up to `close`, allowing a trailing comma. -/
partial def commaList {α} (close : String) (item : P α) : P (List α) := do
  let mut out := #[]
  repeat
    if ← accept close then break
    out := out.push (← item)
    if ← accept close then break
    expect ","
  return out.toList

mutual
  partial def parsePrimary (structOk : Bool) : P Expr := do
    match ← next with
    | .int n => return .int n
    | .str s => return .str s
    | .sym "(" =>
      let e ← parseExpr true
      expect ")"
      return e
    | .sym "[" => return .list (← commaList "]" (parseExpr true))
    | .ident "true" => return .bool true
    | .ident "false" => return .bool false
    | .ident name =>
      if keywords.contains name then fail s!"unexpected '{name}'"
      match ← peek with
      | some (.sym "(") =>
        advance
        return .call name (← commaList ")" (parseExpr true))
      | some (.sym ".") =>
        if isUpper name then
          advance
          return .tag name (← ident)
        else return .var name
      | some (.sym "{") =>
        if structOk && isUpper name then
          advance
          let fields ← commaList "}" do
            let f ← ident
            expect ":"
            return (f, ← parseExpr true)
          return .record name fields
        else return .var name
      | _ => return .var name
    | t => fail s!"expected an expression, got {t.describe}"

  partial def parsePostfix (structOk : Bool) : P Expr := do
    let mut e ← parsePrimary structOk
    while ← accept "." do
      e := .field e (← ident)
    return e

  partial def parseUnary (structOk : Bool) : P Expr := do
    if ← accept "!" then return .not (← parseUnary structOk)
    if ← accept "-" then return .neg (← parseUnary structOk)
    if ← accept "&" then return .ref (← parsePostfix structOk)
    parsePostfix structOk

  partial def parseBinLevel (ops : List (String × BinOp)) (sub : Bool → P Expr)
      (structOk : Bool) : P Expr := do
    let mut e ← sub structOk
    repeat
      match ← peek with
      | some (.sym s) =>
        match ops.lookup s with
        | some op => advance; e := .bin op e (← sub structOk)
        | none => break
      | _ => break
    return e

  partial def parseMul (structOk : Bool) : P Expr :=
    parseBinLevel [("*", .mul), ("/", .div), ("%", .mod)] parseUnary structOk
  partial def parseAdd (structOk : Bool) : P Expr :=
    parseBinLevel [("+", .add), ("-", .sub)] parseMul structOk
  partial def parseConcat (structOk : Bool) : P Expr :=
    parseBinLevel [("++", .concat)] parseAdd structOk

  partial def parseCmp (structOk : Bool) : P Expr := do
    let e ← parseConcat structOk
    let ops := [("==", BinOp.eq), ("!=", .ne), ("<", .lt), ("<=", .le), (">", .gt), (">=", .ge)]
    match ← peek with
    | some (.sym s) =>
      match ops.lookup s with
      | some op => advance; return .bin op e (← parseConcat structOk)
      | none => return e
    | _ => return e

  partial def parseAnd (structOk : Bool) : P Expr :=
    parseBinLevel [("&&", .and)] parseCmp structOk
  partial def parseExpr (structOk : Bool) : P Expr :=
    parseBinLevel [("||", .or)] parseAnd structOk
end

def Expr.lpath : Expr → Option (String × List String)
  | .var x => some (x, [])
  | .field e f => (Expr.lpath e).map fun (x, fs) => (x, fs ++ [f])
  | _ => none

mutual
  partial def parseBlock : P (List Stmt) := do
    expect "{"
    let mut out := #[]
    repeat
      if ← accept "}" then break
      out := out.push (← parseStmt)
    return out.toList

  partial def parseIf : P Stmt := do
    let c ← parseExpr false
    let t ← parseBlock
    if (← peek) == some (.ident "else") then
      advance
      if (← peek) == some (.ident "if") then
        advance
        return .if_ c t [← parseIf]
      return .if_ c t (← parseBlock)
    return .if_ c t []

  partial def parseStmt : P Stmt := do
    match ← peek with
    | some (.ident "let") =>
      advance
      let x ← ident
      expect "="
      let e ← parseExpr true
      expect ";"
      return .let_ x e
    | some (.ident "return") =>
      advance
      if ← accept ";" then return .ret none
      let e ← parseExpr true
      expect ";"
      return .ret (some e)
    | some (.ident "if") => advance; parseIf
    | some (.ident "for") =>
      advance
      let x ← ident
      unless (← peek) == some (.ident "in") do fail "expected in"
      advance
      let e ← parseExpr false
      return .for_ x e (← parseBlock)
    | _ =>
      let e ← parseExpr true
      if ← accept "=" then
        let some (x, fs) := Expr.lpath e
          | fail "can only assign to a variable or a field of one"
        let v ← parseExpr true
        expect ";"
        return .assign x fs v
      expect ";"
      match e with
      | .call .. => return .expr e
      | _ => fail "a statement must be let, an assignment, if, return or a call"
end

def parseParam : P Param := do
  let inout ← do
    if (← peek) == some (.ident "inout") then advance; pure true else pure false
  let name ← ident
  expect ":"
  return ⟨name, inout, ← parseTy⟩

def parseFn : P Fn := do
  advance
  let name ← ident
  expect "("
  let params ← commaList ")" parseParam
  let ret ← do if ← accept "->" then parseTy else pure Ty.unit
  let body ← parseBlock
  return { name, params, ret, body }

def parseProgram : P Program := do
  let mut prog : Program := {}
  let mut mod := ""
  let mut imports : List String := []
  repeat
    let mut isPub := false
    if (← peek) == some (.ident "pub") then
      advance
      isPub := true
      unless (← peek) == some (.ident "fn") || (← peek) == some (.ident "struct") do
        fail "pub goes before fn or struct (enums are always public)"
    match ← peek with
    | none => break
    | some (.ident "module") =>
      advance
      unless mod == "" do fail "a file is one module"
      mod ← ident
      expect ";"
    | some (.ident "import") =>
      advance
      imports := imports ++ [← ident]
      expect ";"
    | some (.ident "struct") =>
      advance
      let name ← ident
      expect "{"
      let fields ← commaList "}" do
        let f ← ident
        expect ":"
        return (f, ← parseTy)
      prog := { prog with structs := prog.structs ++ [{ name, fields, isPub }] }
    | some (.ident "enum") =>
      advance
      let name ← ident
      expect "{"
      let cases ← commaList "}" ident
      prog := { prog with enums := prog.enums ++ [{ name, cases }] }
    | some (.ident "fn") =>
      prog := { prog with fns := prog.fns ++ [{ ← parseFn with isPub }] }
    | some (.ident "uses") =>
      advance
      let s ← ident
      expect ";"
      prog := { prog with uses := prog.uses ++ [s] }
    | some (.ident "screen") =>
      advance
      let num : P Nat := do
        match ← next with
        | .int n => if n > 0 && n ≤ 400 then pure n else fail "screen sizes are 1 to 400 pixels"
        | t => fail s!"expected a number, got {t.describe}"
      let w ← num
      let h ← num
      expect ";"
      prog := { prog with screen := some (w, h) }
    | some (.ident "promise") =>
      fail "promises aren't written in Sprout: they are Lean predicates over the app's trace, in apps/<app>/Promises.lean (see Sprout/Trace.lean)"
    | some t => fail s!"expected module, import, uses, screen, struct, enum or fn, got {t.describe}"
  return { prog with
    structs := prog.structs.map ({ · with mod })
    enums := prog.enums.map ({ · with mod })
    fns := prog.fns.map ({ · with mod })
    modules := [(mod, imports)] }

def parse (src : String) : Except String Program := do
  let toks ← tokenize src
  let (p, _) ← parseProgram.run { toks }
  return p

end Sprout.Parse
