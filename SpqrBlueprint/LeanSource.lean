import VersoManual

open Lean Elab
open Verso Doc Elab ArgParse
open Verso.Genre Manual
open Verso.Output (Html)

/-!
# Lean source of the nodes

The Lean pill of a node shows the source text of its declarations, as in the secure-messaging
blueprint. SPQR has no `-- ANCHOR:` markers, so Verso's `anchor` blocks cannot quote it. Instead,
`:::leanSources` reads the `(lean := "...")` names of the chapter that contains it, finds each
declaration in the source of the pinned SPQR package, and writes the text into a hidden block.
`styleJs` puts the text into the pill. The text is that of the pinned commit, so it cannot drift
from the code. A theorem shows its statement, without the proof. The leading docstring is left
out.
-/

namespace SpqrBlueprint

/-- The names in the `(lean := "...")` attributes of a chapter's source text. -/
def leanAttrNames (src : String) : Array Name := Id.run do
  let mut out := #[]
  for part in (src.splitOn "(lean := \"").drop 1 do
    let names := (part.splitOn "\"").headD ""
    for n in names.splitOn "," do
      let n := n.trimAscii.copy
      if !n.isEmpty then
        let nm := n.toName
        if !out.contains nm then out := out.push nm
  return out

/-- Drop a leading doc comment `/-- ... -/`. -/
def dropDocComment (s : String) : String :=
  let t := s.trimAsciiStart.copy
  if t.startsWith "/--" then
    match t.splitOn "-/" with
    | _ :: rest => ("-/".intercalate rest).trimAsciiStart.copy
    | [] => t
  else t

/-- The text before the first `:=` that is outside brackets, comments and strings, or `none`. -/
partial def beforeTopAssign (cs : List Char) : Option (List Char) :=
  go cs [] 0
where
  go : List Char → List Char → Nat → Option (List Char)
    | [], _, _ => none
    | ':' :: '=' :: _, acc, 0 => some acc.reverse
    | '-' :: '-' :: rest, acc, d =>
      let (c, r) := rest.span (· != '\n')
      go r (c.reverse ++ ['-', '-'] ++ acc) d
    | '/' :: '-' :: rest, acc, d =>
      let (c, r) := skipBlock rest 1 ['-', '/']
      go r (c ++ acc) d
    | '"' :: rest, acc, d =>
      let (c, r) := skipString rest ['"']
      go r (c ++ acc) d
    | c :: rest, acc, d =>
      let d' := if "([{⟨".contains c then d + 1
        else if ")]}⟩".contains c then d - 1 else d
      go rest (c :: acc) d'
  /-- Skip a nested block comment; returns the skipped text reversed. -/
  skipBlock : List Char → Nat → List Char → List Char × List Char
    | [], _, acc => (acc, [])
    | '-' :: '/' :: rest, 1, acc => ('/' :: '-' :: acc, rest)
    | '-' :: '/' :: rest, n, acc => skipBlock rest (n - 1) ('/' :: '-' :: acc)
    | '/' :: '-' :: rest, n, acc => skipBlock rest (n + 1) ('-' :: '/' :: acc)
    | c :: rest, n, acc => skipBlock rest n (c :: acc)
  skipString : List Char → List Char → List Char × List Char
    | [], acc => (acc, [])
    | '\\' :: c :: rest, acc => skipString rest (c :: '\\' :: acc)
    | '"' :: rest, acc => ('"' :: acc, rest)
    | c :: rest, acc => skipString rest (c :: acc)

/-- The source file of a module in one of the packages under `.lake/packages`. -/
def findModuleSource (mod : Name) : IO (Option System.FilePath) := do
  let rel : System.FilePath := ("/".intercalate (mod.components.map (·.toString))) ++ ".lean"
  let pkgs : System.FilePath := ".lake" / "packages"
  if !(← pkgs.isDir) then return none
  for entry in ← pkgs.readDir do
    let path := entry.path / rel
    if ← path.pathExists then return some path
  return none

/-- The source text of a declaration: the statement of a theorem, the whole of anything else. -/
def declSource (n : Name) : CoreM (Option String) := do
  let env ← getEnv
  let some idx := env.getModuleIdxFor? n | return none
  let some mod := env.header.moduleNames[idx.toNat]? | return none
  let some ranges ← findDeclarationRanges? n | return none
  let some path ← findModuleSource mod | return none
  let lines := (← IO.FS.readFile path).splitOn "\n"
  let first := ranges.range.pos.line
  let last := ranges.range.endPos.line
  let sel := (lines.drop (first - 1)).take (last - first + 1)
  let sel := sel.mapIdx fun i l =>
    let l := if i + 1 == sel.length then String.ofList (l.toList.take ranges.range.endPos.column) else l
    if i == 0 then String.ofList (l.toList.drop ranges.range.pos.column) else l
  let text := dropDocComment ("\n".intercalate sel)
  let text :=
    match env.find? n with
    | some (.thmInfo _) =>
      match beforeTopAssign text.toList with
      | some cs => String.ofList cs
      | none => text
    | _ => text
  return some text.trimAsciiEnd.copy

block_extension Block.leanSources (sources : Array (String × String)) where
  data := ToJson.toJson sources
  traverse _ _ _ := pure none
  toTeX := none
  toHtml :=
    open Verso.Output.Html in
    some <| fun _ _ _ data _ => do
      let .ok sources := FromJson.fromJson? (α := Array (String × String)) data
        | reportError s!"Error deserializing leanSources data: {data}"; pure .empty
      let items : Array Html := sources.map fun (n, code) => {{<pre data-decl={{n}}>{{code}}</pre>}}
      pure {{<div class="spqr-lean-sources" hidden="hidden">{{items}}</div>}}

/-- `:::leanSources` at the end of a chapter: the source text of every declaration that a
`(lean := "...")` attribute of the chapter names. -/
@[directive]
def leanSources : DirectiveExpanderOf Unit
  | (), _ => do
    let src := (← getFileMap).source
    let mut out : Array (String × String) := #[]
    for n in leanAttrNames src do
      match ← declSource n with
      | some code => out := out.push (n.toString, code)
      | none => logWarning m!"leanSources: no source text for {n}"
    ``(Verso.Doc.Block.other (Block.leanSources $(quote out)) #[])

end SpqrBlueprint
