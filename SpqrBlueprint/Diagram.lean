import VersoManual
import VersoManual.Diagrams
import SpqrBlueprint.DiagramVersion

open Lean Elab
open Verso Doc Elab ArgParse
open Verso.Genre Manual
open Verso.Output (Html)
open Verso.Doc.Html (HtmlT)

namespace SpqrBlueprint

/-- The Verso domain that holds the labeled figures. The data of a figure is its number. -/
def figureDomain : Name := `SpqrBlueprint.figure

/-- The figure counters, one for each chapter, in the traversal state. -/
def figureCounters : Name := `SpqrBlueprint.figureCounters

/-- The number of the chapter that the traversal is in. -/
def chapterNumber (ctxt : TraverseContext) : Option Nat :=
  ctxt.sectionNumber.findSome? fun
    | some (.nat n) => some n
    | _ => none

/-- The number of a labeled figure, for example `"1.2"`, once the traversal assigned it. -/
def figureNumber? (st : TraverseState) (label : String) : Option String :=
  st.getDomainObject? figureDomain label >>= fun obj => (obj.data.getObjValAs? String "number").toOption

-- A figure with an optional label and caption. The contents are the figure itself. A wide
-- figure can be wider than the text column, up to the width of the page.
block_extension Block.figure (label : Option String) (caption : Option String) (wide : Bool) where
  data := ToJson.toJson (label, caption, wide)

  traverse id data _ := do
    let .ok (label?, _, _) := FromJson.fromJson? (α := Option String × Option String × Bool) data
      | reportError s!"Error deserializing figure data: {data}"; pure none
    let some label := label? | pure none
    let path ← (·.path) <$> read
    let _ ← externalTag id path label
    modify (·.saveDomainObject figureDomain label id)
    -- Traversal runs until nothing changes, so number each figure only once.
    if (figureNumber? (← get) label).isNone then
      let ch := (chapterNumber (← read)).getD 0
      let counters : Json := match (← get).get? figureCounters with
        | some (.ok j) => j
        | _ => Json.mkObj []
      let k := ((counters.getObjValAs? Nat (toString ch)).toOption.getD 0) + 1
      modify fun st =>
        (st.set figureCounters (counters.setObjVal! (toString ch) (toJson k))).saveDomainObjectData
          figureDomain label (Json.mkObj [("number", toJson s!"{ch}.{k}")])
    pure none

  toHtml :=
    open Verso.Output.Html in
    some <| fun _ goB id data contents => do
      let .ok (label?, caption?, wide) :=
          FromJson.fromJson? (α := Option String × Option String × Bool) data
        | reportError s!"Error deserializing figure data: {data}"; pure .empty
      let st ← HtmlT.state
      let number? := label? >>= figureNumber? st
      let title := match number? with
        | some n => s!"Figure {n}."
        | none => "Figure."
      let captionHtml : Html := match caption? with
        | some c => {{<figcaption><strong>{{title}}</strong>" "{{c}}</figcaption>}}
        | none => .empty
      let «class» := if wide then "spqr-figure spqr-wide" else "spqr-figure"
      pure {{<figure class={{«class»}} {{st.htmlId id}}>{{← contents.mapM goB}}{{captionHtml}}</figure>}}

  toTeX := some <| fun _ goB _ _ contents => do
    pure <| .seq (← contents.mapM goB)

  extraCss := [
r##"
figure.spqr-figure { margin: 1.5em 0; }
/* `main` is a query container, so 100cqw is the width of the page next to the ToC. The text
   column is at the left of `main` until `main` is 1212px wide, and centered after. */
figure.spqr-figure.spqr-wide {
  --spqr-wide-width: min(calc(100cqw - 3rem), 80rem);
  width: var(--spqr-wide-width);
  max-width: none;
}
@container main (width >= 1212px) {
  figure.spqr-figure.spqr-wide { margin-left: calc((100% - var(--spqr-wide-width)) / 2); }
}
figure.spqr-figure figcaption {
  margin-top: 0.5em; text-align: center; font-size: 0.95em;
  font-family: var(--verso-text-font-family);
}
figure.spqr-figure svg { cursor: zoom-in; }
"##
  ]

  -- A click on a figure shows its diagram bigger, over the whole page. A click or Escape closes
  -- it. `scripts/single_page.py` has a copy of this script.
  extraJs := [
r##"
document.addEventListener("click", (e) => {
  const open = document.getElementById("figure-zoom");
  if (open) {
    open.remove();
    return;
  }
  if (e.target.closest("a")) return;
  const svg = e.target.closest("figure.spqr-figure svg");
  if (!svg) return;
  // Fit the window, but never go below the natural size (Graphviz units are pt). A bigger
  // diagram scrolls.
  const vb = svg.viewBox.baseVal;
  const w = vb.width * 4 / 3, h = vb.height * 4 / 3;
  const s = Math.max(1, Math.min((innerWidth - 32) / w, (innerHeight - 32) / h));
  const big = svg.cloneNode(true);
  big.style.cssText = `display:block;flex:none;margin:auto;max-width:none;` +
    `width:${w * s}px;height:${h * s}px`;
  const box = document.createElement("div");
  box.id = "figure-zoom";
  box.style.cssText = "position:fixed;inset:0;z-index:1000;display:flex;overflow:auto;" +
    "padding:1rem;box-sizing:border-box;background:#fff;cursor:zoom-out";
  box.appendChild(big);
  document.body.appendChild(box);
});
document.addEventListener("keydown", (e) => {
  if (e.key === "Escape") document.getElementById("figure-zoom")?.remove();
});
"##
  ]

-- A link to a labeled figure. Its text is the figure number, for example "Figure 1.2".
inline_extension Inline.figureRef (label : String) where
  data := toJson label
  traverse _ _ _ := pure none
  toTeX := some <| fun _ _ _ _ => pure .empty
  toHtml :=
    open Verso.Output.Html in
    some <| fun _ _ data _ => do
      let .ok label := FromJson.fromJson? (α := String) data
        | reportError s!"Error deserializing figure reference: {data}"; pure .empty
      let st ← HtmlT.state
      match st.resolveDomainObject figureDomain label, figureNumber? st label with
      | .ok dest, some n => pure {{<a href={{dest.link}}>s!"Figure {n}"</a>}}
      | _, _ =>
        reportError s!"Unknown figure label '{label}'"
        pure {{s!"Figure ?"}}

/-- Arguments of `svgDiagram`: an SVG file under `diagrams/`, an optional CSS width, and an
optional label and caption. A label makes the figure numbered and lets `figRef` link to it.
`wide := true` lets the figure be wider than the text column. -/
structure SvgDiagramConfig where
  file : String
  width : Option String
  label : Option String
  caption : Option String
  wide : Bool

section
variable [Monad m] [MonadInfoTree m] [MonadLiftT CoreM m] [MonadEnv m] [MonadError m]

instance : FromArgs SvgDiagramConfig m :=
  ⟨SvgDiagramConfig.mk <$> .positional `file .string <*> .named `width .string true <*>
    .named `label .string true <*> .named `caption .string true <*>
    ((·.getD false) <$> .named `wide .bool true)⟩

end

/-- Embed `diagrams/<file>`, a pre-rendered SVG (see `diagrams/render.sh`). -/
@[directive]
def svgDiagram : DirectiveExpanderOf SvgDiagramConfig
  | cfg, _ => do
    let svg ← (IO.FS.readFile (("diagrams" : System.FilePath) / cfg.file) : IO String)
    ``(Verso.Doc.Block.other (Block.figure $(quote cfg.label) $(quote cfg.caption) $(quote cfg.wide))
        #[Verso.Doc.Block.other
          (Block.diagram $(quote svg) $(quote (cfg.width.getD "100%")) "\\textwidth" false) #[]])

/-- The argument of `figRef`: the label of a figure. -/
structure FigRefArgs where
  label : String

section
variable [Monad m] [MonadInfoTree m] [MonadLiftT CoreM m] [MonadEnv m] [MonadError m]

instance : FromArgs FigRefArgs m := ⟨FigRefArgs.mk <$> .positional `label .string⟩

end

/-- `{figRef "label"}[]` links to the figure with that label. -/
@[role]
def figRef : RoleExpanderOf FigRefArgs
  | {label}, _ => ``(Verso.Doc.Inline.other (Inline.figureRef $(quote label)) #[])

-- A hidden marker with the name of a definition or theorem. `styleJs` moves the name into the
-- heading row of the node, after its number. From the secure-messaging blueprint.
block_extension Block.defTitle (label title : String) where
  data := ToJson.toJson (label, title)
  traverse _ _ _ := pure none
  toTeX := none
  toHtml :=
    open Verso.Output.Html in
    some <| fun _ _ _ data _ => do
      let .ok (label, title) := FromJson.fromJson? (α := String × String) data
        | reportError s!"Error deserializing defTitle data: {data}"; pure .empty
      pure {{<span class="bp-heading-title-marker" data-label={{label}} data-title={{title}}></span>}}

/-- Arguments of `defTitle`: the label of a node and its name. -/
structure DefTitleConfig where
  label : String
  title : String

section
variable [Monad m] [MonadInfoTree m] [MonadLiftT CoreM m] [MonadEnv m] [MonadError m]

instance : FromArgs DefTitleConfig m :=
  ⟨DefTitleConfig.mk <$> .positional `label .string <*> .positional `title .string⟩

end

/-- `:::defTitle "label" "Name"` shows the name next to the number of the node with that label. -/
@[directive]
def defTitle : DirectiveExpanderOf DefTitleConfig
  | cfg, _ => ``(Verso.Doc.Block.other (Block.defTitle $(quote cfg.label) $(quote cfg.title)) #[])

end SpqrBlueprint
