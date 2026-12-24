#!/usr/bin/env python3
"""Build one self-contained HTML page from the Blueprint chapters.

The page has no external files and no JavaScript, so it can be shared as a single file or
pasted into a claude.ai artifact. It reads:

* the chapter sources `SpqrBlueprint/Chapters/*.lean`, in the order of `Overview.lean`;
* the diagrams `diagrams/*.svg` (run `diagrams/render.sh` first);
* the Lean statements, from the SPQR package in `.lake/packages/Spqr`.

Usage: scripts/single_page.py [output.html]
"""

import html
import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
# The SPQR checkout that Lake fetched, at the commit pinned in `lakefile.lean`.
SPQR = ROOT / ".lake" / "packages" / "Spqr"
OUT = Path(sys.argv[1]) if len(sys.argv) > 1 else ROOT / "_out" / "spqr-state-properties.html"

KIND_TITLE = {"definition": "Definition", "theorem": "Theorem", "lemma_": "Lemma",
              "proposition": "Proposition", "corollary": "Corollary"}

STATUS_NOTE = (
    "Snapshot of 2026-12-22, against the SPQR code at <code>dd8e6b9</code> and the Lean proofs "
    "at <code>42bcd44</code> on <code>main</code>. The theorems of chapters 3 to 7 are on "
    "<code>main</code> (#574, #663, #753, #755, #781, #816, #830, #831, #844, #846, #847). "
    "All theorems listed here are "
    "proved, with no <code>sorry</code>.")


def chapter_order():
    text = (ROOT / "SpqrBlueprint" / "Overview.lean").read_text()
    return re.findall(r"\{include 0 SpqrBlueprint\.Chapters\.(\w+)\}", text)


def list_items(lines):
    """The items of a list, from its source lines. Each item starts with "* "."""
    items = []
    for ln in lines:
        if ln.startswith("* "):
            items.append(ln[2:])
        else:
            items[-1] += " " + ln.strip()
    return items


def parse_chapter(name):
    """Split a chapter into its title and a list of blocks."""
    text = (ROOT / "SpqrBlueprint" / "Chapters" / f"{name}.lean").read_text()
    head, body = text.split("=>\n", 1)
    title = re.search(r'#doc \(Manual\) "([^"]*)"', head).group(1)
    meta = re.match(r"%%%\n(.*?)\n%%%\n", body, re.S)
    if meta:
        tag = re.search(r'tag := "([^"]*)"', meta.group(1))
        if tag:
            TAGS[tag.group(1)] = name
        body = body[meta.end():]
    blocks, lines, i = [], body.split("\n"), 0
    while i < len(lines):
        line = lines[i]
        if not line.strip():
            i += 1
            continue
        if line.strip() == ":::leanSources":
            # The Lean source text for the site's pills. This page reads SPQR itself.
            i += 1
            while lines[i].strip() != ":::":
                i += 1
            i += 1
            continue
        m = re.match(r'(:{3,})(\w+) "([^"]*)"(.*)$', line)
        if m:
            fence, kind, arg, opts = m.groups()
            j = i + 1
            while lines[j].strip() != fence:
                j += 1
            inner = "\n".join(lines[i + 1:j]).strip()
            lean = re.search(r'\(lean := "([^"]*)"\)', opts)
            width = re.search(r'\(width := "([^"]*)"\)', opts)
            label = re.search(r'\(label := "([^"]*)"\)', opts)
            caption = re.search(r'\(caption := "([^"]*)"\)', opts)
            wide = "(wide := true)" in opts
            uses = re.search(r'\(uses := "([^"]*)"\)', opts)
            blocks.append({"type": kind, "arg": arg, "body": inner, "opts": opts,
                           "lean": lean.group(1) if lean else None,
                           "uses": [u.strip() for u in uses.group(1).split(",")] if uses else [],
                           "width": width.group(1) if width else None,
                           "label": label.group(1) if label else None,
                           "caption": caption.group(1) if caption else None,
                           "wide": wide})
            i = j + 1
            continue
        j = i
        while j < len(lines) and lines[j].strip() and not lines[j].startswith(":::"):
            j += 1
        chunk = lines[i:j]
        if chunk[0].startswith("* "):
            blocks.append({"type": "list", "items": list_items(chunk)})
        else:
            blocks.append({"type": "para", "text": " ".join(ln.strip() for ln in chunk)})
        i = j
    return title, blocks


def math(src):
    src = src.replace(r"\_", "\x08")  # an escaped underscore is not a subscript
    src = re.sub(r"\\mathit\{([^}]*)\}", r"\1", src)
    src = src.replace(r"\mathbb{N}", "ℕ").replace(r"\delta", "δ").replace(r"\rho", "ρ")
    src = src.replace(r"\dots", "…").replace(r"\ldots", "…").replace(r"\neq", "≠").replace(r"\in ", "∈ ")
    src = src.replace(r"\le ", "≤ ").replace(r"\ge ", "≥ ").replace(r"\sigma", "σ")
    src = src.replace(r"\mapsto", "↦").replace(r"\lfloor ", "⌊").replace(r" \rfloor", "⌋")
    src = src.replace(r"\Rightarrow", "⇒").replace(r"\to", "→")
    src = src.replace("\\allowbreak ", " ")
    src = src.replace(r"\subseteq", "⊆").replace(r"\{", "{").replace(r"\}", "}")
    src = re.sub(r"\\overline\{([^}]*)\}", "\x06\\1\x07", src)
    src = re.sub(r"\\mathtt\{([^}]*)\}", lambda m: "\x04" + m.group(1).replace("\\ ", " ") + "\x05", src)
    src = re.sub(r"\^\{([^}]*)\}", "\x02\\1\x03", src)
    src = re.sub(r"_\{([^}]*)\}", "\x00\\1\x01", src)
    out = re.sub(r"_(\w)", "\x00\\1\x01", src)
    out = (html.escape(out).replace("\x00", "<sub>").replace("\x01", "</sub>")
           .replace("\x02", "<sup>").replace("\x03", "</sup>")
           .replace("\x04", "<code>").replace("\x05", "</code>")
           .replace("\x06", '<span class="bar">').replace("\x07", "</span>")
           .replace("\x08", "_"))
    return f'<span class="math">{out}</span>'


def display_math(src):
    """Display math. A `cases` environment becomes a table with a brace."""
    m = re.fullmatch(r"\s*(.*?)\\begin\{cases\}(.*)\\end\{cases\}\s*", src, re.S)
    if not m:
        return f'<div class="dmath">{math(src)}</div>'
    rows = []
    for row in re.split(r"\\\\", m.group(2)):
        cells = [c.strip() for c in row.split("&")]
        tds = "".join(
            f"<td>{inline_text(c)}</td>" for c in cells)
        rows.append(f"<tr>{tds}</tr>")
    return (f'<div class="dmath">{math(m.group(1))}<span class="brace">{{</span>'
            f'<table class="cases">{"".join(rows)}</table></div>')


def inline_text(src):
    """A cell of `cases`: math with `\\text{...}` parts as plain text."""
    out, pos = [], 0
    for m in re.finditer(r"\\text\{([^}]*)\}", src):
        if src[pos:m.start()].strip():
            out.append(math(src[pos:m.start()].strip()))
        out.append(html.escape(m.group(1)))
        pos = m.end()
    if src[pos:].strip():
        out.append(math(src[pos:].strip()))
    return " ".join(out)


def table(lines, nodes):
    """A `:::table +header` block: each row is a "*" line followed by "  * cell" lines."""
    rows = []
    for ln in lines[1:]:
        if ln.strip() == ":::":
            break
        if ln.strip() == "*":
            rows.append([])
        elif ln.strip().startswith("*"):
            rows[-1].append(ln.strip()[1:].strip())
    head = "".join(f"<th>{inline(c, nodes)}</th>" for c in rows[0])
    body = "".join("<tr>" + "".join(f"<td>{inline(c, nodes)}</td>" for c in r) + "</tr>"
                   for r in rows[1:])
    return f'<table class="states"><thead><tr>{head}</tr></thead><tbody>{body}</tbody></table>'


def paragraphs(text, nodes):
    """The HTML of a node body: paragraphs and lists, separated by blank lines."""
    out = []
    for chunk in re.split(r"\n\s*\n", text.strip()):
        lines = chunk.split("\n")
        if lines[0].startswith(":::table"):
            out.append(table(lines, nodes))
        elif lines[0].startswith("* "):
            items = "".join(f"<li>{inline(it, nodes)}</li>" for it in list_items(lines))
            out.append(f"<ul>{items}</ul>")
        else:
            out.append(f'<p>{inline(" ".join(ln.strip() for ln in lines), nodes)}</p>')
    return "".join(out)


def inline(text, nodes):
    out, pos = [], 0
    pattern = re.compile(r'\[(?P<ltext>[^\]]*)\]\((?P<url>https?://[^)\s]*)\)|\$\$`(?P<dmath>[^`]*)`'
                         r'|\$`(?P<math>[^`]*)`'
                         r'|`(?P<code>[^`]*)`'
                         r'|\{(?:uses|bpref) "(?P<node>[^"]*)"\}\[(?P<ntext>[^\]]*)\]'
                         r'|\{figRef "(?P<fig>[^"]*)"\}\[\]'
                         r'|\{ref "(?P<tag>[^"]*)"\}\[(?P<rtext>[^\]]*)\]|\*(?P<em>[^*`$\s][^*`$]*)\*')
    for m in pattern.finditer(text):
        out.append(html.escape(text[pos:m.start()]))
        g = m.groupdict()
        if g["url"] is not None:
            out.append(f'<a href="{html.escape(g["url"])}">{inline(g["ltext"], nodes)}</a>')
        elif g["dmath"] is not None:
            out.append(display_math(g["dmath"]))
        elif g["math"] is not None:
            out.append(math(g["math"]))
        elif g["code"] is not None:
            out.append(f"<code>{html.escape(g['code'])}</code>")
        elif g["fig"] is not None:
            out.append(f'<a href="#{g["fig"]}">Figure {FIGURES[g["fig"]]}</a>')
        elif g["tag"] is not None:
            out.append(f'<a href="#{TAGS[g["tag"]]}">{inline(g["rtext"], nodes)}</a>')
        elif g["em"] is not None:
            out.append(f"<strong>{inline(g['em'], nodes)}</strong>")
        else:
            label = g["node"]
            node = nodes.get(label)
            ref = inline(g["ntext"], nodes) if g["ntext"] else html.escape(node["ref"] if node else label)
            out.append(f'<a href="#{label}">{ref}</a>')
        pos = m.end()
    out.append(html.escape(text[pos:]))
    return "".join(out)


LEAN_FILES = None
FIGURES = {}  # figure label -> number, for example "1.1"
TAGS = {}  # chapter tag -> chapter name, for `{ref "tag"}[text]`

# A click on a figure shows its diagram bigger, over the whole page. A click or Escape closes it.
# A copy of the script in `Block.figure` in `SpqrBlueprint/Diagram.lean`.
ZOOM_JS = """
document.addEventListener("click", (e) => {
  const open = document.getElementById("figure-zoom");
  if (open) {
    open.remove();
    return;
  }
  if (e.target.closest("a")) return;
  const svg = e.target.closest("figure svg");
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
"""


def lean_source(full_name):
    """Return the statement of a declaration, read from the SPQR sources."""
    global LEAN_FILES
    if LEAN_FILES is None:
        LEAN_FILES = [p for d in ("Spqr", "SrcTranslated") for p in (SPQR / d).rglob("*.lean")]
    decl = re.compile(r"^(?:noncomputable )?(theorem|def|abbrev|inductive|structure) ([\w.']+)(?=[\s:({\[]|$)")
    for path in LEAN_FILES:
        lines = path.read_text().split("\n")
        # The full name of a declaration is the open namespaces, then its name.
        namespaces = []
        for k, line in enumerate(lines):
            if m := re.match(r"^namespace ([\w.]+)\s*$", line):
                namespaces.append(m.group(1))
            elif (m := re.match(r"^end ([\w.]+)\s*$", line)) and namespaces[-1:] == [m.group(1)]:
                namespaces.pop()
            if not (m := decl.match(line)) or ".".join(namespaces + [m.group(2)]) != full_name:
                continue
            kind = m.group(1)
            # The body of a function that Aeneas translated is long and not helpful: show
            # its signature only.
            translated = kind == "def" and path.is_relative_to(SPQR / "SrcTranslated")
            out = []
            for ln in lines[k:]:
                if kind == "theorem" and ":= by" in ln:
                    out.append(ln.split(":= by")[0].rstrip() + " := …")
                    break
                if translated and ":=" in ln:
                    out.append(ln.split(":=")[0].rstrip() + " := …")
                    break
                if kind != "theorem" and not ln.strip():
                    break
                out.append(ln)
            rel = path.relative_to(SPQR)
            return "\n".join(out), str(rel)
    raise SystemExit(f"declaration not found: {full_name}")


def svg(name):
    return (ROOT / "diagrams" / name).read_text()


def dependency_graph(chapters, nodes):
    lines = ['digraph deps {',
             '  graph [rankdir=TB, bgcolor="transparent", nodesep=0.3, ranksep=0.4];',
             '  node [fontname="Helvetica", fontsize=11, style="filled", fillcolor="#1e6b3a",',
             '        fontcolor="white", color="#27a35a", penwidth=2];',
             '  edge [color="#666666", arrowsize=0.7];']
    for label, node in nodes.items():
        shape = "box" if node["kind"] == "definition" else "ellipse"
        lines.append(f'  "{label}" [shape={shape}, URL="#{label}", target="_self", '
                     f'tooltip="{node["ref"]}"];')
    for label, node in nodes.items():
        for used in node["uses"]:
            style = "dashed" if nodes[used]["kind"] == "definition" else "solid"
            lines.append(f'  "{used}" -> "{label}" [style={style}];')
    lines.append("}")
    out = subprocess.run(["dot", "-Tsvg"], input="\n".join(lines), capture_output=True,
                         text=True, check=True).stdout
    out = out[out.index("<svg"):]
    return re.sub(r' width="[0-9.]+pt" height="[0-9.]+pt"',
                  ' style="max-width:100%;height:auto"', out, count=1)


def main():
    chapters = [(name, *parse_chapter(name)) for name in chapter_order()]

    # First pass: number the nodes and record their dependencies.
    nodes = {}
    for n, (_, _, blocks) in enumerate(chapters, 1):
        k = 0
        for b in blocks:
            if b["type"] in KIND_TITLE:
                k += 1
                nodes[b["arg"]] = {"kind": b["type"], "ref": f'{KIND_TITLE[b["type"]]} {n}.{k}',
                                   "uses": b["uses"] + re.findall(r'\{uses "([^"]*)"\}', b["body"])}

    # The names of the nodes, from `:::defTitle "label" "Name"`.
    titles = {b["arg"]: re.match(r'\s*"([^"]*)"', b["opts"]).group(1)
              for _, _, blocks in chapters for b in blocks if b["type"] == "defTitle"}

    # Number the labeled figures in each chapter.
    for n, (_, _, blocks) in enumerate(chapters, 1):
        k = 0
        for b in blocks:
            if b["type"] == "svgDiagram" and b["label"]:
                k += 1
                FIGURES[b["label"]] = f"{n}.{k}"

    toc, body = [], []
    for n, (name, title, blocks) in enumerate(chapters, 1):
        toc.append(f'<li><a href="#{name}">{n}. {html.escape(title)}</a></li>')
        body.append(f'<section id="{name}"><h2>{n}. {html.escape(title)}</h2>')
        for b in blocks:
            t = b["type"]
            if t == "para":
                body.append(f"<p>{inline(b['text'], nodes)}</p>")
            elif t == "list":
                items = "".join(f"<li>{inline(it, nodes)}</li>" for it in b["items"])
                body.append(f"<ul>{items}</ul>")
            elif t == "svgDiagram":
                width = b["width"] or "100%"
                fid = f' id="{b["label"]}"' if b["label"] else ""
                cap = ""
                if b["caption"]:
                    num = f'Figure {FIGURES[b["label"]]}.' if b["label"] else "Figure."
                    cap = f'<figcaption><strong>{num}</strong> {html.escape(b["caption"])}</figcaption>'
                style = "" if b["wide"] else f' style="max-width:{width}"'
                cls = ' class="wide"' if b["wide"] else ""
                body.append(f'<figure{fid}{cls}{style}>{svg(b["arg"])}{cap}</figure>')
            elif t in KIND_TITLE:
                node = nodes[b["arg"]]
                sources = [lean_source(n.strip()) for n in b["lean"].split(",")]
                code = "\n\n".join(c for c, _ in sources)
                path = ", ".join(dict.fromkeys(p for _, p in sources))
                used_by = [lbl for lbl, nd in nodes.items() if b["arg"] in nd["uses"]]
                meta = ""
                if used_by:
                    links = ", ".join(f'<a href="#{u}">{nodes[u]["ref"]}</a>' for u in used_by)
                    meta = f'<div class="meta">Used by {links}.</div>'
                body.append(
                    f'<div class="node {t}{" main" if b["arg"] in ("main_theorem", "seeded_theorem") else ""}" id="{b["arg"]}">'
                    f'<div class="node-head"><span class="kind">{node["ref"]}</span>'
                    f'{"<span class=name>" + html.escape(titles[b["arg"]]) + "</span>" if b["arg"] in titles else ""}'
                    f'<span class="proved">{"formalized" if t == "definition" else "proved"}</span></div>'
                    f'{paragraphs(b["body"], nodes)}'
                    f'<details><summary>Lean: <code>{html.escape(b["lean"])}</code>'
                    f' <span class="path">{html.escape(path)}</span></summary>'
                    f'<pre>{html.escape(code)}</pre></details>{meta}</div>')
        body.append("</section>")

    graph = dependency_graph(chapters, nodes)
    toc.append('<li><a href="#graph">Dependency graph</a></li>')
    body.append('<section id="graph"><h2>Dependency graph</h2>'
                '<p>Boxes are definitions and ellipses are theorems. An arrow goes from a node '
                'to the nodes that use it. Click a node to go to it.</p>'
                f'<figure style="max-width:48em">{graph}</figure></section>')

    page = f"""<!DOCTYPE html>
<html lang="en"><head><meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>SPQR state properties</title>
<style>
body {{ font-family: "Helvetica Neue", "Segoe UI", Roboto, Arial, sans-serif;
  color: #1d1d1f; line-height: 1.55; margin: 0; background: #fff; }}
main {{ max-width: 62em; margin: 0 auto; padding: 1.5em 1.2em 4em; }}
h1 {{ font-size: 1.9em; margin-bottom: .2em; }}
h2 {{ font-size: 1.45em; margin-top: 2.2em; border-bottom: 1px solid #e3e3e3;
  padding-bottom: .2em; }}
code, pre {{ font-family: "JetBrains Mono", Menlo, Consolas, monospace; font-size: .88em; }}
code {{ background: #f3f3f3; padding: .05em .3em; border-radius: 3px; }}
pre {{ background: #f7f7f7; border: 1px solid #e5e5e5; border-radius: 6px; padding: .8em;
  overflow-x: auto; white-space: pre; line-height: 1.4; }}
.math {{ font-family: "Times New Roman", Times, serif; font-style: italic; font-size: 1.08em; }}
.dmath {{ display: flex; align-items: center; justify-content: center; margin: .5em 0; }}
.dmath .brace {{ font-size: 3.2em; font-weight: 200; line-height: 1; margin: 0 .1em; }}
.cases td {{ padding: 0 .6em 0 0; }}
.note {{ color: #555; font-size: .92em; background: #f6f8fa; border-left: 3px solid #9fb3d1;
  padding: .6em .9em; }}
nav ol {{ list-style: none; padding-left: .4em; }}
figure {{ margin: 1.4em auto; }}
figure svg {{ display: block; width: 100%; height: auto; cursor: zoom-in; }}
figure.wide {{ width: min(calc(100vw - 2rem), 80rem); position: relative; left: 50%;
               transform: translateX(-50%); }}
figcaption {{ margin-top: 0.5em; text-align: center; font-size: 0.95em; }}
.node {{ border: 1px solid #d9d9d9; border-radius: 8px; padding: .5em 1em .7em;
  margin: 1em 0; background: #fcfcfc; }}
.node.definition {{ border-left: 4px solid #40577a; }}
.node.theorem, .node.lemma_ {{ border-left: 4px solid #1e6b3a; }}
.math .bar {{ text-decoration: overline; }}
.node.main {{ border: 2px solid #1e6b3a; border-left-width: 8px; background: #f1f8f2; }}
.node-head {{ display: flex; justify-content: space-between; align-items: baseline; }}
.kind {{ font-weight: 600; }}
.node-head .name {{ font-weight: 600; margin-left: .6em; margin-right: auto; }}
.proved {{ font-size: .78em; color: #1e6b3a; background: #e3f4e8; border-radius: 10px;
  padding: .1em .6em; }}
.node p {{ margin: .4em 0; }}
details summary {{ cursor: pointer; font-size: .9em; color: #333; }}
.path {{ color: #777; font-size: .85em; margin-left: .4em; }}
.meta {{ font-size: .85em; color: #666; margin-top: .3em; }}
a {{ color: #1f5fa8; }}
</style></head>
<body><main>
<h1>SPQR state properties</h1>
<p class="note">{STATUS_NOTE}</p>
<p>SPQR, the Sparse Post-Quantum Ratchet, is Signal's Rust implementation of
<a href="https://signal.org/docs/specifications/mlkembraid/mlkembraid.pdf">ML-KEM Braid</a> (R. Schmidt, Rev. 1, last updated 2025-09-26). ML-KEM Braid gives two parties a sequence of
shared keys, built on ML-KEM, a post-quantum key encapsulation mechanism. A higher-level
protocol, such as the Double Ratchet of secure messaging, can use these keys (§1). Section
numbers on this page refer to the ML-KEM Braid spec.</p>
<p>The <a href="https://beneficial-ai-foundation.github.io/secure-messaging/">secure-messaging
blueprint</a> formalizes the spec and the primitives that it uses in Lean. This page links to
the secure-messaging blueprint for background definitions. The secure-messaging blueprint also
proves correctness and security bounds for its own Lean models of ML-KEM Braid and of SPQR, on its pages
<a href="https://beneficial-ai-foundation.github.io/secure-messaging/Sparse-Continuous-Key-Agreement/ML-KEM-Braid/">ML-KEM Braid</a>
and <a href="https://beneficial-ai-foundation.github.io/secure-messaging/Sparse-Continuous-Key-Agreement/SPQR/">SPQR</a>.
This page proves no security property. The
<a href="https://beneficial-ai-foundation.github.io/spqr-sm-bridge/">SpqrBridge blueprint</a> transfers the
correctness bound for the SPQR model of secure-messaging to the Lean translation of the code.
It does not yet transfer the security bounds.</p>
<p>This page illustrates properties of the SPQR state machine that are proved in Lean against
the Rust code. The Lean statements are about a Lean translation of the Rust code, which the
tool Aeneas makes. Aeneas reads the code with small patches applied. Each patch claims the same
behavior, and a review checks this claim, not a proof. The translation also checks each epoch
addition for overflow. Therefore, the results carry over to the Rust code only if it is built with
overflow checks, or if no epoch overflows.</p>
<p>The verification project names each place where the code departs from the spec, for
example <code>future-epoch-error</code>. For each one, the project decided which side the
properties follow. These decisions are provisional until Signal rules on them. This page shows
<code>future-epoch-error</code>, <code>ct1ack-accepted</code> and <code>late-ek-chunk</code>,
because the theorems here cover them.</p>
<p>The first chapter introduces the state machine, and the second
lists the departures. Chapters 3 to 6 each show a property in a picture and list the Lean
statements. Chapter 7 has no picture. Open "Lean" under
a statement to see it. The fifth chapter is about how a message is written as bytes and read
back. The sixth chapter shows that, with primitives that agree with the code, every finite
sequence of successful calls of the code from <code>init_a</code> or <code>init_b</code> is a run
of a Lean model of the state machine of §2.5 and §2.6. This model follows the code at three of the
departures. On the states that the code reaches, the last chapter shows the other direction for
single steps, under conditions that it states: where the model takes a step, the code succeeds, and where the
model rejects a message, the code returns an error.</p>
<nav><ol>{"".join(toc)}</ol></nav>
{"".join(body)}
</main>
<script>{ZOOM_JS}</script>
</body></html>
"""
    OUT.parent.mkdir(parents=True, exist_ok=True)
    OUT.write_text(page)
    print(f"wrote {OUT} ({len(page) // 1024} KB)")


if __name__ == "__main__":
    main()
