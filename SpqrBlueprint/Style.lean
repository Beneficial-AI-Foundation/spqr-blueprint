/-!
# Site style

CSS and JavaScript added to every page. The collapsible table of contents, the upright theorem
statements and the look of the "Lean" pill come from the secure-messaging blueprint (`SecureMessagingDocs/Visuals/Style.lean`
in Beneficial-AI-Foundation/secure-messaging).
-/

namespace SpqrBlueprint

/-- Wider text column, the green frame of the main theorem, upright theorem statements, the
collapsible table of contents and the "Lean" pill. -/
def styleCss : String := r#"
:root { --verso-content-max-width: 60rem; }

/* The node `main_theorem` of chapter 6. */
[id="--informal-preview-main_theorem--statement"] {
  border: 2px solid #1e6b3a !important;
  border-left-width: 8px !important;
  background: #f1f8f2 !important;
}

/* Theorem statements upright and without a left bar, as definitions, as in the
   secure-messaging blueprint. */
.bp_kind_theorem_content,
div.theorem_thmcontent,
html[data-bp-style="blueprint"] .bp_kind_theorem_content,
html[data-bp-style="blueprint"] div.theorem_thmcontent,
html[data-bp-style="modern"] .bp_kind_theorem_content,
html[data-bp-style="modern"] .bp_wrapper div.theorem_thmcontent,
html[data-bp-style="bold"] .bp_kind_theorem_content,
html[data-bp-style="bold"] .bp_wrapper div.theorem_thmcontent {
  border-left: 0 !important;
  padding-left: 0 !important;
  font-style: normal !important;
}

/* The name of a node, after its number (`defTitle`). From the secure-messaging blueprint. */
.bp_heading_title_row.bp_heading_title_row_statement {
  grid-template-columns: 11ch max-content max-content auto;
}
.bp-heading-title-marker { display: none; }
.bp-heading-display-title {
  font: inherit;
  font-style: normal;
  font-weight: inherit;
  color: inherit;
}

/* VersoBlueprint adds a style switcher. This file picks the look, so hide it. */
#bp-style-switcher { display: none !important; }

/* Collapsible table of contents on wide screens. `styleJs` toggles `html.toc-collapsed`.
   On narrow screens, Verso's own drawer stays in charge. */
.toc-toggle-btn {
  display: inline-flex;
  align-items: center;
  justify-content: center;
  width: 2rem;
  height: 2rem;
  padding: 0;
  border: 1px solid #d0d7de;
  border-radius: 6px;
  background: #f6f8fa;
  color: #556070;
  cursor: pointer;
  flex: none;
  appearance: none;
  -webkit-appearance: none;
  transition: background-color 0.15s, border-color 0.15s, color 0.15s;
}
.toc-toggle-btn:hover,
.toc-toggle-btn:focus-visible {
  background: #eef2f7;
  border-color: #9fb0cf;
  color: #1f2937;
}
.toc-toggle-btn:focus-visible {
  outline: 2px solid #2563eb;
  outline-offset: 2px;
}
.toc-toggle-btn svg {
  width: 1.05rem;
  height: 1.05rem;
}
.toc-toggle-btn .toc-toggle-arrow-show { display: none; }
html.toc-collapsed .toc-toggle-btn .toc-toggle-pane { fill-opacity: 0; }
html.toc-collapsed .toc-toggle-btn .toc-toggle-arrow-hide { display: none; }
html.toc-collapsed .toc-toggle-btn .toc-toggle-arrow-show { display: inline; }
@media screen and (min-width: 701px) {
  .header-logo-wrapper {
    display: flex;
    align-items: center;
    gap: 0.5rem;
    padding-left: 0.75rem;
  }
  html.toc-collapsed #toc,
  html.toc-collapsed .toc-resize-handle {
    display: none;
  }
  html.toc-collapsed .with-toc > main {
    margin-left: 0;
  }
  html.toc-collapsed .header-logo-wrapper {
    position: absolute;
    left: 0;
    top: 0;
    bottom: 0;
    z-index: 2;
    padding-right: 0.75rem;
  }
  html.toc-collapsed .header-title {
    box-sizing: border-box;
    /* At least 3.5rem, so that the title clears the toggle button. */
    padding-left: max(3.5rem, calc((100cqw - var(--verso-content-max-width)) / 2));
  }
}

/* The Lean code panel of a node, moved into the node by `styleJs`. Its own header is replaced
   by a "Lean" pill and the declaration names. */
/* VersoBlueprint styles the panel as a node, so the overrides need `!important`. */
.bp_code_panel_wrapper.lean-pill-panel,
.lean-pill-panel > details.bp_code_panel {
  margin: 0 !important;
  padding: 0 !important;
  border: none !important;
  border-radius: 0 !important;
  background: none !important;
  box-shadow: none !important;
}
.bp_code_panel_wrapper.lean-pill-panel {
  margin: 0.85rem 0 0.1rem !important;
}
.lean-pill-panel > details.bp_code_panel > summary {
  display: none;
}
.lean-pill-panel > details.bp_code_panel[open] > :not(summary) {
  margin-top: 0.45rem;
}
/* The panel shows the Lean code only: the node's text explains it. */
.lean-pill-panel .docstring {
  display: none;
}
.lean-anchor-head {
  display: flex;
  align-items: baseline;
  flex-wrap: wrap;
  gap: 0.65rem;
}
.lean-pill-btn {
  cursor: pointer;
  display: inline-block;
  margin: 0;
  padding: 0.12rem 0.55rem;
  font-size: 0.78rem;
  font-weight: 600;
  font-style: normal;
  font-family: inherit;
  line-height: inherit;
  color: #57606a;
  background: #f6f8fa;
  border: 1px solid #d0d7de;
  border-radius: 6px;
  user-select: none;
  appearance: none;
  -webkit-appearance: none;
}
.lean-pill-btn:hover,
.lean-pill-btn[aria-expanded="true"] {
  border-color: #9fb0cf;
  color: #1f2937;
}
.lean-pill-caption {
  font-size: 0.9rem;
  font-style: normal;
  line-height: 1.45;
  color: #57606a;
}
.lean-pill-caption a {
  color: inherit;
  text-decoration-color: rgba(85, 96, 112, 0.35);
  text-underline-offset: 0.15em;
}
.lean-pill-caption a:hover {
  color: #1f2937;
  text-decoration-color: currentColor;
}
"#

/-- Installs the table-of-contents toggle and turns each node's Lean code panel into a pill. -/
def styleJs : String := r#"
(function () {
  var TOC_COLLAPSED_KEY = "spqr-toc-collapsed";
  function readTocCollapsed() {
    try {
      return localStorage.getItem(TOC_COLLAPSED_KEY) === "1";
    } catch (_) {
      return false;
    }
  }
  if (readTocCollapsed()) {
    document.documentElement.classList.add("toc-collapsed");
  }
  function installTocToggle() {
    var toc = document.getElementById("toc");
    var header = document.querySelector("header");
    if (!toc || !header || header.querySelector(".toc-toggle-btn")) return;
    var host = header.querySelector(".header-logo-wrapper") || header;
    var btn = document.createElement("button");
    btn.type = "button";
    btn.className = "toc-toggle-btn";
    btn.setAttribute("aria-controls", "toc");
    btn.innerHTML =
      '<svg viewBox="0 0 16 16" aria-hidden="true" focusable="false" fill="none" ' +
      'stroke="currentColor" stroke-width="1.4" stroke-linecap="round" stroke-linejoin="round">' +
      '<path class="toc-toggle-pane" d="M3.5 2.5H6v11H3.5a2 2 0 0 1-2-2v-7a2 2 0 0 1 2-2z" ' +
      'fill="currentColor" fill-opacity="0.16" stroke="none"/>' +
      '<rect x="1.5" y="2.5" width="13" height="11" rx="2"/>' +
      '<line x1="6" y1="2.5" x2="6" y2="13.5"/>' +
      '<path class="toc-toggle-arrow-hide" d="M11.25 6l-2 2 2 2"/>' +
      '<path class="toc-toggle-arrow-show" d="M9.5 6l2 2-2 2"/></svg>';
    function syncTocButton(collapsed) {
      var label = collapsed ? "Show table of contents" : "Hide table of contents";
      btn.setAttribute("aria-expanded", collapsed ? "false" : "true");
      btn.setAttribute("aria-label", label);
      btn.title = label;
    }
    function setTocCollapsed(collapsed, persist) {
      document.documentElement.classList.toggle("toc-collapsed", collapsed);
      syncTocButton(collapsed);
      if (persist) {
        try {
          if (collapsed) {
            localStorage.setItem(TOC_COLLAPSED_KEY, "1");
          } else {
            localStorage.removeItem(TOC_COLLAPSED_KEY);
          }
        } catch (_) {}
      }
      window.dispatchEvent(new Event("resize"));
    }
    syncTocButton(document.documentElement.classList.contains("toc-collapsed"));
    btn.addEventListener("click", function () {
      setTocCollapsed(!document.documentElement.classList.contains("toc-collapsed"), true);
    });
    window.addEventListener("storage", function (event) {
      if (event.key === TOC_COLLAPSED_KEY) {
        setTocCollapsed(event.newValue === "1", false);
      }
    });
    host.insertBefore(btn, host.firstChild);
  }
  // A node's Lean panel follows the node. Move it into the node, below the statement, hide its header,
  // and put a "Lean" pill in front of the declaration names. Each name links to its source.
  function installLeanPills() {
    document.querySelectorAll(".bp_code_panel_wrapper:not(.lean-pill-panel)").forEach(function (wrap) {
      var details = wrap.querySelector(":scope > details.bp_code_panel");
      if (!details) return;
      wrap.classList.add("lean-pill-panel");
      var node = wrap.previousElementSibling;
      if (node && node.classList.contains("bp_wrapper")) {
        node.appendChild(wrap);
      }
      var head = document.createElement("div");
      head.className = "lean-anchor-head";
      var btn = document.createElement("button");
      btn.type = "button";
      btn.className = "lean-pill-btn";
      btn.textContent = "Lean";
      btn.setAttribute("aria-expanded", details.open ? "true" : "false");
      var caption = document.createElement("span");
      caption.className = "lean-pill-caption";
      details.querySelectorAll(".declaration[data-decl]").forEach(function (decl, i) {
        var full = decl.getAttribute("data-decl");
        var short = full.split(".").pop();
        var source = decl.querySelector("a.bp_external_decl_source_path");
        var item = document.createElement(source ? "a" : "span");
        if (source) item.href = source.href;
        item.title = full;
        var code = document.createElement("code");
        code.textContent = short;
        item.appendChild(code);
        if (i > 0) caption.appendChild(document.createTextNode(", "));
        caption.appendChild(item);
      });
      head.appendChild(btn);
      head.appendChild(caption);
      wrap.insertBefore(head, details);
      btn.addEventListener("click", function () {
        details.open = !details.open;
      });
      details.addEventListener("toggle", function () {
        btn.setAttribute("aria-expanded", details.open ? "true" : "false");
      });
    });
  }
  // Aeneas gives each extracted Rust item a docstring with only its Rust path, source file and
  // lines, name pattern and visibility. Remove these docstrings from the Lean panels and from
  // the hovers. Verso builds a hover when it opens, so a MutationObserver handles those.
  var AENEAS_META_LINE = new RegExp(
    "^(?:(?:Trait declaration: )?\\[.*\\]:?|Source: '.*', lines [0-9:-]+|" +
    "Name pattern: .*|Visibility: \\w+)$");
  function isAeneasMeta(doc) {
    var lines = doc.textContent.split("\n").map(function (l) { return l.trim(); })
      .filter(function (l) { return l !== ""; });
    return lines.length > 0 && lines.every(function (l) { return AENEAS_META_LINE.test(l); });
  }
  function stripAeneasDocs(root) {
    var docs = root.matches && root.matches(".docstring") ? [root] :
      Array.prototype.slice.call(root.querySelectorAll(".docstring"));
    docs.forEach(function (doc) {
      if (!isAeneasMeta(doc)) return;
      var prev = doc.previousElementSibling;
      if (prev && prev.classList.contains("sep")) prev.remove();
      doc.remove();
    });
  }
  function installHeadingTitles() {
    document.querySelectorAll(".bp-heading-title-marker").forEach(function (marker) {
      var label = marker.getAttribute("data-label");
      var title = marker.getAttribute("data-title");
      var wrapper = label && document.querySelector('.bp_wrapper[title="' + CSS.escape(label) + '"]');
      var row = wrapper && wrapper.querySelector(".bp_heading .bp_heading_title_row_statement");
      if (title && row && !row.querySelector(".bp-heading-display-title")) {
        var span = document.createElement("span");
        span.className = "bp-heading-display-title";
        span.textContent = title;
        row.appendChild(span);
      }
      marker.remove();
    });
  }
  function init() {
    installHeadingTitles();
    installTocToggle();
    installLeanPills();
    stripAeneasDocs(document.body);
    new MutationObserver(function (mutations) {
      mutations.forEach(function (m) {
        m.addedNodes.forEach(function (n) {
          if (n.nodeType === 1) stripAeneasDocs(n);
        });
      });
    }).observe(document.body, { childList: true, subtree: true });
  }
  if (document.readyState === "loading") {
    document.addEventListener("DOMContentLoaded", init);
  } else {
    init();
  }
})();
"#

end SpqrBlueprint
