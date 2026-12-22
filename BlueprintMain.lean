import VersoManual
import VersoBlueprint.PreviewManifest
import SpqrBlueprint.Overview

open Verso Doc
open Verso.Genre Manual

/-- Widens the text column from Verso's 47rem. Draws a green frame around the node
`main_theorem` of chapter 6. -/
def spqrCss : String := ":root { --verso-content-max-width: 60rem; }
[id=\"--informal-preview-main_theorem--statement\"] {
  border: 2px solid #1e6b3a !important; border-left-width: 8px !important;
  background: #f1f8f2 !important; }"

def spqrConfig : RenderConfig :=
  let cfg : RenderConfig := {}
  let htmlConfig := cfg.toHtmlConfig
  { cfg with
    toHtmlConfig :=
      { htmlConfig with
        toHtmlAssets := htmlConfig.toHtmlAssets.combine { extraCss := [spqrCss] } } }

def main (args : List String) : IO UInt32 :=
  Informal.PreviewManifest.blueprintMainWithPreviewData
    (%doc SpqrBlueprint.Overview)
    args
    (extensionImpls := by exact extension_impls%)
    (config := spqrConfig)
