import VersoManual
import VersoBlueprint.PreviewManifest
import SpqrBlueprint.Overview
import SpqrBlueprint.Style

open Verso Doc
open Verso.Genre Manual

/-- The default configuration plus the CSS and JavaScript of `SpqrBlueprint.Style`. -/
def spqrConfig : RenderConfig :=
  let cfg : RenderConfig := {}
  let htmlConfig := cfg.toHtmlConfig
  { cfg with
    toHtmlConfig :=
      { htmlConfig with
        toHtmlAssets := htmlConfig.toHtmlAssets.combine
          { extraCss := [SpqrBlueprint.styleCss], extraJs := [SpqrBlueprint.styleJs] } } }

def main (args : List String) : IO UInt32 :=
  Informal.PreviewManifest.blueprintMainWithPreviewData
    (%doc SpqrBlueprint.Overview)
    args
    (extensionImpls := by exact extension_impls%)
    (config := spqrConfig)
