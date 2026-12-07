import McpProbeClassifier.TypeLemmas
import McpProbeClassifier.Triple.src.client.probeClassifier.Triples.Defs
import McpProbeClassifier.Spec.src.client.probeClassifier.NOT_PROBE_RECOGNIZED

namespace McpProbeClassifier.src.client.probeClassifier
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

section
variable {hlc : HasLC} {GF : BundledGFunctors} [InductiveLangGS hlc GF]
local bi (IProp GF)

theorem NOT_PROBE_RECOGNIZED.wp_proof :
    NOT_PROBE_RECOGNIZED.spec (GF := GF) := by
  iintro %post _ Hpost
  wp_rec
  wp_alloc setLoc with Hcell
  have hWf : JsMap.Wf ([] : JsSet Int) := by simp [JsMap.Wf, JsMap.keys]
  have hMakeSet : ∀ location : Loc,
      (location ↦ some (il_val(injl(#()))) : IProp GF) ⊢
        setAt (GF := GF) location (DFrac.own 1) ([] : JsSet Int) := by
    intro location
    iintro Hloc
    unfold setAt mapAt arrayAt
    isplitl [Hloc]
    · iexists ([] : List Val)
      isplitl [Hloc]
      · isimp only [listVal]
        iexact Hloc
      · isimp only [bigSepL2]
        iempintro
    · ipureintro
      exact hWf
  ihave Hset := hMakeSet setLoc $$ Hcell
  wp_pures
  wp_apply wp_setAdd (k := (-32001 : Int)) $$ [Hset] with Hset
  · iexact Hset
  wp_pures
  wp_apply wp_setAdd (k := (-32020 : Int)) $$ [Hset] with Hset
  · iexact Hset
  wp_pures
  wp_apply wp_setAdd (k := (-32021 : Int)) $$ [Hset] with Hset
  · iexact Hset
  wp_pures
  imod mapAt_toPerm Perm.frozen $$ Hset with HsetFrozen
  imodintro
  iapply Hpost
  iframe HsetFrozen

end

end McpProbeClassifier.src.client.probeClassifier
