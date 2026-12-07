import McpProbeClassifier.TypeLemmas
import McpProbeClassifier.Triple.src.client.probeClassifier.Triples.Defs
import McpProbeClassifier.Spec.src.client.probeClassifier.parseRequested

namespace McpProbeClassifier.src.client.probeClassifier
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

section
variable {hlc : HasLC} {GF : BundledGFunctors} [InductiveLangGS hlc GF]
local bi (IProp GF)

theorem UnknownNoForeign.not_foreign :
    ∀ {model : Unknown}, Intent.UnknownNoForeign model → model.isForeign = false
  | .foreign _, hNoForeign => False.elim hNoForeign
  | .undefined, _ | .null, _ | .bool _, _ | .number _, _ | .string _, _ | .array _, _ | .object _, _ => rfl

theorem UnknownNoForeign.entries_lookup :
    ∀ {entries : List (List UInt16 × Unknown)} {key : List UInt16} {found : Unknown},
      Intent.UnknownNoForeignEntries entries → entries.lookup key = some found → Intent.UnknownNoForeign found
  | [], _, _, _, hLookup => by simp at hLookup
  | (_, entryVal) :: restEntries, key, found, ⟨hHead, hTail⟩, hLookup => by
    simp only [List.lookup] at hLookup
    split at hLookup
    · simp only [Option.some.injEq] at hLookup
      subst hLookup
      exact hHead
    · exact UnknownNoForeign.entries_lookup hTail hLookup

theorem UnknownNoForeign.get {model : Unknown} {key : List UInt16}
    (hNoForeign : Intent.UnknownNoForeign model) :
    Intent.UnknownNoForeign (model.get key) := by
  cases model with
  | object entries =>
    simp only [Unknown.get]
    cases hLookup : entries.lookup key with
    | none => trivial
    | some found =>
      exact UnknownNoForeign.entries_lookup hNoForeign hLookup
  | _ => trivial

theorem UnknownNoForeign.list_mem :
    ∀ {elements : List Unknown} {elem : Unknown},
      Intent.UnknownNoForeignList elements → elem ∈ elements → Intent.UnknownNoForeign elem
  | [], _, _, hMem => by simp at hMem
  | head :: tail, elem, ⟨hHead, hTail⟩, hMem => by
    simp only [List.mem_cons] at hMem
    rcases hMem with rfl | hInTail
    · exact hHead
    · exact UnknownNoForeign.list_mem hTail hInTail

theorem parseRequested.wp_proof :
    parseRequested.spec (GF := GF) := by
  intro data dataModel
  iintro %post ⟨#Hdata, ⟨%hNoForeign, %hNotArray⟩⟩ Hpost
  cases dataModel with
  | foreign _ => exact False.elim hNoForeign
  | array _ => simp [Unknown.isArray] at hNotArray
  | «undefined» =>
    iunfold unknownAt at Hdata
    icases Hdata with %rfl
    wp_rec
    wp_pures
    imodintro
    iapply Hpost
    ileft
    iexists none
    isplitr
    · ipureintro
      rfl
    isplitr
    · iunfold unknownAt
      ipureintro
      rfl
    ipureintro
    trivial
  | «null» =>
    iunfold unknownAt at Hdata
    icases Hdata with %rfl
    wp_rec
    wp_pures
    imodintro
    iapply Hpost
    ileft
    iexists none
    isplitr
    · ipureintro
      rfl
    isplitr
    · iunfold unknownAt
      ipureintro
      rfl
    ipureintro
    trivial
  | bool flag =>
    iunfold unknownAt at Hdata
    icases Hdata with %rfl
    wp_rec
    wp_pures
    imodintro
    iapply Hpost
    ileft
    iexists none
    isplitr
    · ipureintro
      rfl
    isplitr
    · iunfold unknownAt
      ipureintro
      rfl
    ipureintro
    trivial
  | number num =>
    iunfold unknownAt at Hdata
    icases Hdata with %rfl
    wp_rec
    wp_pures
    imodintro
    iapply Hpost
    ileft
    iexists none
    isplitr
    · ipureintro
      rfl
    isplitr
    · iunfold unknownAt
      ipureintro
      rfl
    ipureintro
    trivial
  | string text =>
    iunfold unknownAt at Hdata
    icases Hdata with %rfl
    wp_rec
    wp_pures
    imodintro
    iapply Hpost
    ileft
    iexists none
    isplitr
    · ipureintro
      rfl
    isplitr
    · iunfold unknownAt
      ipureintro
      rfl
    ipureintro
    trivial
  | object entries =>
    ihave #HdataCopy := Hdata
    iunfold unknownAt at HdataCopy
    icases HdataCopy with ⟨%cell, %values, ⟨%rfl, %hKeys⟩, -, -⟩
    wp_rec
    wp_pures
    wp_apply wp_checkReference_loc $$ [] with -
    · itrivial
    wp_pures
    wp_apply (wp_unknownGet (v := il_val(#(.loc cell))) (es := entries)
        (k := [0x72, 0x65, 0x71, 0x75, 0x65, 0x73, 0x74, 0x65, 0x64])
        (by right; decide)) $$ [Hdata] with %reqVal ⟨#HdataOut, #Hreq⟩
    · iexact Hdata
    wp_pures
    have hReqNoForeign : Intent.UnknownNoForeign
        ((Unknown.object entries).get [0x72, 0x65, 0x71, 0x75, 0x65, 0x73, 0x74, 0x65, 0x64]) :=
      UnknownNoForeign.get hNoForeign
    cases hReq : (Unknown.object entries).get [0x72, 0x65, 0x71, 0x75, 0x65, 0x73, 0x74, 0x65, 0x64] with
    | foreign _ =>
      rw [hReq] at hReqNoForeign
      exact False.elim hReqNoForeign
    | «undefined» =>
      iunfold unknownAt at Hreq
      icases Hreq with %rfl
      wp_pures
      imodintro
      iapply Hpost
      ileft
      iexists none
      isplitr
      · ipureintro
        rfl
      iframe HdataOut
    | «null» =>
      iunfold unknownAt at Hreq
      icases Hreq with %rfl
      wp_pures
      imodintro
      iapply Hpost
      ileft
      iexists none
      isplitr
      · ipureintro
        rfl
      iframe HdataOut
    | bool flag =>
      iunfold unknownAt at Hreq
      icases Hreq with %rfl
      wp_pures
      imodintro
      iapply Hpost
      ileft
      iexists none
      isplitr
      · ipureintro
        rfl
      iframe HdataOut
    | number num =>
      iunfold unknownAt at Hreq
      icases Hreq with %rfl
      wp_pures
      imodintro
      iapply Hpost
      ileft
      iexists none
      isplitr
      · ipureintro
        rfl
      iframe HdataOut
    | string reqStr =>
      iunfold unknownAt at Hreq
      icases Hreq with %rfl
      wp_pures
      imodintro
      iapply Hpost
      ileft
      iexists some reqStr
      isplitr
      · ipureintro
        rfl
      iframe HdataOut
    | array elems =>
      iunfold unknownAt at Hreq
      icases Hreq with ⟨%arrCell, %arrVals, %rfl, -, -⟩
      wp_pures
      imodintro
      iapply Hpost
      ileft
      iexists none
      isplitr
      · ipureintro
        rfl
      iframe HdataOut
    | object subEntries =>
      iunfold unknownAt at Hreq
      icases Hreq with ⟨%subCell, %subVals, ⟨%rfl, -⟩, -, -⟩
      wp_pures
      imodintro
      iapply Hpost
      ileft
      iexists none
      isplitr
      · ipureintro
        rfl
      iframe HdataOut

end

end McpProbeClassifier.src.client.probeClassifier
