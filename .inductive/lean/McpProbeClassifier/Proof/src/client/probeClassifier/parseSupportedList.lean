import McpProbeClassifier.TypeLemmas
import McpProbeClassifier.Triple.src.client.probeClassifier.Triples.Defs
import McpProbeClassifier.Spec.src.client.probeClassifier.parseSupportedList
import McpProbeClassifier.Proof.src.client.probeClassifier.parseRequested

namespace McpProbeClassifier.src.client.probeClassifier
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

theorem Unknown.all_typeName_string_iff :
    ∀ {elements : List Unknown},
      Intent.UnknownNoForeignList elements →
      Iff (elements.all (fun elem => decide (elem.typeName = some "string")) = true)
        (∃ strings : List (List UInt16), elements = strings.map Unknown.string)
  | [], _ => Iff.intro (fun _ => ⟨[], rfl⟩) (fun _ => rfl)
  | head :: tail, ⟨hHead, hTail⟩ => by
    constructor
    · intro hAll
      simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hAll
      obtain ⟨hHeadStr, hTailAll⟩ := hAll
      cases head with
      | string strHead =>
        obtain ⟨strTail, hTailEq⟩ := (Unknown.all_typeName_string_iff hTail).1 hTailAll
        exact ⟨strHead :: strTail, by rw [hTailEq]; rfl⟩
      | _ => simp [Unknown.typeName] at hHeadStr
    · rintro ⟨strings, hEq⟩
      cases strings with
      | nil => simp at hEq
      | cons strHead strTail =>
        simp only [List.map_cons, List.cons.injEq] at hEq
        obtain ⟨rfl, hTailEq⟩ := hEq
        simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨rfl, (Unknown.all_typeName_string_iff hTail).2 ⟨strTail, hTailEq⟩⟩

theorem Unknown.map_string_inj :
    ∀ {left right : List (List UInt16)},
      left.map Unknown.string = right.map Unknown.string → left = right
  | [], [], _ => rfl
  | [], _ :: _, hEq => by simp at hEq
  | _ :: _, [], hEq => by simp at hEq
  | headL :: tailL, headR :: tailR, hEq => by
    simp only [List.map_cons, List.cons.injEq, Unknown.string.injEq] at hEq
    rw [hEq.1, Unknown.map_string_inj hEq.2]

theorem Unknown.listsSupportedVersions_of_non_object {model : Unknown}
    (hNotObj : ∀ entries, model ≠ .object entries) (versions : List (List UInt16)) :
    ¬ Intent.ListsSupportedVersions model versions := by
  rintro ⟨-, entries, hEq, -⟩
  exact hNotObj entries hEq

theorem Unknown.listsSupportedVersions_of_non_array {entries : List (List UInt16 × Unknown)}
    (hNotArr : ∀ elems, (Unknown.object entries).get (utf16 "supported") ≠ .array elems)
    (versions : List (List UInt16)) :
    ¬ Intent.ListsSupportedVersions (.object entries) versions := by
  rintro ⟨-, subEntries, hObjEq, hLookup⟩
  cases hObjEq
  apply hNotArr (versions.map Unknown.string)
  simp only [Unknown.get, hLookup, Option.getD_some]

section
variable {hlc : HasLC} {GF : BundledGFunctors} [InductiveLangGS hlc GF]
local bi (IProp GF)

theorem parseSupportedList.wp_proof :
    parseSupportedList.spec (GF := GF) := by
  intro permission data dataModel
  iintro %post ⟨#Hdata, ⟨%hNoForeign, %hNotArray⟩⟩ Hpost
  cases dataModel with
  | foreign _ => exact False.elim hNoForeign
  | array _ => simp [Unknown.isArray] at hNotArray
  | «undefined» =>
    iunfold unknownAt at Hdata; icases Hdata with %rfl
    wp_rec; wp_pures; imodintro; iapply Hpost; ileft
    iexists il_val(undefined), none
    isplitr; · ipureintro; rfl
    isplitr; · iunfold unknownAt; ipureintro; rfl
    isplitr; · simp only [nullable]; ipureintro; trivial
    · ipureintro; intro versions
      exact Iff.intro (fun hEq => by cases hEq) (fun hLists => False.elim (@Unknown.listsSupportedVersions_of_non_object .undefined (fun _ he => by cases he) versions hLists))
  | «null» =>
    iunfold unknownAt at Hdata; icases Hdata with %rfl
    wp_rec; wp_pures; imodintro; iapply Hpost; ileft
    iexists il_val(undefined), none
    isplitr; · ipureintro; rfl
    isplitr; · iunfold unknownAt; ipureintro; rfl
    isplitr; · simp only [nullable]; ipureintro; trivial
    · ipureintro; intro versions
      exact Iff.intro (fun hEq => by cases hEq) (fun hLists => False.elim (@Unknown.listsSupportedVersions_of_non_object .null (fun _ he => by cases he) versions hLists))
  | bool flag =>
    iunfold unknownAt at Hdata; icases Hdata with %rfl
    wp_rec; wp_pures; imodintro; iapply Hpost; ileft
    iexists il_val(undefined), none
    isplitr; · ipureintro; rfl
    isplitr; · iunfold unknownAt; ipureintro; rfl
    isplitr; · simp only [nullable]; ipureintro; trivial
    · ipureintro; intro versions
      exact Iff.intro (fun hEq => by cases hEq) (fun hLists => False.elim (@Unknown.listsSupportedVersions_of_non_object (.bool flag) (fun _ he => by cases he) versions hLists))
  | number num =>
    iunfold unknownAt at Hdata; icases Hdata with %rfl
    wp_rec; wp_pures; imodintro; iapply Hpost; ileft
    iexists il_val(undefined), none
    isplitr; · ipureintro; rfl
    isplitr; · iunfold unknownAt; ipureintro; rfl
    isplitr; · simp only [nullable]; ipureintro; trivial
    · ipureintro; intro versions
      exact Iff.intro (fun hEq => by cases hEq) (fun hLists => False.elim (@Unknown.listsSupportedVersions_of_non_object (.number num) (fun _ he => by cases he) versions hLists))
  | string text =>
    iunfold unknownAt at Hdata; icases Hdata with %rfl
    wp_rec; wp_pures; imodintro; iapply Hpost; ileft
    iexists il_val(undefined), none
    isplitr; · ipureintro; rfl
    isplitr; · iunfold unknownAt; ipureintro; rfl
    isplitr; · simp only [nullable]; ipureintro; trivial
    · ipureintro; intro versions
      exact Iff.intro (fun hEq => by cases hEq) (fun hLists => False.elim (@Unknown.listsSupportedVersions_of_non_object (.string text) (fun _ he => by cases he) versions hLists))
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
        (k := [0x73, 0x75, 0x70, 0x70, 0x6F, 0x72, 0x74, 0x65, 0x64])
        (by right; decide)) $$ [Hdata] with %supVal ⟨#HdataOut, #Hsup⟩
    · iexact Hdata
    wp_pures
    have hSupKey : ([0x73, 0x75, 0x70, 0x70, 0x6F, 0x72, 0x74, 0x65, 0x64] : List UInt16) = utf16 "supported" := by
      decide
    have hSupNoForeign : Intent.UnknownNoForeign
        ((Unknown.object entries).get [0x73, 0x75, 0x70, 0x70, 0x6F, 0x72, 0x74, 0x65, 0x64]) :=
      UnknownNoForeign.get hNoForeign
    wp_apply (wp_unknownIsArray (UnknownNoForeign.not_foreign hSupNoForeign)) $$ [Hsup] with -
    · iexact Hsup
    cases hSup : (Unknown.object entries).get [0x73, 0x75, 0x70, 0x70, 0x6F, 0x72, 0x74, 0x65, 0x64] with
    | foreign _ =>
      rw [hSup] at hSupNoForeign
      exact False.elim hSupNoForeign
    | array elemModels =>
      rw [hSup] at hSupNoForeign
      simp only [Unknown.isArray]
      cases elemModels with
      | nil =>
        ihave #HsupArr := unknownAt_array.1 $$ Hsup
        icases HsupArr with ⟨%arrCell, %rfl, HsupArr⟩
        wp_pures
        wp_apply wp_checkReference_loc $$ [] with -
        · itrivial
        wp_pures
        wp_apply (wp_arrayLength (location := arrCell) (fraction := DFrac.discard)
            (elementOwn := unknownAt) (models := ([] : List Unknown))) $$ [HsupArr] with HsupArr
        · iexact HsupArr
        simp only [List.length_nil]
        wp_pures
        rw [show decide (((0 : Nat) : Int) = 0) = true by decide]
        wp_pures
        imodintro
        iapply Hpost
        ileft
        iexists il_val(undefined), none
        isplitr
        · ipureintro; rfl
        iframe HdataOut
        isplitr
        · simp only [nullable]; ipureintro; trivial
        · ipureintro
          intro versions
          constructor
          · intro hEq; cases hEq
          · rintro ⟨hNonempty, subEntries, hObjEq, hLookup⟩
            cases hObjEq
            rw [← hSupKey] at hLookup
            simp only [Unknown.get, hLookup, Option.getD_some] at hSup
            cases versions with
            | nil => exact False.elim (hNonempty rfl)
            | cons _ _ => simp at hSup
      | cons headElem tailElems =>
        ihave #HsupArr := unknownAt_array.1 $$ Hsup
        icases HsupArr with ⟨%arrCell, %rfl, HsupArr⟩
        wp_pures
        wp_apply wp_checkReference_loc $$ [] with -
        · itrivial
        wp_pures
        wp_apply (wp_arrayLength (location := arrCell) (fraction := DFrac.discard)
            (elementOwn := unknownAt) (models := headElem :: tailElems)) $$ [HsupArr] with HsupArr
        · iexact HsupArr
        wp_pures
        rw [show decide (((headElem :: tailElems).length : Int) = 0) = false by simp [decide_eq_false_iff_not]; omega]
        wp_pures
        wp_apply wp_checkReference_loc $$ [] with -
        · itrivial
        wp_pures
        let callback : Val := il_val%
          λ «v», &exceptionDoThrows (return: injl(typeof(«v») = utf16("string")))
        have hElemNoForeign : Intent.UnknownNoForeignList (headElem :: tailElems) := hSupNoForeign
        have hCallback : ∀ elemVal elemModel, elemModel ∈ headElem :: tailElems →
            {{ emp ∗ unknownAt elemVal elemModel }} il(&callback &elemVal)
            {{ (outcome : Val), RET outcome;
               (⌜outcome = il_val(injl(#(.bool (decide (elemModel.typeName = some "string")))))⌝) ∨
               (∃ thrown, ⌜outcome = il_val(injr(&thrown))⌝ ∗ False) }} := by
          intro elemVal elemModel hMem
          have hElemNF : Intent.UnknownNoForeign elemModel := UnknownNoForeign.list_mem hElemNoForeign hMem
          iintro %cbPost ⟨-, #Helem⟩ HcbPost
          cases elemModel with
          | foreign _ => exact False.elim hElemNF
          | «undefined» =>
            iunfold unknownAt at Helem; icases Helem with %rfl
            wp_rec; wp_pures; imodintro; iapply HcbPost; ileft; ipureintro; rfl
          | «null» =>
            iunfold unknownAt at Helem; icases Helem with %rfl
            wp_rec; wp_pures; imodintro; iapply HcbPost; ileft; ipureintro; rfl
          | bool flag =>
            iunfold unknownAt at Helem; icases Helem with %rfl
            wp_rec; wp_pures; imodintro; iapply HcbPost; ileft; ipureintro; rfl
          | number num =>
            iunfold unknownAt at Helem; icases Helem with %rfl
            wp_rec; wp_pures; imodintro; iapply HcbPost; ileft; ipureintro; rfl
          | string text =>
            iunfold unknownAt at Helem; icases Helem with %rfl
            wp_rec; wp_pures; imodintro; iapply HcbPost; ileft; ipureintro; rfl
          | array subElems =>
            iunfold unknownAt at Helem; icases Helem with ⟨%subCell, %subVals, %rfl, -, -⟩
            wp_rec; wp_pures; imodintro; iapply HcbPost; ileft; ipureintro; rfl
          | object subEntries =>
            iunfold unknownAt at Helem; icases Helem with ⟨%subCell, %subVals, ⟨%rfl, -⟩, -, -⟩
            wp_rec; wp_pures; imodintro; iapply HcbPost; ileft; ipureintro; rfl
        wp_apply (wp_arrayEveryE (P := unknownAt) (ms := headElem :: tailElems)
            (g := fun elemModel => decide (elemModel.typeName = some "string"))
            (E := fun _ => iprop(False)) emp hCallback) $$ [HsupArr] with %everyOutcome ⟨HsupArr, Hevery⟩
        · isplitr [HsupArr]
          · iempintro
          · iexact HsupArr
        icases Hevery with (%rfl | ⟨%thrown, %rfl, %hFalse⟩)
        · cases hAll : (headElem :: tailElems).all (fun elemModel => decide (elemModel.typeName = some "string")) with
          | false =>
            wp_pures
            imodintro
            iapply Hpost
            ileft
            iexists il_val(undefined), none
            isplitr
            · ipureintro; rfl
            iframe HdataOut
            isplitr
            · simp only [nullable]; ipureintro; trivial
            · ipureintro
              intro versions
              constructor
              · intro hEq; cases hEq
              · rintro ⟨-, subEntries, hObjEq, hLookup⟩
                cases hObjEq
                rw [← hSupKey] at hLookup
                simp only [Unknown.get, hLookup, Option.getD_some] at hSup
                have hAllStrings : (versions.map Unknown.string).all (fun elemModel => decide (elemModel.typeName = some "string")) = true := by
                  simp [List.all_map, Function.comp_def, Unknown.typeName]
                simp only [Unknown.array.injEq] at hSup
                rw [hSup, hAll] at hAllStrings
                cases hAllStrings
          | true =>
            obtain ⟨versions, hElemsEq⟩ := (Unknown.all_typeName_string_iff hElemNoForeign).1 hAll
            have hVersionsNe : versions ≠ [] := by
              intro hNil
              subst hNil
              simp at hElemsEq
            have hElemList : ∀ (vals : List Val) (vers : List (List UInt16)),
                ([∗list] v;m ∈ vals;(vers.map Unknown.string), unknownAt (GF := GF) v m) ⊢
                  ([∗list] v;m ∈ vals;vers, strElem v m) := by
              intro vals vers
              induction vers generalizing vals with
              | nil =>
                cases vals with
                | nil => simp [bigSepL2]
                | cons _ _ => simp [bigSepL2]
              | cons headVer tailVers ih =>
                cases vals with
                | nil => simp [bigSepL2]
                | cons headVal tailVals =>
                  simp only [List.map_cons, bigSepL2]
                  iintro ⟨Hhead, Htail⟩
                  iunfold unknownAt at Hhead
                  icases Hhead with %rfl
                  isplitr
                  · ipureintro; rfl
                  · iapply (ih tailVals) $$ Htail
            have hUnknownStr (hEq : headElem :: tailElems = versions.map Unknown.string) :
                arrayAt (GF := GF) arrCell DFrac.discard unknownAt (headElem :: tailElems) ⊢
                  arrayAt (GF := GF) arrCell DFrac.discard strElem versions := by
              rw [hEq]
              unfold arrayAt
              iintro ⟨%arrVals, Hcell, #Helems⟩
              iexists arrVals
              iframe Hcell
              iapply (hElemList arrVals versions) $$ Helems
            ihave #HsupStrArr := hUnknownStr hElemsEq $$ HsupArr
            wp_pures
            wp_apply (wp_arrayCopy (location := arrCell) (fraction := DFrac.discard) (P := strElem) (ms := versions)) $$ [HsupStrArr] with %copyLoc ⟨_, Hcopy⟩
            · iexact HsupStrArr
            wp_pures
            imod arrayAt_toPerm permission $$ Hcopy with HcopyPerm
            imodintro
            iapply Hpost
            ileft
            iexists il_val(#(.loc copyLoc)), some versions
            isplitr
            · ipureintro; rfl
            iframe HdataOut
            isplitl [HcopyPerm]
            · simp only [nullable, arrayValueAt]
              iexists copyLoc
              isplitr
              · ipureintro; rfl
              · iexact HcopyPerm
            · ipureintro
              intro candVersions
              constructor
              · rintro ⟨⟩
                refine ⟨hVersionsNe, entries, rfl, ?_⟩
                rw [← hSupKey]
                simp only [Unknown.get] at hSup
                cases hLookup : entries.lookup [0x73, 0x75, 0x70, 0x70, 0x6F, 0x72, 0x74, 0x65, 0x64] with
                | none =>
                  rw [hLookup] at hSup
                  simp at hSup
                | some found =>
                  rw [hLookup] at hSup
                  simp only [Option.getD_some] at hSup
                  rw [hSup, hElemsEq]
              · rintro ⟨-, subEntries, hObjEq, hLookup⟩
                cases hObjEq
                rw [← hSupKey] at hLookup
                simp only [Unknown.get, hLookup, Option.getD_some] at hSup
                simp only [Unknown.array.injEq] at hSup
                rw [hElemsEq] at hSup
                exact congrArg some (Unknown.map_string_inj hSup.symm)
        · exact False.elim hFalse
    | «undefined» =>
      simp only [Unknown.isArray]
      wp_pures; imodintro; iapply Hpost; ileft
      iexists il_val(undefined), none
      isplitr; · ipureintro; rfl
      iframe HdataOut
      isplitr; · simp only [nullable]; ipureintro; trivial
      · ipureintro; intro versions
        exact Iff.intro (fun h => by cases h) (fun h => False.elim (Unknown.listsSupportedVersions_of_non_array (fun elems hEq => by rw [← hSupKey, hSup] at hEq; cases hEq) versions h))
    | «null» =>
      simp only [Unknown.isArray]
      wp_pures; imodintro; iapply Hpost; ileft
      iexists il_val(undefined), none
      isplitr; · ipureintro; rfl
      iframe HdataOut
      isplitr; · simp only [nullable]; ipureintro; trivial
      · ipureintro; intro versions
        exact Iff.intro (fun h => by cases h) (fun h => False.elim (Unknown.listsSupportedVersions_of_non_array (fun elems hEq => by rw [← hSupKey, hSup] at hEq; cases hEq) versions h))
    | bool _ =>
      simp only [Unknown.isArray]
      wp_pures; imodintro; iapply Hpost; ileft
      iexists il_val(undefined), none
      isplitr; · ipureintro; rfl
      iframe HdataOut
      isplitr; · simp only [nullable]; ipureintro; trivial
      · ipureintro; intro versions
        exact Iff.intro (fun h => by cases h) (fun h => False.elim (Unknown.listsSupportedVersions_of_non_array (fun elems hEq => by rw [← hSupKey, hSup] at hEq; cases hEq) versions h))
    | number _ =>
      simp only [Unknown.isArray]
      wp_pures; imodintro; iapply Hpost; ileft
      iexists il_val(undefined), none
      isplitr; · ipureintro; rfl
      iframe HdataOut
      isplitr; · simp only [nullable]; ipureintro; trivial
      · ipureintro; intro versions
        exact Iff.intro (fun h => by cases h) (fun h => False.elim (Unknown.listsSupportedVersions_of_non_array (fun elems hEq => by rw [← hSupKey, hSup] at hEq; cases hEq) versions h))
    | string _ =>
      simp only [Unknown.isArray]
      wp_pures; imodintro; iapply Hpost; ileft
      iexists il_val(undefined), none
      isplitr; · ipureintro; rfl
      iframe HdataOut
      isplitr; · simp only [nullable]; ipureintro; trivial
      · ipureintro; intro versions
        exact Iff.intro (fun h => by cases h) (fun h => False.elim (Unknown.listsSupportedVersions_of_non_array (fun elems hEq => by rw [← hSupKey, hSup] at hEq; cases hEq) versions h))
    | object _ =>
      simp only [Unknown.isArray]
      wp_pures; imodintro; iapply Hpost; ileft
      iexists il_val(undefined), none
      isplitr; · ipureintro; rfl
      iframe HdataOut
      isplitr; · simp only [nullable]; ipureintro; trivial
      · ipureintro; intro versions
        exact Iff.intro (fun h => by cases h) (fun h => False.elim (Unknown.listsSupportedVersions_of_non_array (fun elems hEq => by rw [← hSupKey, hSup] at hEq; cases hEq) versions h))

end

end McpProbeClassifier.src.client.probeClassifier
