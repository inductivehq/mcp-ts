import McpInboundClassification.TypeLemmas
import McpInboundClassification.Triple.src.shared.inboundClassification.Triples.Defs
import McpInboundClassification.Spec.src.shared.inboundClassification.mcpNameSource
import McpInboundClassification.Spec.src.shared.inboundClassification.MCP_NAME_HEADER_SOURCE
import McpInboundClassification.Spec.src.shared.inboundClassification.isPlainObject
import McpInboundClassification.Proof.src.shared.envelope.isPlainObject

namespace McpInboundClassification.src.shared.inboundClassification
open InductiveLean InductiveLean.TypeScript

private theorem mcpNameSource_table_iff (method field : List UInt16) :
    ([([0x74, 0x6F, 0x6F, 0x6C, 0x73, 0x2F, 0x63, 0x61, 0x6C, 0x6C], [0x6E, 0x61, 0x6D, 0x65]),
      ([0x70, 0x72, 0x6F, 0x6D, 0x70, 0x74, 0x73, 0x2F, 0x67, 0x65, 0x74], [0x6E, 0x61, 0x6D, 0x65]),
      ([0x72, 0x65, 0x73, 0x6F, 0x75, 0x72, 0x63, 0x65, 0x73, 0x2F, 0x72, 0x65, 0x61, 0x64], [0x75, 0x72, 0x69]),
      ([0x74, 0x61, 0x73, 0x6B, 0x73, 0x2F, 0x67, 0x65, 0x74], [0x74, 0x61, 0x73, 0x6B, 0x49, 0x64]),
      ([0x74, 0x61, 0x73, 0x6B, 0x73, 0x2F, 0x75, 0x70, 0x64, 0x61, 0x74, 0x65], [0x74, 0x61, 0x73, 0x6B, 0x49, 0x64]),
      ([0x74, 0x61, 0x73, 0x6B, 0x73, 0x2F, 0x63, 0x61, 0x6E, 0x63, 0x65, 0x6C], [0x74, 0x61, 0x73, 0x6B, 0x49, 0x64])]
      : List (List UInt16 × List UInt16)).lookup method = some field ↔
      McpInboundClassification.Intent.McpNameSourceField method field := by
  simp only [List.lookup, McpInboundClassification.Intent.McpNameSourceField, utf16]
  by_cases h1 : method = [0x74, 0x6F, 0x6F, 0x6C, 0x73, 0x2F, 0x63, 0x61, 0x6C, 0x6C]
  · subst h1; constructor <;> intro h <;> simp_all
  · rw [beq_false_of_ne h1]
    by_cases h2 : method = [0x70, 0x72, 0x6F, 0x6D, 0x70, 0x74, 0x73, 0x2F, 0x67, 0x65, 0x74]
    · subst h2; constructor <;> intro h <;> simp_all
    · rw [beq_false_of_ne h2]
      by_cases h3 : method = [0x72, 0x65, 0x73, 0x6F, 0x75, 0x72, 0x63, 0x65, 0x73, 0x2F, 0x72, 0x65, 0x61, 0x64]
      · subst h3; constructor <;> intro h <;> simp_all
      · rw [beq_false_of_ne h3]
        by_cases h4 : method = [0x74, 0x61, 0x73, 0x6B, 0x73, 0x2F, 0x67, 0x65, 0x74]
        · subst h4; constructor <;> intro h <;> simp_all
        · rw [beq_false_of_ne h4]
          by_cases h5 : method = [0x74, 0x61, 0x73, 0x6B, 0x73, 0x2F, 0x75, 0x70, 0x64, 0x61, 0x74, 0x65]
          · subst h5; constructor <;> intro h <;> simp_all
          · rw [beq_false_of_ne h5]
            by_cases h6 : method = [0x74, 0x61, 0x73, 0x6B, 0x73, 0x2F, 0x63, 0x61, 0x6E, 0x63, 0x65, 0x6C]
            · subst h6; constructor <;> intro h <;> simp_all
            · rw [beq_false_of_ne h6]; simp [h1, h2, h3, h4, h5, h6]

open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic

section
variable {hlc : HasLC} {GF : BundledGFunctors} [InductiveLangGS hlc GF]
local bi (IProp GF)

private theorem ret_toPerm (p : Perm) {l : Loc} {field : List UInt16} {value : Option (List UInt16)}
    {wVal : Val}
    (hValid : McpNameSourceField.valid field)
    (hVal : wVal = optionVal il_val(undefined) (fun x => il_val(#(.str16 x))) value) :
    objId (GF := GF) .exclusive l -∗
    (l .ₗ "field") ↦ some il_val(#(.str16 field)) -∗
    (l .ₗ "value") ↦ some wVal -∗
    |==> mcpNameSource.ret.own (GF := GF) p il_val(#(.loc l)) ⟨field, value⟩ := by
  iintro H0 H1 H2
  subst hVal
  unfold objId
  simp only [Perm.dfrac_exclusive]
  imod cell_toPerm p $$ H0 with H0
  imod cell_toPerm p $$ H1 with H1
  imod cell_toPerm p $$ H2 with H2
  iunfold mcpNameSource.ret.own
  iunfold objId
  imodintro
  iexists l
  isplitr; · ipureintro; rfl
  isplitl [H0]; · iexact H0
  isplitl [H1]; · iexact H1
  isplitr; · ipureintro; exact hValid
  iexact H2

theorem mcpNameSource.wp_proof
    (wp_MCP_NAME_HEADER_SOURCE : MCP_NAME_HEADER_SOURCE.spec (GF := GF))
    (wp_isPlainObject : isPlainObject.spec (GF := GF)) :
    mcpNameSource.spec (GF := GF) := by
  intro permission method params paramsModel
  iintro %post ⟨#Hparams, %hNoForeign⟩ Hpost
  wp_rec
  wp_pures
  wp_apply wp_MCP_NAME_HEADER_SOURCE $$ [] with %srcLoc %srcModel ⟨#Hsrc, %hSrcEq⟩
  · ipureintro; trivial
  dsimp only [MCP_NAME_HEADER_SOURCE.ensures] at hSrcEq
  subst hSrcEq
  wp_apply (wp_recordHasOwn (r := srcLoc) (k := method)) $$ [] with -
  · iexact Hsrc
  let mcpTable : List (List UInt16 × List UInt16) :=
    [ ([0x74, 0x6F, 0x6F, 0x6C, 0x73, 0x2F, 0x63, 0x61, 0x6C, 0x6C], [0x6E, 0x61, 0x6D, 0x65])
    , ([0x70, 0x72, 0x6F, 0x6D, 0x70, 0x74, 0x73, 0x2F, 0x67, 0x65, 0x74], [0x6E, 0x61, 0x6D, 0x65])
    , ([0x72, 0x65, 0x73, 0x6F, 0x75, 0x72, 0x63, 0x65, 0x73, 0x2F, 0x72, 0x65, 0x61, 0x64], [0x75, 0x72, 0x69])
    , ([0x74, 0x61, 0x73, 0x6B, 0x73, 0x2F, 0x67, 0x65, 0x74], [0x74, 0x61, 0x73, 0x6B, 0x49, 0x64])
    , ([0x74, 0x61, 0x73, 0x6B, 0x73, 0x2F, 0x75, 0x70, 0x64, 0x61, 0x74, 0x65], [0x74, 0x61, 0x73, 0x6B, 0x49, 0x64])
    , ([0x74, 0x61, 0x73, 0x6B, 0x73, 0x2F, 0x63, 0x61, 0x6E, 0x63, 0x65, 0x6C], [0x74, 0x61, 0x73, 0x6B, 0x49, 0x64]) ]
  cases hLook : mcpTable.lookup method with
  | none =>
    simp only [Option.isSome_none]
    wp_pures; imodintro; iapply Hpost; ileft
    iexists il_val(undefined), none
    isplitr; · ipureintro; rfl
    isplitr; · iexact Hparams
    isplitr; · simp only [nullable_none]; itrivial
    ipureintro; constructor
    · intro _; rfl
    · intro field hField
      have hSome := (mcpNameSource_table_iff method field).2 hField
      change mcpTable.lookup method = some field at hSome
      rw [hLook] at hSome; cases hSome
  | some sourceField =>
    simp only [Option.isSome_some]
    wp_pures
    wp_apply wp_MCP_NAME_HEADER_SOURCE $$ [] with %srcLoc2 %srcModel2 ⟨#Hsrc2, %hSrcEq2⟩
    · ipureintro; trivial
    dsimp only [MCP_NAME_HEADER_SOURCE.ensures] at hSrcEq2
    subst hSrcEq2
    wp_pures
    wp_apply wp_checkReference_loc $$ [] with -; · itrivial
    wp_pures
    wp_apply (wp_recordGet (cell := srcLoc2) (ownership := validElem (fun m => McpNameSourceField.valid m) fun m => il_val(#(.str16 m))) (models := mcpTable) (key := method) (Or.inl (by simp [hLook]))) $$ [] with %fieldVal ⟨-, HfieldNullable⟩
    · iexact Hsrc2
    isimp only [hLook, nullable_some, validElem] at HfieldNullable
    icases HfieldNullable with ⟨%hFieldEq, %hFieldValid⟩
    subst hFieldEq
    wp_pures
    have hFieldNotProto : sourceField ∉ objectPrototypeKeys := by
      rcases hFieldValid with rfl | rfl | rfl <;> decide
    have hNotF := src.shared.envelope.UnknownNoForeign.not_foreign hNoForeign
    wp_apply (wp_isPlainObject params paramsModel) $$ [] with %isObj ⟨-, %hIsObj⟩
    · isplit
      · iexact Hparams
      · ipureintro; exact hNotF
    cases isObj with
    | false =>
      have hNotObj : ¬ (∃ entries, paramsModel = .object entries) := by
        intro ⟨entries, hEq⟩
        have hT := hIsObj.2 ⟨entries, hEq⟩; cases hT
      have hParamNone : McpInboundClassification.Intent.paramString paramsModel sourceField = none := by
        unfold McpInboundClassification.Intent.paramString Unknown.get
        cases paramsModel with
        | object entries => exact False.elim (hNotObj ⟨entries, rfl⟩)
        | _ => rfl
      wp_pures
      wp_apply mcpNameSource.ret.wp_alloc $$ [] with %retLoc ⟨Hid, Hfield, Hval⟩
      · itrivial
      wp_pures; wp_store; wp_store; wp_pures
      imod (ret_toPerm permission (value := none) (wVal := il_val(undefined)) hFieldValid rfl) $$ Hid Hfield Hval with HretOwn
      imodintro; iapply Hpost; ileft
      iexists il_val(#(.loc retLoc)), (some { field := sourceField, value := none })
      isplitr; · ipureintro; rfl
      isplitr; · iexact Hparams
      isplitl [HretOwn]
      · simp only [nullable_some]; iexact HretOwn
      ipureintro; constructor
      · intro hNo; exfalso; exact hNo ⟨sourceField, (mcpNameSource_table_iff method sourceField).1 hLook⟩
      · intro field hField
        have hSome := (mcpNameSource_table_iff method field).2 hField
        change mcpTable.lookup method = some field at hSome
        rw [hLook] at hSome; injection hSome with hEqF; subst hEqF
        rw [hParamNone]
    | true =>
      obtain ⟨paramEntries, rfl⟩ := hIsObj.1 rfl
      ihave #Hcopy := Hparams
      iunfold unknownAt at Hcopy
      icases Hcopy with ⟨%pLoc, %pVals, ⟨%rfl, %hPKeys⟩, HpCell, HpEntries⟩
      wp_pures
      wp_apply wp_checkReference_loc $$ [] with -; · itrivial
      wp_pures
      wp_apply (wp_unknownGet (v := il_val(#(.loc pLoc))) (es := paramEntries) (k := sourceField) (Or.inr hFieldNotProto))
          $$ [] with %rawVal ⟨-, #HrawAt⟩
      · iexact Hparams
      have hRawNoForeign : McpInboundClassification.Intent.UnknownNoForeign ((Unknown.object paramEntries).get sourceField) :=
        src.shared.envelope.UnknownNoForeign.get hNoForeign sourceField
      have hRawNotF := src.shared.envelope.UnknownNoForeign.not_foreign hRawNoForeign
      cases hRawModel : (Unknown.object paramEntries).get sourceField with
      | foreign _ => rw [hRawModel] at hRawNoForeign; exact False.elim hRawNoForeign
      | string strVal =>
        iunfold unknownAt at HrawAt; icases HrawAt with %rfl
        wp_pures
        wp_apply mcpNameSource.ret.wp_alloc $$ [] with %retLoc ⟨Hid, Hfield, Hval⟩
        · itrivial
        wp_pures; wp_store; wp_store; wp_pures
        imod (ret_toPerm permission (value := some strVal) (wVal := il_val(#(.str16 strVal))) hFieldValid rfl) $$ Hid Hfield Hval with HretOwn
        imodintro; iapply Hpost; ileft
        iexists il_val(#(.loc retLoc)), (some { field := sourceField, value := some strVal })
        isplitr
        · ipureintro; rfl
        isplitr
        · iexact Hparams
        isplitl [HretOwn]
        · simp only [nullable_some]; iexact HretOwn
        ipureintro; constructor
        · intro hNo; exfalso; exact hNo ⟨sourceField, (mcpNameSource_table_iff method sourceField).1 hLook⟩
        · intro field hField
          have hSome := (mcpNameSource_table_iff method field).2 hField
          change mcpTable.lookup method = some field at hSome
          rw [hLook] at hSome; injection hSome with hEqF; subst hEqF
          simp only [McpInboundClassification.Intent.paramString, hRawModel]
      | «undefined» =>
        iunfold unknownAt at HrawAt; icases HrawAt with %rfl
        wp_pures
        wp_apply mcpNameSource.ret.wp_alloc $$ [] with %retLoc ⟨Hid, Hfield, Hval⟩
        · itrivial
        wp_pures; wp_store; wp_store; wp_pures
        imod (ret_toPerm permission (value := none) (wVal := il_val(undefined)) hFieldValid rfl) $$ Hid Hfield Hval with HretOwn
        imodintro; iapply Hpost; ileft
        iexists il_val(#(.loc retLoc)), (some { field := sourceField, value := none })
        isplitr
        · ipureintro; rfl
        isplitr
        · iexact Hparams
        isplitl [HretOwn]
        · simp only [nullable_some]; iexact HretOwn
        ipureintro; constructor
        · intro hNo; exfalso; exact hNo ⟨sourceField, (mcpNameSource_table_iff method sourceField).1 hLook⟩
        · intro field hField
          have hSome := (mcpNameSource_table_iff method field).2 hField
          change mcpTable.lookup method = some field at hSome
          rw [hLook] at hSome; injection hSome with hEqF; subst hEqF
          simp only [McpInboundClassification.Intent.paramString, hRawModel]
      | «null» =>
        iunfold unknownAt at HrawAt; icases HrawAt with %rfl
        wp_pures
        wp_apply mcpNameSource.ret.wp_alloc $$ [] with %retLoc ⟨Hid, Hfield, Hval⟩
        · itrivial
        wp_pures; wp_store; wp_store; wp_pures
        imod (ret_toPerm permission (value := none) (wVal := il_val(undefined)) hFieldValid rfl) $$ Hid Hfield Hval with HretOwn
        imodintro; iapply Hpost; ileft
        iexists il_val(#(.loc retLoc)), (some { field := sourceField, value := none })
        isplitr
        · ipureintro; rfl
        isplitr
        · iexact Hparams
        isplitl [HretOwn]
        · simp only [nullable_some]; iexact HretOwn
        ipureintro; constructor
        · intro hNo; exfalso; exact hNo ⟨sourceField, (mcpNameSource_table_iff method sourceField).1 hLook⟩
        · intro field hField
          have hSome := (mcpNameSource_table_iff method field).2 hField
          change mcpTable.lookup method = some field at hSome
          rw [hLook] at hSome; injection hSome with hEqF; subst hEqF
          simp only [McpInboundClassification.Intent.paramString, hRawModel]
      | bool _ =>
        iunfold unknownAt at HrawAt; icases HrawAt with %rfl
        wp_pures
        wp_apply mcpNameSource.ret.wp_alloc $$ [] with %retLoc ⟨Hid, Hfield, Hval⟩
        · itrivial
        wp_pures; wp_store; wp_store; wp_pures
        imod (ret_toPerm permission (value := none) (wVal := il_val(undefined)) hFieldValid rfl) $$ Hid Hfield Hval with HretOwn
        imodintro; iapply Hpost; ileft
        iexists il_val(#(.loc retLoc)), (some { field := sourceField, value := none })
        isplitr
        · ipureintro; rfl
        isplitr
        · iexact Hparams
        isplitl [HretOwn]
        · simp only [nullable_some]; iexact HretOwn
        ipureintro; constructor
        · intro hNo; exfalso; exact hNo ⟨sourceField, (mcpNameSource_table_iff method sourceField).1 hLook⟩
        · intro field hField
          have hSome := (mcpNameSource_table_iff method field).2 hField
          change mcpTable.lookup method = some field at hSome
          rw [hLook] at hSome; injection hSome with hEqF; subst hEqF
          simp only [McpInboundClassification.Intent.paramString, hRawModel]
      | number _ =>
        iunfold unknownAt at HrawAt; icases HrawAt with %rfl
        wp_pures
        wp_apply mcpNameSource.ret.wp_alloc $$ [] with %retLoc ⟨Hid, Hfield, Hval⟩
        · itrivial
        wp_pures; wp_store; wp_store; wp_pures
        imod (ret_toPerm permission (value := none) (wVal := il_val(undefined)) hFieldValid rfl) $$ Hid Hfield Hval with HretOwn
        imodintro; iapply Hpost; ileft
        iexists il_val(#(.loc retLoc)), (some { field := sourceField, value := none })
        isplitr
        · ipureintro; rfl
        isplitr
        · iexact Hparams
        isplitl [HretOwn]
        · simp only [nullable_some]; iexact HretOwn
        ipureintro; constructor
        · intro hNo; exfalso; exact hNo ⟨sourceField, (mcpNameSource_table_iff method sourceField).1 hLook⟩
        · intro field hField
          have hSome := (mcpNameSource_table_iff method field).2 hField
          change mcpTable.lookup method = some field at hSome
          rw [hLook] at hSome; injection hSome with hEqF; subst hEqF
          simp only [McpInboundClassification.Intent.paramString, hRawModel]
      | array _ =>
        iunfold unknownAt at HrawAt; icases HrawAt with ⟨%aLoc, %aVals, %rfl, -, -⟩
        wp_pures
        wp_apply mcpNameSource.ret.wp_alloc $$ [] with %retLoc ⟨Hid, Hfield, Hval⟩
        · itrivial
        wp_pures; wp_store; wp_store; wp_pures
        imod (ret_toPerm permission (value := none) (wVal := il_val(undefined)) hFieldValid rfl) $$ Hid Hfield Hval with HretOwn
        imodintro; iapply Hpost; ileft
        iexists il_val(#(.loc retLoc)), (some { field := sourceField, value := none })
        isplitr
        · ipureintro; rfl
        isplitr
        · iexact Hparams
        isplitl [HretOwn]
        · simp only [nullable_some]; iexact HretOwn
        ipureintro; constructor
        · intro hNo; exfalso; exact hNo ⟨sourceField, (mcpNameSource_table_iff method sourceField).1 hLook⟩
        · intro field hField
          have hSome := (mcpNameSource_table_iff method field).2 hField
          change mcpTable.lookup method = some field at hSome
          rw [hLook] at hSome; injection hSome with hEqF; subst hEqF
          simp only [McpInboundClassification.Intent.paramString, hRawModel]
      | object _ =>
        iunfold unknownAt at HrawAt; icases HrawAt with ⟨%oLoc, %oVals, ⟨%rfl, -⟩, -, -⟩
        wp_pures
        wp_apply mcpNameSource.ret.wp_alloc $$ [] with %retLoc ⟨Hid, Hfield, Hval⟩
        · itrivial
        wp_pures; wp_store; wp_store; wp_pures
        imod (ret_toPerm permission (value := none) (wVal := il_val(undefined)) hFieldValid rfl) $$ Hid Hfield Hval with HretOwn
        imodintro; iapply Hpost; ileft
        iexists il_val(#(.loc retLoc)), (some { field := sourceField, value := none })
        isplitr
        · ipureintro; rfl
        isplitr
        · iexact Hparams
        isplitl [HretOwn]
        · simp only [nullable_some]; iexact HretOwn
        ipureintro; constructor
        · intro hNo; exfalso; exact hNo ⟨sourceField, (mcpNameSource_table_iff method sourceField).1 hLook⟩
        · intro field hField
          have hSome := (mcpNameSource_table_iff method field).2 hField
          change mcpTable.lookup method = some field at hSome
          rw [hLook] at hSome; injection hSome with hEqF; subst hEqF
          simp only [McpInboundClassification.Intent.paramString, hRawModel]

end

end McpInboundClassification.src.shared.inboundClassification
