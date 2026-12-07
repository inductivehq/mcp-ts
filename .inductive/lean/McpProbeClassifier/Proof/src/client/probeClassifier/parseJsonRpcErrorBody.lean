import McpProbeClassifier.TypeLemmas
import McpProbeClassifier.Triple.src.client.probeClassifier.Triples.Defs
import McpProbeClassifier.Spec.src.client.probeClassifier.parseJsonRpcErrorBody
import McpProbeClassifier.Triple.JSON.Triples.Defs
import McpProbeClassifier.Spec.JSON.parse
import McpProbeClassifier.Proof.src.client.probeClassifier.parseRequested

namespace McpProbeClassifier.src.client.probeClassifier
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

section
variable {hlc : HasLC} {GF : BundledGFunctors} [InductiveLangGS hlc GF]
variable [Impls]
local bi (IProp GF)

theorem parseJsonRpcErrorBody.wp_core :
    parseJsonRpcErrorBody.spec (GF := GF) := by
  intro discoverBoundary hContract permission body
  obtain ⟨_, _, hJsonParse, _, _, _, _, _, _, _, _, _⟩ := hContract
  iintro %post _ Hpost
  cases body with
  | none =>
    wp_rec
    wp_pures
    imodintro
    iapply Hpost
    ileft
    iexists il_val(undefined), none
    isplitr; · ipureintro; rfl
    isplitr; · simp only [nullable]; ipureintro; trivial
    · ipureintro; intro _ hEq; cases hEq
  | some bodyStr =>
    cases bodyStr with
    | nil =>
      wp_rec
      wp_pures
      imodintro
      iapply Hpost
      ileft
      iexists il_val(undefined), none
      isplitr; · ipureintro; rfl
      isplitr; · simp only [nullable]; ipureintro; trivial
      · ipureintro; intro _ hEq; cases hEq
    | cons headCh tailCh =>
      wp_rec
      wp_pures
      wp_alloc parsedCell with HparsedCell
      wp_pures
      wp_apply wp_tryCatch
      wp_pures
      have hJsonCall := hJsonParse (headCh :: tailCh) none
      simp only [optionVal] at hJsonCall
      wp_apply hJsonCall $$ [] with %parseOutcome HparseOutcome
      · ipureintro; trivial
      icases HparseOutcome with (⟨%parsedVal, %parsedModel, %rfl, #Hparsed, %hSafe⟩ | ⟨%thrown, %rfl, %hThrown⟩)
      · obtain ⟨hParsedNF, hParsedNotArr, hErrNotArr, hDataNotArr⟩ := hSafe
        wp_pures
        wp_store
        iapply wp_catch_post_execute
        imodintro
        wp_pures
        wp_load
        wp_pures
        cases parsedModel with
        | foreign _ => exact False.elim hParsedNF
        | array _ => simp [Unknown.isArray] at hParsedNotArr
        | «undefined» =>
          iunfold unknownAt at Hparsed; icases Hparsed with %rfl
          wp_pures; imodintro; iapply Hpost; ileft
          iexists il_val(undefined), none
          isplitr; · ipureintro; rfl
          isplitr; · simp only [nullable]; ipureintro; trivial
          · ipureintro; intro _ hEq; cases hEq
        | «null» =>
          iunfold unknownAt at Hparsed; icases Hparsed with %rfl
          wp_pures; wp_load; wp_pures; imodintro; iapply Hpost; ileft
          iexists il_val(undefined), none
          isplitr; · ipureintro; rfl
          isplitr; · simp only [nullable]; ipureintro; trivial
          · ipureintro; intro _ hEq; cases hEq
        | bool _ =>
          iunfold unknownAt at Hparsed; icases Hparsed with %rfl
          wp_pures; imodintro; iapply Hpost; ileft
          iexists il_val(undefined), none
          isplitr; · ipureintro; rfl
          isplitr; · simp only [nullable]; ipureintro; trivial
          · ipureintro; intro _ hEq; cases hEq
        | number _ =>
          iunfold unknownAt at Hparsed; icases Hparsed with %rfl
          wp_pures; imodintro; iapply Hpost; ileft
          iexists il_val(undefined), none
          isplitr; · ipureintro; rfl
          isplitr; · simp only [nullable]; ipureintro; trivial
          · ipureintro; intro _ hEq; cases hEq
        | string _ =>
          iunfold unknownAt at Hparsed; icases Hparsed with %rfl
          wp_pures; imodintro; iapply Hpost; ileft
          iexists il_val(undefined), none
          isplitr; · ipureintro; rfl
          isplitr; · simp only [nullable]; ipureintro; trivial
          · ipureintro; intro _ hEq; cases hEq
        | object parsedEntries =>
          ihave #HparsedCopy := Hparsed
          iunfold unknownAt at HparsedCopy
          icases HparsedCopy with ⟨%parsedObjLoc, %parsedVals, ⟨%rfl, -⟩, -, -⟩
          wp_pures
          wp_load
          wp_pures
          wp_load
          wp_pures
          wp_apply wp_checkReference_loc $$ [] with -
          · itrivial
          wp_pures
          wp_apply (wp_unknownGet (v := il_val(#(.loc parsedObjLoc))) (es := parsedEntries)
              (k := [0x65, 0x72, 0x72, 0x6F, 0x72]) (by right; decide)) $$ [Hparsed] with %errVal ⟨_, #Herr⟩
          · iexact Hparsed
          wp_pures
          have hErrKey : ([0x65, 0x72, 0x72, 0x6F, 0x72] : List UInt16) = utf16 "error" := by decide
          have hErrNF : Intent.UnknownNoForeign
              ((Unknown.object parsedEntries).get [0x65, 0x72, 0x72, 0x6F, 0x72]) :=
            UnknownNoForeign.get hParsedNF
          rw [← hErrKey] at hErrNotArr hDataNotArr
          cases hErrModel : (Unknown.object parsedEntries).get [0x65, 0x72, 0x72, 0x6F, 0x72] with
          | foreign _ =>
            rw [hErrModel] at hErrNF; exact False.elim hErrNF
          | array _ =>
            rw [hErrModel] at hErrNotArr; simp [Unknown.isArray] at hErrNotArr
          | «undefined» =>
            iunfold unknownAt at Herr; icases Herr with %rfl
            wp_pures; imodintro; iapply Hpost; ileft
            iexists il_val(undefined), none
            isplitr; · ipureintro; rfl
            isplitr; · simp only [nullable]; ipureintro; trivial
            · ipureintro; intro _ hEq; cases hEq
          | «null» =>
            iunfold unknownAt at Herr; icases Herr with %rfl
            wp_pures; imodintro; iapply Hpost; ileft
            iexists il_val(undefined), none
            isplitr; · ipureintro; rfl
            isplitr; · simp only [nullable]; ipureintro; trivial
            · ipureintro; intro _ hEq; cases hEq
          | bool _ =>
            iunfold unknownAt at Herr; icases Herr with %rfl
            wp_pures; imodintro; iapply Hpost; ileft
            iexists il_val(undefined), none
            isplitr; · ipureintro; rfl
            isplitr; · simp only [nullable]; ipureintro; trivial
            · ipureintro; intro _ hEq; cases hEq
          | number _ =>
            iunfold unknownAt at Herr; icases Herr with %rfl
            wp_pures; imodintro; iapply Hpost; ileft
            iexists il_val(undefined), none
            isplitr; · ipureintro; rfl
            isplitr; · simp only [nullable]; ipureintro; trivial
            · ipureintro; intro _ hEq; cases hEq
          | string _ =>
            iunfold unknownAt at Herr; icases Herr with %rfl
            wp_pures; imodintro; iapply Hpost; ileft
            iexists il_val(undefined), none
            isplitr; · ipureintro; rfl
            isplitr; · simp only [nullable]; ipureintro; trivial
            · ipureintro; intro _ hEq; cases hEq
          | object errEntries =>
            rw [hErrModel] at hErrNF
            ihave #HerrCopy := Herr
            iunfold unknownAt at HerrCopy
            icases HerrCopy with ⟨%errObjLoc, %errVals, ⟨%rfl, -⟩, -, -⟩
            wp_pures
            wp_apply wp_checkReference_loc $$ [] with -
            · itrivial
            wp_pures
            wp_apply (wp_unknownGet (v := il_val(#(.loc errObjLoc))) (es := errEntries)
                (k := [0x63, 0x6F, 0x64, 0x65]) (by right; decide)) $$ [Herr] with %codeVal ⟨_, #Hcode⟩
            · iexact Herr
            wp_pures
            wp_apply (wp_unknownGet (v := il_val(#(.loc errObjLoc))) (es := errEntries)
                (k := [0x6D, 0x65, 0x73, 0x73, 0x61, 0x67, 0x65]) (by right; decide)) $$ [Herr] with %msgVal ⟨_, #Hmsg⟩
            · iexact Herr
            wp_pures
            wp_apply (wp_unknownGet (v := il_val(#(.loc errObjLoc))) (es := errEntries)
                (k := [0x64, 0x61, 0x74, 0x61]) (by right; decide)) $$ [Herr] with %dataVal ⟨_, #Hdata⟩
            · iexact Herr
            wp_pures
            have hCodeNF : Intent.UnknownNoForeign ((Unknown.object errEntries).get [0x63, 0x6F, 0x64, 0x65]) :=
              UnknownNoForeign.get hErrNF
            have hMsgNF : Intent.UnknownNoForeign ((Unknown.object errEntries).get [0x6D, 0x65, 0x73, 0x73, 0x61, 0x67, 0x65]) :=
              UnknownNoForeign.get hErrNF
            have hDataNF : Intent.UnknownNoForeign ((Unknown.object errEntries).get [0x64, 0x61, 0x74, 0x61]) :=
              UnknownNoForeign.get hErrNF
            have hDataNotArr2 : ((Unknown.object errEntries).get [0x64, 0x61, 0x74, 0x61]).isArray = false := by
              have hKeyData : ([0x64, 0x61, 0x74, 0x61] : List UInt16) = utf16 "data" := by decide
              rw [hKeyData]
              rw [← hErrModel]
              exact hDataNotArr
            let dataModel := (Unknown.object errEntries).get [0x64, 0x61, 0x74, 0x61]
            cases hCodeModel : (Unknown.object errEntries).get [0x63, 0x6F, 0x64, 0x65] with
            | foreign _ => rw [hCodeModel] at hCodeNF; exact False.elim hCodeNF
            | «undefined» =>
              iunfold unknownAt at Hcode; icases Hcode with %rfl
              wp_pures; imodintro; iapply Hpost; ileft
              iexists il_val(undefined), none
              isplitr; · ipureintro; rfl
              isplitr; · simp only [nullable]; ipureintro; trivial
              · ipureintro; intro _ hEq; cases hEq
            | «null» =>
              iunfold unknownAt at Hcode; icases Hcode with %rfl
              wp_pures; imodintro; iapply Hpost; ileft
              iexists il_val(undefined), none
              isplitr; · ipureintro; rfl
              isplitr; · simp only [nullable]; ipureintro; trivial
              · ipureintro; intro _ hEq; cases hEq
            | bool _ =>
              iunfold unknownAt at Hcode; icases Hcode with %rfl
              wp_pures; imodintro; iapply Hpost; ileft
              iexists il_val(undefined), none
              isplitr; · ipureintro; rfl
              isplitr; · simp only [nullable]; ipureintro; trivial
              · ipureintro; intro _ hEq; cases hEq
            | string _ =>
              iunfold unknownAt at Hcode; icases Hcode with %rfl
              wp_pures; imodintro; iapply Hpost; ileft
              iexists il_val(undefined), none
              isplitr; · ipureintro; rfl
              isplitr; · simp only [nullable]; ipureintro; trivial
              · ipureintro; intro _ hEq; cases hEq
            | array _ =>
              iunfold unknownAt at Hcode; icases Hcode with ⟨%arrC, %arrV, %rfl, -⟩
              wp_pures; imodintro; iapply Hpost; ileft
              iexists il_val(undefined), none
              isplitr; · ipureintro; rfl
              isplitr; · simp only [nullable]; ipureintro; trivial
              · ipureintro; intro _ hEq; cases hEq
            | object _ =>
              iunfold unknownAt at Hcode; icases Hcode with ⟨%objC, %objV, ⟨%rfl, -⟩, -⟩
              wp_pures; imodintro; iapply Hpost; ileft
              iexists il_val(undefined), none
              isplitr; · ipureintro; rfl
              isplitr; · simp only [nullable]; ipureintro; trivial
              · ipureintro; intro _ hEq; cases hEq
            | number codeInt =>
              iunfold unknownAt at Hcode; icases Hcode with %rfl
              wp_pures
              wp_apply classifyRpcError.outcome.wp_alloc $$ [] with %outLoc ⟨HidOut, HcodeOut, HmsgOut, HdataOut⟩
              · itrivial
              wp_pures
              wp_store
              wp_pures
              -- Split on message type: string vs non-string
              have hMsgStep : ∃ msgResult : List UInt16, True := ⟨[], trivial⟩
              cases hMsgModel : (Unknown.object errEntries).get [0x6D, 0x65, 0x73, 0x73, 0x61, 0x67, 0x65] with
              | foreign _ => rw [hMsgModel] at hMsgNF; exact False.elim hMsgNF
              | string msgStr =>
                iunfold unknownAt at Hmsg; icases Hmsg with %rfl
                wp_pures
                wp_store
                wp_store
                wp_pures
                imod classifyRpcError.outcome.toPermCells permission $$ HidOut HcodeOut HmsgOut HdataOut Hdata with HoutcomeOwn
                imodintro
                iapply Hpost
                ileft
                iexists il_val(#(.loc outLoc)), some ⟨codeInt, msgStr, dataModel⟩
                isplitr; · ipureintro; rfl
                isplitl [HoutcomeOwn]
                · simp only [nullable]; iexact HoutcomeOwn
                · ipureintro; rintro _ ⟨⟩; exact ⟨hDataNF, hDataNotArr2⟩
              | «undefined» =>
                iunfold unknownAt at Hmsg; icases Hmsg with %rfl
                wp_pures; wp_store; wp_store; wp_pures
                imod classifyRpcError.outcome.toPermCells permission $$ HidOut HcodeOut HmsgOut HdataOut Hdata with HoutcomeOwn
                imodintro; iapply Hpost; ileft
                iexists il_val(#(.loc outLoc)), some ⟨codeInt, [], dataModel⟩
                isplitr; · ipureintro; rfl
                isplitl [HoutcomeOwn]; · simp only [nullable]; iexact HoutcomeOwn
                · ipureintro; rintro _ ⟨⟩; exact ⟨hDataNF, hDataNotArr2⟩
              | «null» =>
                iunfold unknownAt at Hmsg; icases Hmsg with %rfl
                wp_pures; wp_store; wp_store; wp_pures
                imod classifyRpcError.outcome.toPermCells permission $$ HidOut HcodeOut HmsgOut HdataOut Hdata with HoutcomeOwn
                imodintro; iapply Hpost; ileft
                iexists il_val(#(.loc outLoc)), some ⟨codeInt, [], dataModel⟩
                isplitr; · ipureintro; rfl
                isplitl [HoutcomeOwn]; · simp only [nullable]; iexact HoutcomeOwn
                · ipureintro; rintro _ ⟨⟩; exact ⟨hDataNF, hDataNotArr2⟩
              | bool _ =>
                iunfold unknownAt at Hmsg; icases Hmsg with %rfl
                wp_pures; wp_store; wp_store; wp_pures
                imod classifyRpcError.outcome.toPermCells permission $$ HidOut HcodeOut HmsgOut HdataOut Hdata with HoutcomeOwn
                imodintro; iapply Hpost; ileft
                iexists il_val(#(.loc outLoc)), some ⟨codeInt, [], dataModel⟩
                isplitr; · ipureintro; rfl
                isplitl [HoutcomeOwn]; · simp only [nullable]; iexact HoutcomeOwn
                · ipureintro; rintro _ ⟨⟩; exact ⟨hDataNF, hDataNotArr2⟩
              | number _ =>
                iunfold unknownAt at Hmsg; icases Hmsg with %rfl
                wp_pures; wp_store; wp_store; wp_pures
                imod classifyRpcError.outcome.toPermCells permission $$ HidOut HcodeOut HmsgOut HdataOut Hdata with HoutcomeOwn
                imodintro; iapply Hpost; ileft
                iexists il_val(#(.loc outLoc)), some ⟨codeInt, [], dataModel⟩
                isplitr; · ipureintro; rfl
                isplitl [HoutcomeOwn]; · simp only [nullable]; iexact HoutcomeOwn
                · ipureintro; rintro _ ⟨⟩; exact ⟨hDataNF, hDataNotArr2⟩
              | array _ =>
                iunfold unknownAt at Hmsg; icases Hmsg with ⟨%mC, %mV, %rfl, -⟩
                wp_pures; wp_store; wp_store; wp_pures
                imod classifyRpcError.outcome.toPermCells permission $$ HidOut HcodeOut HmsgOut HdataOut Hdata with HoutcomeOwn
                imodintro; iapply Hpost; ileft
                iexists il_val(#(.loc outLoc)), some ⟨codeInt, [], dataModel⟩
                isplitr; · ipureintro; rfl
                isplitl [HoutcomeOwn]; · simp only [nullable]; iexact HoutcomeOwn
                · ipureintro; rintro _ ⟨⟩; exact ⟨hDataNF, hDataNotArr2⟩
              | object _ =>
                iunfold unknownAt at Hmsg; icases Hmsg with ⟨%mC, %mV, ⟨%rfl, -⟩, -⟩
                wp_pures; wp_store; wp_store; wp_pures
                imod classifyRpcError.outcome.toPermCells permission $$ HidOut HcodeOut HmsgOut HdataOut Hdata with HoutcomeOwn
                imodintro; iapply Hpost; ileft
                iexists il_val(#(.loc outLoc)), some ⟨codeInt, [], dataModel⟩
                isplitr; · ipureintro; rfl
                isplitl [HoutcomeOwn]; · simp only [nullable]; iexact HoutcomeOwn
                · ipureintro; rintro _ ⟨⟩; exact ⟨hDataNF, hDataNotArr2⟩
      · wp_pures
        iapply wp_catch_post_throw
        imodintro
        wp_rec
        wp_pures
        imodintro
        iapply Hpost
        ileft
        iexists il_val(undefined), none
        isplitr; · ipureintro; rfl
        isplitr; · simp only [nullable]; ipureintro; trivial
        · ipureintro; intro _ hEq; cases hEq

theorem parseJsonRpcErrorBody.wp_proof (_h_parse : JSON.parse.spec (GF := GF)) :
    parseJsonRpcErrorBody.spec (GF := GF) :=
  parseJsonRpcErrorBody.wp_core

end

end McpProbeClassifier.src.client.probeClassifier
