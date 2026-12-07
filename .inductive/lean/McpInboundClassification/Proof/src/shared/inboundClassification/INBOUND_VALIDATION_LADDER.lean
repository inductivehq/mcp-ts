import McpInboundClassification.TypeLemmas
import McpInboundClassification.Triple.src.shared.inboundClassification.Triples.Defs
import McpInboundClassification.Spec.src.shared.inboundClassification.INBOUND_VALIDATION_LADDER
import McpInboundClassification.Spec.src.shared.inboundClassification.HEADER_MISMATCH_ERROR_CODE

namespace McpInboundClassification.src.shared.inboundClassification
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

section
variable {hlc : HasLC} {GF : BundledGFunctors} [InductiveLangGS hlc GF]
local bi (IProp GF)

private theorem rung_own_helper
    (rung : List UInt16) (order : Int) (evaluatedAt : List UInt16)
    (codes : List Int) (conformance : List (List UInt16)) (rationale : List UInt16)
    (hRung : InboundValidationRung.valid rung)
    (hEval : evaluatedAt = [0x65, 0x64, 0x67, 0x65] ∨
      evaluatedAt = [0x70, 0x72, 0x65, 0x2D, 0x64, 0x69, 0x73, 0x70, 0x61, 0x74, 0x63, 0x68] ∨
      evaluatedAt = [0x64, 0x69, 0x73, 0x70, 0x61, 0x74, 0x63, 0x68])
    {oLoc aCodes aConf : Loc} :
    objId (GF := GF) .exclusive oLoc -∗
    (oLoc .ₗ "rung") ↦ some il_val(#(.str16 rung)) -∗
    (oLoc .ₗ "order") ↦ some il_val(#(.int order)) -∗
    (oLoc .ₗ "evaluatedAt") ↦ some il_val(#(.str16 evaluatedAt)) -∗
    (oLoc .ₗ "codes") ↦ some il_val(#(.loc aCodes)) -∗
    arrayAt (GF := GF) aCodes Perm.frozen.dfrac intElem codes -∗
    (oLoc .ₗ "conformance") ↦ some il_val(#(.loc aConf)) -∗
    arrayAt (GF := GF) aConf Perm.frozen.dfrac strElem conformance -∗
    (oLoc .ₗ "rationale") ↦ some il_val(#(.str16 rationale)) -∗
    |==> InboundValidationRungDescriptor.own (GF := GF) .frozen il_val(#(.loc oLoc))
      ⟨rung, order, evaluatedAt, codes, conformance, rationale⟩ := by
  iintro H0 H1 H2 H3 H4 HA4 H5 HA5 H6
  unfold objId
  simp only [Perm.dfrac_exclusive]
  imod cell_toPerm Perm.frozen $$ H0 with H0
  imod cell_toPerm Perm.frozen $$ H1 with H1
  imod cell_toPerm Perm.frozen $$ H2 with H2
  imod cell_toPerm Perm.frozen $$ H3 with H3
  imod cell_toPerm Perm.frozen $$ H4 with H4
  imod cell_toPerm Perm.frozen $$ H5 with H5
  imod cell_toPerm Perm.frozen $$ H6 with H6
  iunfold InboundValidationRungDescriptor.own
  iunfold objId
  imodintro
  iexists oLoc
  isplitr; · ipureintro; rfl
  isplitl [H0]; · iexact H0
  isplitl [H1]; · iexact H1
  isplitr; · ipureintro; exact hRung
  isplitl [H2]; · iexact H2
  isplitl [H3]; · iexact H3
  isplitr; · ipureintro; exact hEval
  isplitl [H4 HA4]
  · iexists aCodes
    isplitl [H4]
    · iexact H4
    · iexact HA4
  isplitl [H5 HA5]
  · iexists aConf
    isplitl [H5]
    · iexact H5
    · iexact HA5
  iexact H6

private theorem rung1_wp :
    {{ True }}
      il(let o₁ := allocObj["rung", "order", "evaluatedAt", "codes", "conformance", "rationale"];
        (o₁ .ₗ utf16("rung")) ← utf16("http-method");
        (o₁ .ₗ utf16("order")) ← #(.int 1);
        (o₁ .ₗ utf16("evaluatedAt")) ← utf16("edge");
        (o₁ .ₗ utf16("codes")) ← ref(list(#(.int (-32000))));
        (o₁ .ₗ utf16("conformance")) ← ref(list());
        (o₁ .ₗ utf16("rationale")) ← utf16("The modern era is POST-only; GET/DELETE are body-less 2025-era session operations and are method-routed to legacy ") ++ utf16("serving (405 when legacy serving is not configured), before any body is read.");
        o₁)
    {{ v, RET v; ∃ m, InboundValidationRungDescriptor.own (GF := GF) .frozen v m }} := by
  iintro %post _ Hpost; wp_pures
  wp_apply InboundValidationRungDescriptor.wp_alloc $$ [] with %l ⟨H0, H1, H2, H3, H4, H5, H6⟩; · itrivial
  wp_pures; wp_store; wp_store; wp_store; wp_pures
  wp_apply (wp_arrayLit [il_val(#(.int (-32000)))] (P := intElem) (ms := [(-32000 : Int)])) $$ [] with %c Hc
  · simp only [bigSepL2, intElem, valueElem]; isplitr <;> itrivial
  imod arrayAt_toPerm Perm.frozen $$ Hc with #Hc; wp_store; wp_pures
  wp_apply (wp_arrayLit [] (P := strElem) (ms := [])) $$ [] with %k Hk
  · simp only [bigSepL2]; itrivial
  imod arrayAt_toPerm Perm.frozen $$ Hk with #Hk; wp_store; wp_store
  imod (rung_own_helper _ _ _ _ _ _ (by unfold InboundValidationRung.valid; decide) (by decide)) $$ H0 H1 H2 H3 H4 Hc H5 Hk H6 with Hown
  imodintro; iapply Hpost; iexists _; iexact Hown

private theorem rung2_wp :
    {{ True }}
      il(let o₂ := allocObj["rung", "order", "evaluatedAt", "codes", "conformance", "rationale"];
        (o₂ .ₗ utf16("rung")) ← utf16("jsonrpc-shape");
        (o₂ .ₗ utf16("order")) ← #(.int 2);
        (o₂ .ₗ utf16("evaluatedAt")) ← utf16("edge");
        (o₂ .ₗ utf16("codes")) ← ref(list(#(.int (-32600))));
        (o₂ .ₗ utf16("conformance")) ← ref(list(utf16("server-stateless")));
        (o₂ .ₗ utf16("rationale")) ← utf16("The body must be a JSON-RPC request or notification: posted responses and batch arrays containing a modern or ") ++ utf16("invalid element are rejected before classification (element-wise batch rule); all-legacy arrays stay legacy traffic.");
        o₂)
    {{ v, RET v; ∃ m, InboundValidationRungDescriptor.own (GF := GF) .frozen v m }} := by
  iintro %post _ Hpost; wp_pures
  wp_apply InboundValidationRungDescriptor.wp_alloc $$ [] with %l ⟨H0, H1, H2, H3, H4, H5, H6⟩; · itrivial
  wp_pures; wp_store; wp_store; wp_store; wp_pures
  wp_apply (wp_arrayLit [il_val(#(.int (-32600)))] (P := intElem) (ms := [(-32600 : Int)])) $$ [] with %c Hc
  · simp only [bigSepL2, intElem, valueElem]; isplitr <;> itrivial
  imod arrayAt_toPerm Perm.frozen $$ Hc with #Hc; wp_store; wp_pures
  wp_apply (wp_arrayLit [il_val(utf16("server-stateless"))] (P := strElem) (ms := [utf16 "server-stateless"])) $$ [] with %k Hk
  · simp only [bigSepL2, strElem, valueElem]; isplitr
    · ipureintro; simp [utf16]
    · itrivial
  imod arrayAt_toPerm Perm.frozen $$ Hk with #Hk; wp_store; wp_store
  imod (rung_own_helper _ _ _ _ _ _ (by unfold InboundValidationRung.valid; decide) (by decide)) $$ H0 H1 H2 H3 H4 Hc H5 Hk H6 with Hown
  imodintro; iapply Hpost; iexists _; iexact Hown

private theorem rung3_wp (wp_HEADER_MISMATCH_ERROR_CODE : HEADER_MISMATCH_ERROR_CODE.spec (GF := GF)) :
    {{ True }}
      il(let o₃ := allocObj["rung", "order", "evaluatedAt", "codes", "conformance", "rationale"];
        (o₃ .ₗ utf16("rung")) ← utf16("era-classification");
        (o₃ .ₗ utf16("order")) ← #(.int 3);
        (o₃ .ₗ utf16("evaluatedAt")) ← utf16("edge");
        (o₃ .ₗ utf16("codes")) ← ref(list(&src.shared.inboundClassification.HEADER_MISMATCH_ERROR_CODE #(), #(.int (-32022))));
        (o₃ .ₗ utf16("conformance")) ← ref(list(utf16("server-stateless"), utf16("http-header-validation"), utf16("http-custom-header-server-validation")));
        (o₃ .ₗ utf16("rationale")) ← utf16("Body-primary era classification with the protocol-version header as a cross-check; a header/body disagreement is rejected ") ++ utf16("with -32020 (HeaderMismatch), and an envelope-less request on a modern-only endpoint is answered with the ") ++ utf16("unsupported-protocol-version error naming the supported revisions.");
        o₃)
    {{ v, RET v; ∃ m, InboundValidationRungDescriptor.own (GF := GF) .frozen v m }} := by
  iintro %post _ Hpost; wp_pures
  wp_apply InboundValidationRungDescriptor.wp_alloc $$ [] with %l ⟨H0, H1, H2, H3, H4, H5, H6⟩; · itrivial
  wp_pures; wp_store; wp_store; wp_store; wp_pures
  wp_apply wp_HEADER_MISMATCH_ERROR_CODE $$ [] with %hm ⟨%hHm, -⟩; · ipureintro; trivial
  subst hHm; wp_pures
  wp_apply (wp_arrayLit [il_val(#(.int (-32020))), il_val(#(.int (-32022)))] (P := intElem) (ms := [(-32020 : Int), (-32022 : Int)])) $$ [] with %c Hc
  · simp only [bigSepL2, intElem, valueElem]
    isplitr
    · itrivial
    isplitr <;> itrivial
  imod arrayAt_toPerm Perm.frozen $$ Hc with #Hc; wp_store; wp_pures
  wp_apply (wp_arrayLit [il_val(utf16("server-stateless")), il_val(utf16("http-header-validation")), il_val(utf16("http-custom-header-server-validation"))] (P := strElem) (ms := [utf16 "server-stateless", utf16 "http-header-validation", utf16 "http-custom-header-server-validation"])) $$ [] with %k Hk
  · simp only [bigSepL2, strElem, valueElem]
    isplitr
    · ipureintro; simp [utf16]
    isplitr
    · ipureintro; simp [utf16]
    isplitr
    · ipureintro; simp [utf16]
    · itrivial
  imod arrayAt_toPerm Perm.frozen $$ Hk with #Hk; wp_store; wp_store
  imod (rung_own_helper _ _ _ _ _ _ (by unfold InboundValidationRung.valid; decide) (by decide)) $$ H0 H1 H2 H3 H4 Hc H5 Hk H6 with Hown
  imodintro; iapply Hpost; iexists _; iexact Hown

private theorem rung4_wp :
    {{ True }}
      il(let o₄ := allocObj["rung", "order", "evaluatedAt", "codes", "conformance", "rationale"];
        (o₄ .ₗ utf16("rung")) ← utf16("envelope");
        (o₄ .ₗ utf16("order")) ← #(.int 4);
        (o₄ .ₗ utf16("evaluatedAt")) ← utf16("edge");
        (o₄ .ₗ utf16("codes")) ← ref(list(#(.int (-32602))));
        (o₄ .ₗ utf16("conformance")) ← ref(list(utf16("server-stateless")));
        (o₄ .ₗ utf16("rationale")) ← utf16("A present envelope claim with a malformed envelope — and a missing envelope on a request whose protocol-version header ") ++ utf16("names a modern revision — is an invalid-params rejection naming the offending or missing key(s); never a silent fall ") ++ utf16("back to legacy handling. This is the only place an invalid-params rejection maps to HTTP 400.");
        o₄)
    {{ v, RET v; ∃ m, InboundValidationRungDescriptor.own (GF := GF) .frozen v m }} := by
  iintro %post _ Hpost; wp_pures
  wp_apply InboundValidationRungDescriptor.wp_alloc $$ [] with %l ⟨H0, H1, H2, H3, H4, H5, H6⟩; · itrivial
  wp_pures; wp_store; wp_store; wp_store; wp_pures
  wp_apply (wp_arrayLit [il_val(#(.int (-32602)))] (P := intElem) (ms := [(-32602 : Int)])) $$ [] with %c Hc
  · simp only [bigSepL2, intElem, valueElem]; isplitr <;> itrivial
  imod arrayAt_toPerm Perm.frozen $$ Hc with #Hc; wp_store; wp_pures
  wp_apply (wp_arrayLit [il_val(utf16("server-stateless"))] (P := strElem) (ms := [utf16 "server-stateless"])) $$ [] with %k Hk
  · simp only [bigSepL2, strElem, valueElem]; isplitr
    · ipureintro; simp [utf16]
    · itrivial
  imod arrayAt_toPerm Perm.frozen $$ Hk with #Hk; wp_store; wp_store
  imod (rung_own_helper _ _ _ _ _ _ (by unfold InboundValidationRung.valid; decide) (by decide)) $$ H0 H1 H2 H3 H4 Hc H5 Hk H6 with Hown
  imodintro; iapply Hpost; iexists _; iexact Hown

private theorem rung5_wp :
    {{ True }}
      il(let o₅ := allocObj["rung", "order", "evaluatedAt", "codes", "conformance", "rationale"];
        (o₅ .ₗ utf16("rung")) ← utf16("method-registry");
        (o₅ .ₗ utf16("order")) ← #(.int 5);
        (o₅ .ₗ utf16("evaluatedAt")) ← utf16("dispatch");
        (o₅ .ₗ utf16("codes")) ← ref(list(#(.int (-32601))));
        (o₅ .ₗ utf16("conformance")) ← ref(list(utf16("server-stateless")));
        (o₅ .ₗ utf16("rationale")) ← utf16("Method existence outranks parameter validity: a method absent from the negotiated revision’s registry (or with no ") ++ utf16("handler installed) answers method-not-found before params or capabilities are looked at.");
        o₅)
    {{ v, RET v; ∃ m, InboundValidationRungDescriptor.own (GF := GF) .frozen v m }} := by
  iintro %post _ Hpost; wp_pures
  wp_apply InboundValidationRungDescriptor.wp_alloc $$ [] with %l ⟨H0, H1, H2, H3, H4, H5, H6⟩; · itrivial
  wp_pures; wp_store; wp_store; wp_store; wp_pures
  wp_apply (wp_arrayLit [il_val(#(.int (-32601)))] (P := intElem) (ms := [(-32601 : Int)])) $$ [] with %c Hc
  · simp only [bigSepL2, intElem, valueElem]; isplitr <;> itrivial
  imod arrayAt_toPerm Perm.frozen $$ Hc with #Hc; wp_store; wp_pures
  wp_apply (wp_arrayLit [il_val(utf16("server-stateless"))] (P := strElem) (ms := [utf16 "server-stateless"])) $$ [] with %k Hk
  · simp only [bigSepL2, strElem, valueElem]; isplitr
    · ipureintro; simp [utf16]
    · itrivial
  imod arrayAt_toPerm Perm.frozen $$ Hk with #Hk; wp_store; wp_store
  imod (rung_own_helper _ _ _ _ _ _ (by unfold InboundValidationRung.valid; decide) (by decide)) $$ H0 H1 H2 H3 H4 Hc H5 Hk H6 with Hown
  imodintro; iapply Hpost; iexists _; iexact Hown

private theorem rung6_wp :
    {{ True }}
      il(let o₆ := allocObj["rung", "order", "evaluatedAt", "codes", "conformance", "rationale"];
        (o₆ .ₗ utf16("rung")) ← utf16("request-params");
        (o₆ .ₗ utf16("order")) ← #(.int 6);
        (o₆ .ₗ utf16("evaluatedAt")) ← utf16("dispatch");
        (o₆ .ₗ utf16("codes")) ← ref(list(#(.int (-32602))));
        (o₆ .ₗ utf16("conformance")) ← ref(list());
        (o₆ .ₗ utf16("rationale")) ← utf16("Per-method params validation; emitted in-band by the dispatch layer (HTTP 200), never via the ladder status table.");
        o₆)
    {{ v, RET v; ∃ m, InboundValidationRungDescriptor.own (GF := GF) .frozen v m }} := by
  iintro %post _ Hpost; wp_pures
  wp_apply InboundValidationRungDescriptor.wp_alloc $$ [] with %l ⟨H0, H1, H2, H3, H4, H5, H6⟩; · itrivial
  wp_pures; wp_store; wp_store; wp_store; wp_pures
  wp_apply (wp_arrayLit [il_val(#(.int (-32602)))] (P := intElem) (ms := [(-32602 : Int)])) $$ [] with %c Hc
  · simp only [bigSepL2, intElem, valueElem]; isplitr <;> itrivial
  imod arrayAt_toPerm Perm.frozen $$ Hc with #Hc; wp_store; wp_pures
  wp_apply (wp_arrayLit [] (P := strElem) (ms := [])) $$ [] with %k Hk
  · simp only [bigSepL2]; itrivial
  imod arrayAt_toPerm Perm.frozen $$ Hk with #Hk; wp_store; wp_store
  imod (rung_own_helper _ _ _ _ _ _ (by unfold InboundValidationRung.valid; decide) (by decide)) $$ H0 H1 H2 H3 H4 Hc H5 Hk H6 with Hown
  imodintro; iapply Hpost; iexists _; iexact Hown

private theorem rung7_wp (wp_HEADER_MISMATCH_ERROR_CODE : HEADER_MISMATCH_ERROR_CODE.spec (GF := GF)) :
    {{ True }}
      il(let o₇ := allocObj["rung", "order", "evaluatedAt", "codes", "conformance", "rationale"];
        (o₇ .ₗ utf16("rung")) ← utf16("standard-header-validation");
        (o₇ .ₗ utf16("order")) ← #(.int 7);
        (o₇ .ₗ utf16("evaluatedAt")) ← utf16("pre-dispatch");
        (o₇ .ₗ utf16("codes")) ← ref(list(&src.shared.inboundClassification.HEADER_MISMATCH_ERROR_CODE #()));
        (o₇ .ₗ utf16("conformance")) ← ref(list(utf16("http-header-validation")));
        (o₇ .ₗ utf16("rationale")) ← utf16("SEP-2243 standard `MCP-Protocol-Version` / `Mcp-Method` / `Mcp-Name` headers — presence, sentinel decoding, and ") ++ utf16("`Mcp-Name` ↔ body cross-check — are validated by the HTTP entry on a modern-classified request after the ") ++ utf16("supported-revision gate and before dispatch. The spec requires `MCP-Protocol-Version` and `Mcp-Method` on every ") ++ utf16("modern *request* POST (`Mcp-Name` only for the methods that mirror `params.name` / `params.uri` / `params.taskId`, ") ++ utf16("see `MCP_NAME_HEADER_SOURCE`) and names them ") ++ utf16("in that order, so a request missing several is answered by the earliest. Notification POSTs are exempt: the ") ++ utf16("presence half runs on requests only, so a modern-enveloped notification is dispatched even with no standard ") ++ utf16("headers at all. The classifier’s own header-mismatch cells ") ++ utf16("(protocol-version, `Mcp-Method` mismatch) stay on the edge ") ++ utf16("`era-classification` rung; this rung carries the entry-layer presence/`Mcp-Name` half — including the missing ") ++ utf16("`MCP-Protocol-Version` cell, which cannot live on the edge rung without breaking body-primary classification. ") ++ utf16("Evaluated before the ") ++ utf16("capability gate, the factory call, and the `Mcp-Param-*` rung so a request that fails several rungs is answered by ") ++ utf16("the standard-header rung first. The documented order (after method-registry 5 and request-params 6) is NOT the ") ++ utf16("observed precedence: serveModern evaluates this rung immediately after the supported-revision gate, so a request ") ++ utf16("that also fails a dispatch rung is answered here before the dispatch rungs (5–6) are consulted.");
        o₇)
    {{ v, RET v; ∃ m, InboundValidationRungDescriptor.own (GF := GF) .frozen v m }} := by
  iintro %post _ Hpost; wp_pures
  wp_apply InboundValidationRungDescriptor.wp_alloc $$ [] with %l ⟨H0, H1, H2, H3, H4, H5, H6⟩; · itrivial
  wp_pures; wp_store; wp_store; wp_store; wp_pures
  wp_apply wp_HEADER_MISMATCH_ERROR_CODE $$ [] with %hm ⟨%hHm, -⟩; · ipureintro; trivial
  subst hHm; wp_pures
  wp_apply (wp_arrayLit [il_val(#(.int (-32020)))] (P := intElem) (ms := [(-32020 : Int)])) $$ [] with %c Hc
  · simp only [bigSepL2, intElem, valueElem]; isplitr <;> itrivial
  imod arrayAt_toPerm Perm.frozen $$ Hc with #Hc; wp_store; wp_pures
  wp_apply (wp_arrayLit [il_val(utf16("http-header-validation"))] (P := strElem) (ms := [utf16 "http-header-validation"])) $$ [] with %k Hk
  · simp only [bigSepL2, strElem, valueElem]; isplitr
    · ipureintro; simp [utf16]
    · itrivial
  imod arrayAt_toPerm Perm.frozen $$ Hk with #Hk; wp_store; wp_store
  imod (rung_own_helper _ _ _ _ _ _ (by unfold InboundValidationRung.valid; decide) (by decide)) $$ H0 H1 H2 H3 H4 Hc H5 Hk H6 with Hown
  imodintro; iapply Hpost; iexists _; iexact Hown

private theorem rung8_wp :
    {{ True }}
      il(let o₈ := allocObj["rung", "order", "evaluatedAt", "codes", "conformance", "rationale"];
        (o₈ .ₗ utf16("rung")) ← utf16("client-capabilities");
        (o₈ .ₗ utf16("order")) ← #(.int 8);
        (o₈ .ₗ utf16("evaluatedAt")) ← utf16("pre-dispatch");
        (o₈ .ₗ utf16("codes")) ← ref(list(#(.int (-32021))));
        (o₈ .ₗ utf16("conformance")) ← ref(list(utf16("server-stateless")));
        (o₈ .ₗ utf16("rationale")) ← utf16("The capability requirement is checked by the HTTP entry, pre-dispatch, against the validated envelope the ") ++ utf16("classifier produced — pinning the spec-mandated HTTP 400 independently of how dispatch- and handler-produced ") ++ utf16("errors are mapped. The documented order (after method resolution and params validation) is preserved observably ") ++ utf16("only while the requirement table is empty: once a served method gains a requirement entry, a request that is ") ++ utf16("missing the capability and would also fail a dispatch rung is answered by this gate first, so the entry must ") ++ utf16("consult the method registry before the gate if the documented precedence is to stay observable.");
        o₈)
    {{ v, RET v; ∃ m, InboundValidationRungDescriptor.own (GF := GF) .frozen v m }} := by
  iintro %post _ Hpost; wp_pures
  wp_apply InboundValidationRungDescriptor.wp_alloc $$ [] with %l ⟨H0, H1, H2, H3, H4, H5, H6⟩; · itrivial
  wp_pures; wp_store; wp_store; wp_store; wp_pures
  wp_apply (wp_arrayLit [il_val(#(.int (-32021)))] (P := intElem) (ms := [(-32021 : Int)])) $$ [] with %c Hc
  · simp only [bigSepL2, intElem, valueElem]; isplitr <;> itrivial
  imod arrayAt_toPerm Perm.frozen $$ Hc with #Hc; wp_store; wp_pures
  wp_apply (wp_arrayLit [il_val(utf16("server-stateless"))] (P := strElem) (ms := [utf16 "server-stateless"])) $$ [] with %k Hk
  · simp only [bigSepL2, strElem, valueElem]; isplitr
    · ipureintro; simp [utf16]
    · itrivial
  imod arrayAt_toPerm Perm.frozen $$ Hk with #Hk; wp_store; wp_store
  imod (rung_own_helper _ _ _ _ _ _ (by unfold InboundValidationRung.valid; decide) (by decide)) $$ H0 H1 H2 H3 H4 Hc H5 Hk H6 with Hown
  imodintro; iapply Hpost; iexists _; iexact Hown

private theorem rung9_wp (wp_HEADER_MISMATCH_ERROR_CODE : HEADER_MISMATCH_ERROR_CODE.spec (GF := GF)) :
    {{ True }}
      il(let o₉ := allocObj["rung", "order", "evaluatedAt", "codes", "conformance", "rationale"];
        (o₉ .ₗ utf16("rung")) ← utf16("param-header-validation");
        (o₉ .ₗ utf16("order")) ← #(.int 9);
        (o₉ .ₗ utf16("evaluatedAt")) ← utf16("pre-dispatch");
        (o₉ .ₗ utf16("codes")) ← ref(list(&src.shared.inboundClassification.HEADER_MISMATCH_ERROR_CODE #()));
        (o₉ .ₗ utf16("conformance")) ← ref(list(utf16("http-custom-header-server-validation")));
        (o₉ .ₗ utf16("rationale")) ← utf16("SEP-2243 `Mcp-Param-*` headers are validated against the named tool’s `x-mcp-header` declarations and the body ") ++ utf16("`arguments` after the tool registry is known and before dispatch reaches the handler; a missing/disagreeing/malformed ") ++ utf16("header is rejected 400 / -32020 with the same shape as the standard-header cross-checks. The documented order ") ++ utf16("(after method resolution and params validation) is preserved observably only when the body `arguments` would ") ++ utf16("otherwise validate: the check runs pre-dispatch, so a `tools/call` that fails BOTH this rung and a dispatch-time ") ++ utf16("rung (e.g. order-6 `request-params`, -32602) is answered by this gate first with 400 / -32020, not by the ") ++ utf16("earlier-ordered rung.");
        o₉)
    {{ v, RET v; ∃ m, InboundValidationRungDescriptor.own (GF := GF) .frozen v m }} := by
  iintro %post _ Hpost; wp_pures
  wp_apply InboundValidationRungDescriptor.wp_alloc $$ [] with %l ⟨H0, H1, H2, H3, H4, H5, H6⟩; · itrivial
  wp_pures; wp_store; wp_store; wp_store; wp_pures
  wp_apply wp_HEADER_MISMATCH_ERROR_CODE $$ [] with %hm ⟨%hHm, -⟩; · ipureintro; trivial
  subst hHm; wp_pures
  wp_apply (wp_arrayLit [il_val(#(.int (-32020)))] (P := intElem) (ms := [(-32020 : Int)])) $$ [] with %c Hc
  · simp only [bigSepL2, intElem, valueElem]; isplitr <;> itrivial
  imod arrayAt_toPerm Perm.frozen $$ Hc with #Hc; wp_store; wp_pures
  wp_apply (wp_arrayLit [il_val(utf16("http-custom-header-server-validation"))] (P := strElem) (ms := [utf16 "http-custom-header-server-validation"])) $$ [] with %k Hk
  · simp only [bigSepL2, strElem, valueElem]; isplitr
    · ipureintro; simp [utf16]
    · itrivial
  imod arrayAt_toPerm Perm.frozen $$ Hk with #Hk; wp_store; wp_store
  imod (rung_own_helper _ _ _ _ _ _ (by unfold InboundValidationRung.valid; decide) (by decide)) $$ H0 H1 H2 H3 H4 Hc H5 Hk H6 with Hown
  imodintro; iapply Hpost; iexists _; iexact Hown

theorem INBOUND_VALIDATION_LADDER.wp_proof
    (wp_HEADER_MISMATCH_ERROR_CODE : HEADER_MISMATCH_ERROR_CODE.spec (GF := GF)) :
    INBOUND_VALIDATION_LADDER.spec (GF := GF) := by
  iintro %post - Hpost
  wp_rec
  wp_apply rung1_wp $$ [] with %v1 ⟨%m1, H1⟩; · itrivial
  wp_apply rung2_wp $$ [] with %v2 ⟨%m2, H2⟩; · itrivial
  wp_apply (rung3_wp wp_HEADER_MISMATCH_ERROR_CODE) $$ [] with %v3 ⟨%m3, H3⟩; · itrivial
  wp_apply rung4_wp $$ [] with %v4 ⟨%m4, H4⟩; · itrivial
  wp_apply rung5_wp $$ [] with %v5 ⟨%m5, H5⟩; · itrivial
  wp_apply rung6_wp $$ [] with %v6 ⟨%m6, H6⟩; · itrivial
  wp_apply (rung7_wp wp_HEADER_MISMATCH_ERROR_CODE) $$ [] with %v7 ⟨%m7, H7⟩; · itrivial
  wp_apply rung8_wp $$ [] with %v8 ⟨%m8, H8⟩; · itrivial
  wp_apply (rung9_wp wp_HEADER_MISMATCH_ERROR_CODE) $$ [] with %v9 ⟨%m9, H9⟩; · itrivial
  wp_pures
  iapply wp_fupd
  wp_apply (wp_arrayLit [v1, v2, v3, v4, v5, v6, v7, v8, v9]
    (P := InboundValidationRungDescriptor.own .frozen)
    (ms := [m1, m2, m3, m4, m5, m6, m7, m8, m9])) $$ [H1 H2 H3 H4 H5 H6 H7 H8 H9] with %arrLoc Harr
  · simp only [bigSepL2]
    iframe H1 H2 H3 H4 H5 H6 H7 H8 H9
  imod arrayAt_toPerm Perm.frozen $$ Harr with Harr
  imodintro; iapply Hpost
  isplitl [Harr]
  · iexact Harr
  · ipureintro; trivial

end

end McpInboundClassification.src.shared.inboundClassification
