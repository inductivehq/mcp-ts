import McpMiddlewareNode.TypeLemmas
import McpMiddlewareNode.Triple.src.middleware.originValidation.Triples.Defs
import McpMiddlewareNode.Spec.src.middleware.originValidation.originValidation
import McpMiddlewareNode.Triple.server.server.middleware.originValidation.Triples.Defs
import McpMiddlewareNode.Spec.server.server.middleware.originValidation.validateOriginHeader
import McpMiddlewareNode.Triple.IncomingHttpHeaders.Triples.Defs
import McpMiddlewareNode.Spec.IncomingHttpHeaders.origin
import McpMiddlewareNode.Triple.IncomingMessage.Triples.Defs
import McpMiddlewareNode.Spec.IncomingMessage.headers
import McpMiddlewareNode.Triple.ServerResponse.Triples.Defs
import McpMiddlewareNode.Spec.ServerResponse.writeHead_2
import McpMiddlewareNode.Triple.Writable.Triples.Defs
import McpMiddlewareNode.Spec.Writable.end_2
import InductiveLean.TypeScript.Standard.JSON.stringify

namespace McpMiddlewareNode.src.middleware.originValidation
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

set_option hygiene false in
/-- Completes a thrown `checkReference` branch inside `&exceptionDoThrows` for a 2-arg handler. -/
local macro "node_throw_leaf" : tactic => `(tactic| (
    wp_pures
    imodintro
    iapply HcallPost $$ %_ %(.inr _)
    isplitr
    · iapply callOutcome_inr
    · ipureintro
      trivial))

section
variable {hlc : HasLC} {GF : BundledGFunctors} [InductiveLangGS hlc GF]
variable [Impls]
local bi (IProp GF)

set_option linter.iris.dupNamespace false in
theorem originValidation.wp_proof
    (h_validateOriginHeader : server.server.middleware.originValidation.validateOriginHeader.spec (GF := GF))
    (h_origin : IncomingHttpHeaders.origin.spec (GF := GF))
    (h_headers : IncomingMessage.headers.spec (GF := GF))
    (h_writeHead_2 : ServerResponse.writeHead_2.spec (GF := GF))
    (h_end_2 : Writable.end_2.spec (GF := GF))
    (h_stringify : Standard.JSON.stringify.spec (GF := GF)) :
    originValidation.spec (GF := GF) := by
  intro allowedOriginHostnames allowedOriginHostnames₀
  iintro %post ⟨Harr, -⟩ Hpost
  ihave #Harr := Harr
  wp_rec
  wp_pures
  imodintro
  ispecialize Hpost $$ %_ %(fun _ _ _ => True)
  iapply Hpost
  isplitl [Harr]
  · iexact Harr
  isplitr
  · iunfold fnAtT2
    iunfold fnAtE2
    iapply (fnAt2_intro iprop(arrayAt allowedOriginHostnames Perm.frozen.dfrac strElem allowedOriginHostnames₀))
    · intro req req₀ res res₀
      iintro %callPost ⟨#Harr, %hReq, %hRes⟩ HcallPost
      subst hReq hRes
      wp_pures
      wp_apply (wp_checkReference_native req (some "headers") "get") $$ [] with %ref1 Href1
      · itrivial
      icases Href1 with (%hOk1 | ⟨%err1, %hErr1⟩)
      · obtain ⟨-, -, hRef1⟩ := hOk1
        subst hRef1
        wp_pures
        wp_apply (h_headers req) $$ [] with %headersVal -
        · ipureintro
          trivial
        wp_pures
        wp_apply (wp_checkReference_native headersVal (some "origin") "get") $$ [] with %ref2 Href2
        · itrivial
        icases Href2 with (%hOk2 | ⟨%err2, %hErr2⟩)
        · obtain ⟨-, -, hRef2⟩ := hOk2
          subst hRef2
          wp_pures
          wp_apply (h_origin headersVal) $$ [] with %hdrVal -
          · ipureintro
            trivial
          wp_pures
          have hOpt : optionVal il_val(undefined) (fun x => il_val(#(.str16 x))) hdrVal =
              optionVal il_val(undefined) (fun x => optionVal il_val(null) (fun x => il_val(#(.str16 x))) x) (hdrVal.map some) :=
            hdrVal.rec rfl (fun _ => rfl)
          rw [hOpt]
          wp_apply (h_validateOriginHeader .frozen (hdrVal.map some) allowedOriginHostnames allowedOriginHostnames₀) $$ [] with %valRes HvalRes
          · isplitl []
            · iexact Harr
            · ipureintro
              trivial
          icases HvalRes with (⟨%resVal, %resModel, %hRet, -, HresOwn, -⟩ | ⟨%thrown, %hThrow, -, -⟩)
          · subst hRet
            wp_pures
            cases resModel with
            | true =>
              iunfold server.server.middleware.originValidation.OriginValidationResult.own at HresOwn
              icases HresOwn with ⟨%resLoc, %hResLoc, -, Hok, -, -⟩
              subst hResLoc
              wp_pures
              wp_apply wp_checkReference_loc $$ [] with -
              · itrivial
              wp_pures
              wp_load
              wp_pures
              imodintro
              iapply HcallPost $$ %_ %(.inl true)
              isplitr
              · iapply callOutcome_inl
                ipureintro
                rfl
              · ipureintro
                trivial
            | false errorCode msg _ _ =>
              iunfold server.server.middleware.originValidation.OriginValidationResult.own at HresOwn
              icases HresOwn with ⟨%resLoc, %hResLoc, -, Hok, -, -, Hmessage, -, -⟩
              subst hResLoc
              wp_pures
              wp_apply wp_checkReference_loc $$ [] with -
              · itrivial
              wp_pures
              wp_load
              wp_pures
              wp_apply (wp_checkReference_native res (some "writeHead") "call") $$ [] with %ref3 Href3
              · itrivial
              icases Href3 with (%hOk3 | ⟨%err3, %hErr3⟩)
              · obtain ⟨-, -, hRef3⟩ := hOk3
                subst hRef3
                wp_pures
                wp_alloc headersLoc with HheadersCell
                imod pointsTo_persist $$ HheadersCell with #HheadersCell
                wp_pures
                wp_apply (h_writeHead_2 Unit (fun _ _ => iprop(True)) res 403 il_val(#(.loc headersLoc)) (.foreign il_val(#(.loc headersLoc)))) $$ [] with %whRet -
                · isplitl []
                  · iapply unknownAt_foreign
                  · ipureintro
                    trivial
                wp_pures
                wp_apply (wp_checkReference_native res (some "end") "call") $$ [] with %ref4 Href4
                · itrivial
                icases Href4 with (%hOk4 | ⟨%err4, %hErr4⟩)
                · obtain ⟨-, -, hRef4⟩ := hOk4
                  subst hRef4
                  wp_pures
                  wp_apply wp_checkReference_loc $$ [] with -
                  · itrivial
                  wp_pures
                  wp_load
                  wp_pures
                  let errEntries : List (List UInt16 × Unknown) :=
                    [(utf16 "code", .number (-32000)),
                     (utf16 "message", .string msg)]
                  wp_apply (wp_objectLit (GF := GF) (es := errEntries)
                    (ws := [il_val(#(.int (-32000))), il_val(#(.str16 msg))])
                    (by simp only [errEntries, List.map_cons, List.map_nil]; decide) ?_) $$ []
                  · rfl
                  · simp only [errEntries, List.map_cons, List.map_nil, unknownList, unknownAt]
                    itrivial
                  iintro %errLoc #HerrUnknown
                  wp_pures
                  let bodyEntries : List (List UInt16 × Unknown) :=
                    [(utf16 "jsonrpc", .string (utf16 "2.0")),
                     (utf16 "error", .object errEntries),
                     (utf16 "id", .null)]
                  wp_apply (wp_objectLit (GF := GF) (es := bodyEntries)
                    (ws := [il_val(#(.str16 (utf16 "2.0"))), il_val(#(.loc errLoc)), il_val(null)])
                    (by simp only [bodyEntries, List.map_cons, List.map_nil]; decide) ?_) $$ []
                  · rfl
                  · simp only [bodyEntries, List.map_cons, List.map_nil, unknownList]
                    isplitr
                    · iunfold unknownAt
                      itrivial
                    isplitl []
                    · iexact HerrUnknown
                    isplitr
                    · iunfold unknownAt
                      itrivial
                    · itrivial
                  iintro %bodyLoc #HbodyUnknown
                  wp_pures
                  have hStr := h_stringify il_val(#(.loc bodyLoc)) (.object bodyEntries) none il_val(undefined) .undefined
                  simp only [optionVal] at hStr
                  wp_apply hStr $$ [] with %jsonStr -
                  · isplitl []
                    · iexact HbodyUnknown
                    isplitr
                    · iunfold unknownAt
                      ipureintro
                      rfl
                    · ipureintro
                      refine ⟨?_, rfl, rfl⟩
                      simp only [bodyEntries, errEntries, JsonSafe, Json.entriesSafe, Json.valueSafe, Json.isIndexKey, Json.safeInt]
                      decide
                  wp_pures
                  wp_apply (h_end_2 res il_val(#(.str16 jsonStr)) (.string jsonStr) il_val(undefined) none) $$ [] with %endRet -
                  · isplitr
                    · iunfold unknownAt
                      ipureintro
                      rfl
                    isplitr
                    · unfold nullable
                      ipureintro
                      rfl
                    · ipureintro
                      trivial
                  wp_pures
                  imodintro
                  iapply HcallPost $$ %_ %(.inl false)
                  isplitr
                  · iapply callOutcome_inl
                    ipureintro
                    rfl
                  · ipureintro
                    trivial
                · obtain ⟨_, hRef4⟩ := hErr4
                  subst hRef4
                  node_throw_leaf
              · obtain ⟨_, hRef3⟩ := hErr3
                subst hRef3
                node_throw_leaf
          · subst hThrow
            node_throw_leaf
        · obtain ⟨_, hRef2⟩ := hErr2
          subst hRef2
          node_throw_leaf
      · obtain ⟨_, hRef1⟩ := hErr1
        subst hRef1
        node_throw_leaf
    · iexact Harr
  ipureintro
  trivial

end

end McpMiddlewareNode.src.middleware.originValidation
