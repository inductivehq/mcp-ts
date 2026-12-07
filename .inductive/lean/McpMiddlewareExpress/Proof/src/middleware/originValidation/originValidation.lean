import McpMiddlewareExpress.TypeLemmas
import McpMiddlewareExpress.Triple.src.middleware.originValidation.Triples.Defs
import McpMiddlewareExpress.Spec.src.middleware.originValidation.originValidation
import McpMiddlewareExpress.Triple.server.server.middleware.originValidation.Triples.Defs
import McpMiddlewareExpress.Spec.server.server.middleware.originValidation.validateOriginHeader
import McpMiddlewareExpress.Triple.IncomingHttpHeaders.Triples.Defs
import McpMiddlewareExpress.Spec.IncomingHttpHeaders.origin
import McpMiddlewareExpress.Triple.IncomingMessage.Triples.Defs
import McpMiddlewareExpress.Spec.IncomingMessage.headers
import McpMiddlewareExpress.Triple.Response.Triples.Defs
import McpMiddlewareExpress.Spec.Response.json
import McpMiddlewareExpress.Spec.Response.status
import McpMiddlewareExpress.Triple.NextFunction.Triples.Defs
import McpMiddlewareExpress.Spec.NextFunction.call_1

namespace McpMiddlewareExpress.src.middleware.originValidation
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

set_option hygiene false in
/-- Completes a thrown branch inside `&exceptionDoThrows` for a 3-arg Express handler. -/
local macro "express_throw_leaf" : tactic => `(tactic| (
    wp_pures
    imodintro
    iapply HcallPost $$ %_ %(.inr _)
    isplitr
    · iapply callOutcome_inr
    · ipureintro
      trivial))

set_option hygiene false in
/-- Completes a normal `undefined` return from `&exceptionDoThrows` for a 3-arg Express handler. -/
local macro "express_return_undef_leaf" : tactic => `(tactic| (
    wp_pures
    simp only [beq_self_eq_true]
    wp_pures
    imodintro
    iapply HcallPost $$ %_ %(.inl .undefined)
    isplitr
    · iapply callOutcome_inl
      unfold unknownAt
      ipureintro
      rfl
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
    (h_headers : IncomingMessage.headers.spec (GF := GF)) (h_json : Response.json.spec (GF := GF))
    (h_status : Response.status.spec (GF := GF)) (h_call_1 : NextFunction.call_1.spec (GF := GF)) :
    originValidation.spec (GF := GF) := by
  intro allowedOriginHostnames allowedOriginHostnames₀
  iintro %post ⟨Harr, -⟩ Hpost
  ihave #Harr := Harr
  wp_rec
  wp_pures
  imodintro
  ispecialize Hpost $$ %_ %(fun _ _ _ _ => True)
  iapply Hpost
  isplitl [Harr]
  · iexact Harr
  isplitr
  · iunfold fnAtT3
    iunfold fnAtE3
    iapply (fnAt3_intro iprop(arrayAt allowedOriginHostnames Perm.frozen.dfrac strElem allowedOriginHostnames₀))
    · intro req req₀ res res₀ next next₀
      iintro %callPost ⟨#Harr, %hReq, %hRes, %hNext⟩ HcallPost
      subst hReq hRes hNext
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
              wp_apply (h_call_1 next il_val(undefined) .undefined) $$ [] with -
              · isplitr
                · unfold unknownAt
                  ipureintro
                  rfl
                · ipureintro
                  trivial
              express_return_undef_leaf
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
              wp_apply (wp_checkReference_native res (some "status") "call") $$ [] with %ref3 Href3
              · itrivial
              icases Href3 with (%hOk3 | ⟨%err3, %hErr3⟩)
              · obtain ⟨-, -, hRef3⟩ := hOk3
                subst hRef3
                wp_pures
                wp_apply (h_status Unit Unit Int (fun _ _ => iprop(True)) (fun _ _ => iprop(True)) (valueElem fun m => il_val(#(.int m))) res il_val(#(.int 403)) 403) $$ [] with %statusRet -
                · isplitr
                  · unfold valueElem
                    ipureintro
                    rfl
                  · ipureintro
                    trivial
                wp_pures
                wp_apply (wp_checkReference_native statusRet (some "json") "call") $$ [] with %ref4 Href4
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
                  wp_alloc errLoc with HerrCell
                  imod pointsTo_persist $$ HerrCell with #HerrCell
                  wp_pures
                  wp_alloc bodyLoc with HbodyCell
                  imod pointsTo_persist $$ HbodyCell with #HbodyCell
                  wp_pures
                  wp_apply (h_json Unit Unit (fun _ _ => iprop(True)) (fun _ _ => iprop(True)) statusRet il_val(#(.loc bodyLoc)) (.foreign il_val(#(.loc bodyLoc)))) $$ [] with %jsonRet %jsonRetM ⟨-, -, -⟩
                  · isplitl []
                    · iapply unknownAt_foreign
                    · ipureintro
                      trivial
                  express_return_undef_leaf
                · obtain ⟨_, hRef4⟩ := hErr4
                  subst hRef4
                  express_throw_leaf
              · obtain ⟨_, hRef3⟩ := hErr3
                subst hRef3
                express_throw_leaf
          · subst hThrow
            express_throw_leaf
        · obtain ⟨_, hRef2⟩ := hErr2
          subst hRef2
          express_throw_leaf
      · obtain ⟨_, hRef1⟩ := hErr1
        subst hRef1
        express_throw_leaf
    · iexact Harr
  ipureintro
  trivial

end

end McpMiddlewareExpress.src.middleware.originValidation
