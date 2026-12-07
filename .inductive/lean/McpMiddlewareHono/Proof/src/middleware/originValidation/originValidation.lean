import McpMiddlewareHono.TypeLemmas
import McpMiddlewareHono.Triple.src.middleware.originValidation.Triples.Defs
import McpMiddlewareHono.Spec.src.middleware.originValidation.originValidation
import McpMiddlewareHono.Triple.server.server.middleware.originValidation.Triples.Defs
import McpMiddlewareHono.Spec.server.server.middleware.originValidation.validateOriginHeader
import McpMiddlewareHono.Triple.HonoRequest.Triples.Defs
import McpMiddlewareHono.Spec.HonoRequest.header_2
import McpMiddlewareHono.Triple.Context.Triples.Defs
import McpMiddlewareHono.Spec.Context.req
import McpMiddlewareHono.Spec.Context.json_1

namespace McpMiddlewareHono.src.middleware.originValidation
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

set_option hygiene false in
/-- Completes a thrown branch inside the async task body by rejecting the task's promise. -/
local macro "hono_throw_leaf" : tactic => `(tactic| (
    wp_pures
    wp_bind (&throwOutT _ _ _)
    iapply (wp_throwOutT_throw γ turn task _ I _) $$ Hlock Hlocked HI HcanYield))

set_option hygiene false in
/-- Finishes a normal task result `val` through `throwOutT` and the `#()`-to-`undefined` normalization. -/
local macro "hono_return_leaf" v:ident : tactic => `(tactic| (
    wp_pures
    wp_bind (&throwOutT _ _ _)
    iapply wp_throwOutT_return
    wp_pures
    by_cases hUnit : $v = il_val(#())
    · subst hUnit
      wp_pures
      simp only [beq_self_eq_true]
      wp_pures
      imodintro
      iframe Hlocked HI HcanYield
      iexists none
      ipureintro
      exact ⟨rfl, trivial⟩
    · have hSafe : Val.compareSafe $v il_val(#()) = true := by
        simp [Val.compareSafe, Val.isUnboxed, BaseLit.isUnboxed]
      have hNotVoidBeq : ($v == il_val(#())) = false := by simp [hUnit]
      wp_pures
      simp only [hNotVoidBeq]
      wp_pures
      imodintro
      iframe Hlocked HI HcanYield
      iexists (some $v)
      ipureintro
      exact ⟨rfl, trivial⟩))

section
variable {hlc : HasLC} {GF : BundledGFunctors} [InductiveLangGS hlc GF]
variable [Impls]
local bi (IProp GF)

set_option linter.iris.dupNamespace false in
theorem originValidation.wp_proof
    (h_validateOriginHeader : server.server.middleware.originValidation.validateOriginHeader.spec (GF := GF))
    (h_header_2 : HonoRequest.header_2.spec (GF := GF)) (h_req : Context.req.spec (GF := GF))
    (h_json_1 : Context.json_1.spec (GF := GF)) :
    originValidation.spec (GF := GF) := by
  intro I γ turn allowedOriginHostnames allowedOriginHostnames₀
  iintro %post ⟨#Hlock, Hlocked, HI, Harr, -⟩ Hpost
  ihave #Harr := Harr
  wp_rec
  wp_pures
  imodintro
  ispecialize Hpost $$ %_ %(fun _ _ _ => True)
  iapply Hpost
  iframe Hlocked HI
  isplitl [Harr]
  · iexact Harr
  isplitr
  · iunfold fnAtWT2
    iunfold fnAtWE2
    iapply (fnAtW2_intro iprop(isLock γ turn I ∗ arrayAt allowedOriginHostnames Perm.frozen.dfrac strElem allowedOriginHostnames₀))
    · intro c c₀ next next₀
      iintro %callPost ⟨⟨#Hlock, #Harr⟩, ⟨Hlocked, HI⟩, %hc, #Hnext⟩ HcallPost
      subst hc
      wp_pures
      let valuePost : Val → IProp GF :=
        fun ρ => iprop(∃ α, (valueElem fun m => optionVal il_val(undefined) (fun x => x) m) ρ α ∗ ⌜True⌝)
      wp_apply (wp_asyncT γ turn _ I iprop(True) valuePost) $$ Hlock Hlocked HI
      · iintro %task Hlocked HI Howes
        ihave HcanYield := canYield_of_owesTurn γ I task $$ Howes
        wp_pures
        wp_apply (wp_checkReference_native c (some "req") "get") $$ [] with %ref1 Href1
        · itrivial
        icases Href1 with (%hOk1 | ⟨%err1, %hErr1⟩)
        · obtain ⟨-, -, hRef1⟩ := hOk1
          subst hRef1
          wp_pures
          wp_apply (h_req Unit Unit Unit (fun _ _ => iprop(True)) (fun _ _ => iprop(True)) (fun _ _ => iprop(True)) c) $$ [] with %reqVal -
          · ipureintro
            trivial
          wp_pures
          wp_apply (wp_checkReference_native reqVal (some "header") "call") $$ [] with %ref2 Href2
          · itrivial
          icases Href2 with (%hOk2 | ⟨%err2, %hErr2⟩)
          · obtain ⟨-, -, hRef2⟩ := hOk2
            subst hRef2
            wp_pures
            wp_apply (h_header_2 Unit Unit (fun _ _ => iprop(True)) (fun _ _ => iprop(True)) reqVal [0x6F, 0x72, 0x69, 0x67, 0x69, 0x6E]) $$ [] with %hdrVal -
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
                wp_apply (wp_fnAtWT0 (F := iprop(locked γ ∗ I))) $$ [Hnext Hlocked HI] with %nextOutcome ⟨⟨Hlocked, HI⟩, (⟨%pNext, %pNextM, %⟨hNext, -⟩, HpendingNext⟩ | ⟨%thrownNext, %⟨hThrownNext, -⟩⟩)⟩
                · iframe Hnext Hlocked HI
                · subst hNext
                  wp_pures
                  wp_apply (wp_awaitT γ turn task pNext I (fun ρ => iprop(∃ α, voidElem ρ α ∗ ⌜pNextM α⌝))) $$ [Hlocked HI HcanYield HpendingNext] with %awaited ⟨Hlocked, HI, HcanYield, -⟩
                  · iframe Hlock Hlocked HI HcanYield HpendingNext
                  hono_return_leaf awaited
                · subst hThrownNext
                  hono_throw_leaf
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
                wp_apply (wp_checkReference_native c (some "json") "call") $$ [] with %ref3 Href3
                · itrivial
                icases Href3 with (%hOk3 | ⟨%err3, %hErr3⟩)
                · obtain ⟨-, -, hRef3⟩ := hOk3
                  subst hRef3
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
                  have hJson := h_json_1 Unit Unit (fun _ _ => iprop(True)) (fun _ _ => iprop(True)) c il_val(#(.loc bodyLoc)) (.foreign il_val(#(.loc bodyLoc))) (some (403 : Int)) none
                  simp only [optionVal] at hJson
                  wp_apply hJson $$ [] with %jsonRet -
                  · isplitl []
                    · iapply unknownAt_foreign
                    · ipureintro
                      trivial
                  hono_return_leaf jsonRet
                · obtain ⟨_, hRef3⟩ := hErr3
                  subst hRef3
                  hono_throw_leaf
            · subst hThrow
              hono_throw_leaf
          · obtain ⟨_, hRef2⟩ := hErr2
            subst hRef2
            hono_throw_leaf
        · obtain ⟨_, hRef1⟩ := hErr1
          subst hRef1
          hono_throw_leaf
      · iintro %promise Hlocked HI - Hpending
        wp_pures
        imodintro
        iapply HcallPost $$ %_ %(.inl (fun _ => True))
        iframe Hlocked HI
        isplitl [Hpending]
        · iapply callOutcome_inl
          iexact Hpending
        · ipureintro
          trivial
    · isplit <;> first | iexact Hlock | iexact Harr
  ipureintro
  trivial

end

end McpMiddlewareHono.src.middleware.originValidation
