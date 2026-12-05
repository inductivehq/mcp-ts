import McpServerMiddleware.TypeLemmas
import McpServerMiddleware.Triple.src.server.middleware.originValidation.Triples.Defs
import McpServerMiddleware.Spec.src.server.middleware.originValidation.validateOriginHeader
import McpServerMiddleware.Triple.URL.Triples.Defs
import McpServerMiddleware.Spec.URL.new
import McpServerMiddleware.Spec.URL.hostname
import McpServerMiddleware.Spec.URL.protocol

namespace McpServerMiddleware.src.server.middleware.originValidation
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

section
variable {hlc : HasLC} {GF : BundledGFunctors} [InductiveLangGS hlc GF]
variable [Impls]
local bi (IProp GF)

theorem validateOriginHeader.wp_proof (h_new : URL.new.spec (GF := GF))
    (h_hostname : URL.hostname.spec (GF := GF)) (h_protocol : URL.protocol.spec (GF := GF)) :
    validateOriginHeader.spec (GF := GF) := by
  intro permission originHeader allowedOriginHostnames allowedOriginHostnames₀
  iintro %post ⟨Harray, %hRequires⟩ Hpost
  wp_rec
  wp_pures
  rcases hRequires with rfl | rfl | rfl <;>
  · simp only [optionVal_some, optionVal_none]
    wp_pures
    first
      | wp_bind (allocObj["ok", "origin", "hostname"])
      | (try simp only [Val.lit.injEq, reduceCtorEq, decide_false]
         wp_pures
         wp_bind (allocObj["ok", "origin", "hostname"]))
    wp_apply wp_allocObj _ (by decide) with %location Hobject
    · itrivial
    simp only [fieldCells]
    icases Hobject with ⟨Hid, Hok, Horigin, Hhostname, -⟩
    repeat wp_pure
    wp_store
    wp_pures
    wp_store
    wp_pures
    wp_store
    wp_pures
    imod cell_toPerm permission $$ Hid with Hid
    imod cell_toPerm permission $$ Hok with Hok
    imod cell_toPerm permission $$ Horigin with Horigin
    imod cell_toPerm permission $$ Hhostname with Hhostname
    imodintro
    iapply Hpost
    ileft
    iexists il_val(#(.loc location)), OriginValidationResult.Model.true none none
    isplitl []
    · ipureintro
      rfl
    isplitl [Harray]
    · iexact Harray
    isplitl [Hid Hok Horigin Hhostname]
    · simp only [OriginValidationResult.own]
      iexists location
      isplitl []
      · ipureintro
        rfl
      unfold objId
      simp only [optionVal_none]
      iframe Hid Hok Horigin Hhostname
    · ipureintro
      exact ⟨_, _, rfl⟩

end

end McpServerMiddleware.src.server.middleware.originValidation
