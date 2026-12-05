import McpServerMiddleware.TypeLemmas
import McpServerMiddleware.Triple.src.server.middleware.hostHeaderValidation.Triples.Defs
import McpServerMiddleware.Spec.src.server.middleware.hostHeaderValidation.validateHostHeader
import McpServerMiddleware.Triple.URL.Triples.Defs
import McpServerMiddleware.Spec.URL.hostname
import McpServerMiddleware.Spec.URL.new

namespace McpServerMiddleware.src.server.middleware.hostHeaderValidation
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

section
variable {hlc : HasLC} {GF : BundledGFunctors} [InductiveLangGS hlc GF]
variable [Impls]
local bi (IProp GF)

theorem validateHostHeader.wp_proof (h_hostname : URL.hostname.spec (GF := GF))
    (h_new : URL.new.spec (GF := GF)) :
    validateHostHeader.spec (GF := GF) := by
  intro permission hostHeader allowedHostnames allowedHostnames₀
  iintro %post ⟨Harray, %hRequires⟩ Hpost
  wp_rec
  wp_pures
  rcases hRequires with rfl | rfl | rfl <;>
  · simp only [optionVal_some, optionVal_none]
    wp_pures
    first
      | wp_bind (allocObj["ok", "errorCode", "message", "hostHeader", "hostname"])
      | (try simp only [Val.lit.injEq, reduceCtorEq, decide_false]
         wp_pures
         wp_bind (allocObj["ok", "errorCode", "message", "hostHeader", "hostname"]))
    wp_apply wp_allocObj _ (by decide) with %location Hobject
    · itrivial
    simp only [fieldCells]
    icases Hobject with ⟨Hid, Hok, Herr, Hmsg, Hhost, Hname, -⟩
    repeat wp_pure
    wp_store
    wp_pures
    wp_store
    wp_pures
    wp_store
    wp_pures
    wp_store
    wp_pures
    wp_store
    wp_pures
    imod cell_toPerm permission $$ Hid with Hid
    imod cell_toPerm permission $$ Hok with Hok
    imod cell_toPerm permission $$ Herr with Herr
    imod cell_toPerm permission $$ Hmsg with Hmsg
    imod cell_toPerm permission $$ Hhost with Hhost
    imod cell_toPerm permission $$ Hname with Hname
    imodintro
    iapply Hpost
    ileft
    iexists il_val(#(.loc location)),
      HostHeaderValidationResult.Model.false
        [0x6D, 0x69, 0x73, 0x73, 0x69, 0x6E, 0x67, 0x5F, 0x68, 0x6F, 0x73, 0x74]
        [0x4D, 0x69, 0x73, 0x73, 0x69, 0x6E, 0x67, 0x20, 0x48, 0x6F, 0x73, 0x74, 0x20, 0x68, 0x65, 0x61, 0x64, 0x65, 0x72]
        none none
    isplitl []
    · ipureintro
      rfl
    isplitl [Harray]
    · iexact Harray
    isplitl [Hid Hok Herr Hmsg Hhost Hname]
    · simp only [HostHeaderValidationResult.own]
      iexists location
      isplitl []
      · ipureintro
        rfl
      unfold objId
      simp only [optionVal_none]
      iframe Hid Hok Herr Hmsg Hhost Hname
      ipureintro
      trivial
    · ipureintro
      exact ⟨_, _, _, rfl⟩

end

end McpServerMiddleware.src.server.middleware.hostHeaderValidation
