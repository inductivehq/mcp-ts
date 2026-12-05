import McpServerMiddleware.Specgen
import McpServerMiddleware.TypeLemmas
import McpServerMiddleware.Models.OptionCells

open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript
open McpServerMiddleware McpServerMiddleware.src.server.middleware.originValidation

theorem McpServerMiddleware.«an absent Origin header is allowed» :
    McpServerMiddleware.Specgen.«an absent Origin header is allowed» := by
  intro hlc GF _ _ permission originHeader allowedOriginHostnames allowedOriginHostnames₀
  iintro %post ⟨HallowedOrigins, %hRequires⟩ Hpost
  simp only [Models.isMissingHeader] at hRequires
  wp_rec
  rcases hRequires with rfl | rfl | rfl <;>
  · wp_pures
    wp_apply OriginValidationResult.true.wp_alloc $$ [] with %object ⟨HobjectId, Hok, Horigin, Hhostname⟩
    · itrivial
    wp_pures
    wp_store
    wp_pures
    wp_store
    wp_pures
    wp_store
    wp_pures
    ihave Horigin' := Models.cell_undefined_toNone _ _ $$ Horigin
    ihave Hhostname' := Models.cell_undefined_toNone _ _ $$ Hhostname
    imod OriginValidationResult.true.toPermCells permission $$ HobjectId Hok Horigin' Hhostname' with Hresult
    imodintro
    iapply Hpost
    ileft
    iexists _
    iexists _
    iframe
    ipureintro
    exact ⟨rfl, _, _, rfl⟩
