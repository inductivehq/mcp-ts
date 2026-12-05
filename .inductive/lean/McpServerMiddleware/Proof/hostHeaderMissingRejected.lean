import McpServerMiddleware.Specgen
import McpServerMiddleware.TypeLemmas
import McpServerMiddleware.Models.OptionCells

open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript
open McpServerMiddleware McpServerMiddleware.src.server.middleware.hostHeaderValidation

theorem McpServerMiddleware.«a missing Host header is rejected with missing_host» :
    McpServerMiddleware.Specgen.«a missing Host header is rejected with missing_host» := by
  intro hlc GF _ _ permission hostHeader allowedHostnames allowedHostnames₀
  iintro %post ⟨HallowedHostnames, %hRequires⟩ Hpost
  simp only [Models.isMissingHeader] at hRequires
  wp_rec
  have hMissing : ∀ (header : Option (Option (List UInt16))), Models.isMissingHeader header →
      header = none ∨ header = some none ∨ header = some (some []) := fun _ h => h
  rcases hRequires with rfl | rfl | rfl <;>
  · wp_pures
    wp_apply HostHeaderValidationResult.false.wp_alloc $$ [] with %object ⟨HobjectId, Hok, HerrorCode, Hmessage, HhostHeader, Hhostname⟩
    · itrivial
    wp_pures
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
    ihave HhostHeader' := Models.cell_undefined_toNone _ _ $$ HhostHeader
    ihave Hhostname' := Models.cell_undefined_toNone _ _ $$ Hhostname
    imod HostHeaderValidationResult.false.toPermCells permission $$ HobjectId Hok HerrorCode %(Or.inl rfl) Hmessage HhostHeader' Hhostname' with Hresult
    imodintro
    iapply Hpost
    ileft
    iexists _
    iexists _
    iframe
    ipureintro
    exact ⟨rfl, _, _, _, rfl⟩
