import McpServerEventBus.TypeLemmas
import McpServerEventBus.Triple.src.server.serverEventBus.Triples.Defs
import McpServerEventBus.Spec.src.server.serverEventBus.createServerNotifier
import InductiveLean.JsString

namespace McpServerEventBus.src.server.serverEventBus
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

section
variable {hlc : HasLC} {GF : BundledGFunctors} [InductiveLangGS hlc GF]
local bi (IProp GF)

private theorem finishNotifier
    {bus : Val} {busModel : ServerEventBus.Model}
    {notifierLoc : Loc} {wTools wPrompts wResources wUpdated : Val}
    (post : Val → IProp GF) :
    (∀ ret₁ retM₁,
      ServerEventBus.own (GF := GF) .frozen bus busModel ∗
        ServerNotifier.own (GF := GF) .frozen ret₁ retM₁ ∗
        ⌜createServerNotifier.ensures ⟨⟨busModel⟩, retM₁⟩⌝ -∗
      post ret₁) -∗
    objId (GF := GF) .exclusive notifierLoc -∗
    (notifierLoc .ₗ "toolsChanged") ↦ some wTools -∗
    (notifierLoc .ₗ "promptsChanged") ↦ some wPrompts -∗
    (notifierLoc .ₗ "resourcesChanged") ↦ some wResources -∗
    (notifierLoc .ₗ "resourceUpdated") ↦ some wUpdated -∗
    ServerEventBus.own (GF := GF) .frozen bus busModel -∗
    fnAtT0 (GF := GF) voidElem wTools (busModel.publish (.tools_list_changed none)) -∗
    fnAtT0 (GF := GF) voidElem wPrompts (busModel.publish (.prompts_list_changed none)) -∗
    fnAtT0 (GF := GF) voidElem wResources (busModel.publish (.resources_list_changed none)) -∗
    fnAtT1 strElem voidElem wUpdated (fun uri => busModel.publish (.resource_updated uri none)) -∗
    |={⊤}=> post il_val(#(.loc notifierLoc)) := by
  iintro Hpost Hid Htools Hprompts Hresources Hupdated #Hbus HtoolsFn HpromptsFn HresourcesFn HupdatedFn
  imod ServerNotifier.toPermCells .frozen (l := notifierLoc) $$
    Hid Htools HtoolsFn Hprompts HpromptsFn Hresources HresourcesFn Hupdated HupdatedFn with Hnotifier
  imodintro
  iapply Hpost
  isplitl []
  · iexact Hbus
  · isplitl [Hnotifier]
    · iexact Hnotifier
    · ipureintro
      exact ⟨rfl, rfl, rfl, fun _ => rfl⟩

theorem createServerNotifier.wp_proof :
    createServerNotifier.spec (GF := GF) := by
  intro bus busModel
  iintro %post ⟨#Hbus, _⟩ Hpost
  iunfold ServerEventBus.own at Hbus
  icases Hbus with ⟨%busLoc, %hBus, #HbusId, ⟨%publishFn, #HpublishCell, #HpublishFn⟩, ⟨%subscribeFn, #HsubscribeCell, #HsubscribeFn⟩⟩
  subst hBus
  wp_rec
  wp_pures
  wp_apply ServerNotifier.wp_alloc $$ [] with %notifierLoc ⟨HnotifierId, Htools, Hprompts, Hresources, Hupdated⟩
  · itrivial
  wp_pures
  wp_store
  wp_store
  wp_store
  wp_store
  wp_pures
  iapply (finishNotifier (GF := GF) post) $$ Hpost HnotifierId Htools Hprompts Hresources Hupdated
  · iunfold ServerEventBus.own
    unfold objId
    iexists busLoc
    isplitr
    · ipureintro
      rfl
    · isplitl []
      · iexact HbusId
      · isplitl []
        · iexists publishFn
          isplitl [] <;> first | iexact HpublishCell | iexact HpublishFn
        · iexists subscribeFn
          isplitl [] <;> first | iexact HsubscribeCell | iexact HsubscribeFn

  · simp only [fnAtT0, fnAtE0, fnAt0]
    isplitr
    · ipureintro
      exact ⟨_, _, _, rfl⟩
    iintro !> %callPost HcallPost
    wp_pures
    wp_apply wp_checkReference_loc $$ [] with -
    · itrivial
    wp_pures
    wp_load
    wp_pures
    wp_apply ServerEvent.tools_list_changed.wp_alloc $$ [] with %eventLoc ⟨HeventId, HeventKind, HeventParams⟩
    · itrivial
    wp_pures
    wp_store
    wp_store
    wp_pures
    have hNone : ⊢ nullable (GF := GF) il_val(undefined) unknownAt il_val(undefined) none := by
      simp [nullable]
      ipureintro
      trivial
    ihave #Hnone := hNone
    imod ServerEvent.tools_list_changed.toPermCells .frozen (l := eventLoc) (params := none) (w₂ := il_val(undefined)) $$
      HeventId HeventKind HeventParams Hnone with #Hevent
    wp_apply (wp_fnAtT1 (P := ServerEvent.own .frozen) (Q := voidElem) (f := publishFn)
      (a := il_val(#(.loc eventLoc))) (am := .tools_list_changed none) (R := busModel.publish)) $$
      [HpublishFn Hevent] with %outcome (⟨%resVal, %unitModel, %hOut, Hres⟩ | ⟨%thrownVal, %hOut⟩)
    · isplitl []
      · try simp only [fnAtT1, fnAtE1, fnAt1]
        iexact HpublishFn
      · iexact Hevent
    · obtain ⟨hOutcome, hRel⟩ := hOut
      subst hOutcome
      wp_pures
      imodintro
      iapply HcallPost
      isplitl [Hres]
      · iapply (callOutcome_inl (resultOwn := voidElem))
        iexact Hres
      · ipureintro
        exact hRel
    · obtain ⟨hOutcome, hRel⟩ := hOut
      subst hOutcome
      wp_pures
      imodintro
      iapply HcallPost
      isplitl []
      · iapply (callOutcome_inr (resultOwn := voidElem))
      · ipureintro
        exact hRel
  · simp only [fnAtT0, fnAtE0, fnAt0]
    isplitr
    · ipureintro
      exact ⟨_, _, _, rfl⟩
    iintro !> %callPost HcallPost
    wp_pures
    wp_apply wp_checkReference_loc $$ [] with -
    · itrivial
    wp_pures
    wp_load
    wp_pures
    wp_apply ServerEvent.prompts_list_changed.wp_alloc $$ [] with %eventLoc ⟨HeventId, HeventKind, HeventParams⟩
    · itrivial
    wp_pures
    wp_store
    wp_store
    wp_pures
    have hNone : ⊢ nullable (GF := GF) il_val(undefined) unknownAt il_val(undefined) none := by
      simp [nullable]
      ipureintro
      trivial
    ihave #Hnone := hNone
    imod ServerEvent.prompts_list_changed.toPermCells .frozen (l := eventLoc) (params := none) (w₂ := il_val(undefined)) $$
      HeventId HeventKind HeventParams Hnone with #Hevent
    wp_apply (wp_fnAtT1 (P := ServerEvent.own .frozen) (Q := voidElem) (f := publishFn)
      (a := il_val(#(.loc eventLoc))) (am := .prompts_list_changed none) (R := busModel.publish)) $$
      [HpublishFn Hevent] with %outcome (⟨%resVal, %unitModel, %hOut, Hres⟩ | ⟨%thrownVal, %hOut⟩)
    · isplitl []
      · try simp only [fnAtT1, fnAtE1, fnAt1]
        iexact HpublishFn
      · iexact Hevent
    · obtain ⟨hOutcome, hRel⟩ := hOut
      subst hOutcome
      wp_pures
      imodintro
      iapply HcallPost
      isplitl [Hres]
      · iapply (callOutcome_inl (resultOwn := voidElem))
        iexact Hres
      · ipureintro
        exact hRel
    · obtain ⟨hOutcome, hRel⟩ := hOut
      subst hOutcome
      wp_pures
      imodintro
      iapply HcallPost
      isplitl []
      · iapply (callOutcome_inr (resultOwn := voidElem))
      · ipureintro
        exact hRel
  · simp only [fnAtT0, fnAtE0, fnAt0]
    isplitr
    · ipureintro
      exact ⟨_, _, _, rfl⟩
    iintro !> %callPost HcallPost
    wp_pures
    wp_apply wp_checkReference_loc $$ [] with -
    · itrivial
    wp_pures
    wp_load
    wp_pures
    wp_apply ServerEvent.resources_list_changed.wp_alloc $$ [] with %eventLoc ⟨HeventId, HeventKind, HeventParams⟩
    · itrivial
    wp_pures
    wp_store
    wp_store
    wp_pures
    have hNone : ⊢ nullable (GF := GF) il_val(undefined) unknownAt il_val(undefined) none := by
      simp [nullable]
      ipureintro
      trivial
    ihave #Hnone := hNone
    imod ServerEvent.resources_list_changed.toPermCells .frozen (l := eventLoc) (params := none) (w₂ := il_val(undefined)) $$
      HeventId HeventKind HeventParams Hnone with #Hevent
    wp_apply (wp_fnAtT1 (P := ServerEvent.own .frozen) (Q := voidElem) (f := publishFn)
      (a := il_val(#(.loc eventLoc))) (am := .resources_list_changed none) (R := busModel.publish)) $$
      [HpublishFn Hevent] with %outcome (⟨%resVal, %unitModel, %hOut, Hres⟩ | ⟨%thrownVal, %hOut⟩)
    · isplitl []
      · try simp only [fnAtT1, fnAtE1, fnAt1]
        iexact HpublishFn
      · iexact Hevent
    · obtain ⟨hOutcome, hRel⟩ := hOut
      subst hOutcome
      wp_pures
      imodintro
      iapply HcallPost
      isplitl [Hres]
      · iapply (callOutcome_inl (resultOwn := voidElem))
        iexact Hres
      · ipureintro
        exact hRel
    · obtain ⟨hOutcome, hRel⟩ := hOut
      subst hOutcome
      wp_pures
      imodintro
      iapply HcallPost
      isplitl []
      · iapply (callOutcome_inr (resultOwn := voidElem))
      · ipureintro
        exact hRel
  · simp only [fnAtT1, fnAtE1, fnAt1]
    isplitr
    · ipureintro
      exact ⟨_, _, _, rfl⟩
    iintro !> %uriVal %uri %callPost %hUri HcallPost
    subst hUri
    wp_pures
    wp_apply wp_checkReference_loc $$ [] with -
    · itrivial
    wp_pures
    wp_load
    wp_pures
    wp_apply ServerEvent.resource_updated.wp_alloc $$ [] with %eventLoc ⟨HeventId, HeventKind, HeventUri, HeventParams⟩
    · itrivial
    wp_pures
    wp_store
    wp_store
    wp_store
    wp_pures
    have hNone : ⊢ nullable (GF := GF) il_val(undefined) unknownAt il_val(undefined) none := by
      simp [nullable]
      ipureintro
      trivial
    ihave #Hnone := hNone
    imod ServerEvent.resource_updated.toPermCells .frozen (l := eventLoc) (uri := uri) (params := none) (w₃ := il_val(undefined)) $$
      HeventId HeventKind HeventUri HeventParams Hnone with #Hevent
    wp_apply (wp_fnAtT1 (P := ServerEvent.own .frozen) (Q := voidElem) (f := publishFn)
      (a := il_val(#(.loc eventLoc))) (am := .resource_updated uri none) (R := busModel.publish)) $$
      [HpublishFn Hevent] with %outcome (⟨%resVal, %unitModel, %hOut, Hres⟩ | ⟨%thrownVal, %hOut⟩)
    · isplitl []
      · try simp only [fnAtT1, fnAtE1, fnAt1]
        iexact HpublishFn
      · iexact Hevent
    · obtain ⟨hOutcome, hRel⟩ := hOut
      subst hOutcome
      wp_pures
      imodintro
      iapply HcallPost
      isplitl [Hres]
      · iapply (callOutcome_inl (resultOwn := voidElem))
        iexact Hres
      · ipureintro
        exact hRel
    · obtain ⟨hOutcome, hRel⟩ := hOut
      subst hOutcome
      wp_pures
      imodintro
      iapply HcallPost
      isplitl []
      · iapply (callOutcome_inr (resultOwn := voidElem))
      · ipureintro
        exact hRel

end

end McpServerEventBus.src.server.serverEventBus
