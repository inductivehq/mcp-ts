import McpServerEventBus.TypeLemmas
import McpServerEventBus.Triple.src.server.serverEventBus.Triples.Defs
import McpServerEventBus.Spec.src.server.serverEventBus.listenFilterAccepts
import McpServerEventBus.Spec.Intent.Predicates

namespace McpServerEventBus.src.server.serverEventBus
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

section
variable {hlc : HasLC} {GF : BundledGFunctors} [InductiveLangGS hlc GF]
local bi (IProp GF)

theorem listenFilterAccepts.wp_core (permission : Perm) :
    listenFilterAccepts.triple (GF := GF) permission (fun _ => True)
      (fun post => McpServerEventBus.Intent.listenFilterAcceptsExactly post.old.filter post.old.event post.ret)
      (fun _ => False) := by
  intro filter filterModel event eventModel
  iintro %post ⟨Hfilter, Hevent, %hRequires⟩ Hpost
  wp_rec
  wp_pures
  cases eventModel with
  | tools_list_changed params =>
    unfold ServerEvent.own
    icases Hevent with ⟨%eventLoc, %hEvent, Hid, Hkind, Hparams⟩
    wp_pures
    subst hEvent
    wp_apply wp_checkReference_loc $$ [] with -
    · itrivial
    wp_pures
    wp_load
    wp_pures
    unfold «core-internal».types.types.SubscriptionFilter.own
    icases Hfilter with ⟨%filterLoc, %hFilter, HfilterId, HtoolsField, HpromptsField, HresourcesField, HsubscriptionsField⟩
    subst hFilter
    wp_apply wp_checkReference_loc $$ [] with -
    · itrivial
    wp_pures
    wp_load
    rcases hTools : filterModel.toolsListChanged with _ | (_ | _)
    all_goals
      simp only [optionVal]
      wp_pures
      imodintro
      iapply Hpost
      ileft
      iexists (decide (filterModel.toolsListChanged = some true))
      isplitr
      · ipureintro
        simp [hTools]
      isplitl [HfilterId HtoolsField HpromptsField HresourcesField HsubscriptionsField]
      · iexists filterLoc
        iframe
        ipureintro
        rfl
      isplitl [Hid Hkind Hparams]
      · iexists eventLoc
        iframe
        ipureintro
        rfl
      · ipureintro
        simp [Intent.listenFilterAcceptsExactly, hTools]
  | prompts_list_changed params =>
    unfold ServerEvent.own
    icases Hevent with ⟨%eventLoc, %hEvent, Hid, Hkind, Hparams⟩
    wp_pures
    subst hEvent
    wp_apply wp_checkReference_loc $$ [] with -
    · itrivial
    wp_pures
    wp_load
    wp_pures
    unfold «core-internal».types.types.SubscriptionFilter.own
    icases Hfilter with ⟨%filterLoc, %hFilter, HfilterId, HtoolsField, HpromptsField, HresourcesField, HsubscriptionsField⟩
    subst hFilter
    wp_apply wp_checkReference_loc $$ [] with -
    · itrivial
    wp_pures
    wp_load
    rcases hPrompts : filterModel.promptsListChanged with _ | (_ | _)
    all_goals
      simp only [optionVal]
      wp_pures
      imodintro
      iapply Hpost
      ileft
      iexists (decide (filterModel.promptsListChanged = some true))
      isplitr
      · ipureintro
        simp [hPrompts]
      isplitl [HfilterId HtoolsField HpromptsField HresourcesField HsubscriptionsField]
      · iexists filterLoc
        iframe
        ipureintro
        rfl
      isplitl [Hid Hkind Hparams]
      · iexists eventLoc
        iframe
        ipureintro
        rfl
      · ipureintro
        simp [Intent.listenFilterAcceptsExactly, hPrompts]
  | resources_list_changed params =>
    unfold ServerEvent.own
    icases Hevent with ⟨%eventLoc, %hEvent, Hid, Hkind, Hparams⟩
    wp_pures
    subst hEvent
    wp_apply wp_checkReference_loc $$ [] with -
    · itrivial
    wp_pures
    wp_load
    wp_pures
    unfold «core-internal».types.types.SubscriptionFilter.own
    icases Hfilter with ⟨%filterLoc, %hFilter, HfilterId, HtoolsField, HpromptsField, HresourcesField, HsubscriptionsField⟩
    subst hFilter
    wp_apply wp_checkReference_loc $$ [] with -
    · itrivial
    wp_pures
    wp_load
    rcases hResources : filterModel.resourcesListChanged with _ | (_ | _)
    all_goals
      simp only [optionVal]
      wp_pures
      imodintro
      iapply Hpost
      ileft
      iexists (decide (filterModel.resourcesListChanged = some true))
      isplitr
      · ipureintro
        simp [hResources]
      isplitl [HfilterId HtoolsField HpromptsField HresourcesField HsubscriptionsField]
      · iexists filterLoc
        iframe
        ipureintro
        rfl
      isplitl [Hid Hkind Hparams]
      · iexists eventLoc
        iframe
        ipureintro
        rfl
      · ipureintro
        simp [Intent.listenFilterAcceptsExactly, hResources]
  | resource_updated uri params =>
    unfold ServerEvent.own
    icases Hevent with ⟨%eventLoc, %hEvent, Hid, Hkind, HuriField, Hparams⟩
    wp_pures
    subst hEvent
    wp_apply wp_checkReference_loc $$ [] with -
    · itrivial
    wp_pures
    wp_load
    wp_pures
    unfold «core-internal».types.types.SubscriptionFilter.own
    icases Hfilter with ⟨%filterLoc, %hFilter, HfilterId, HtoolsField, HpromptsField, HresourcesField,
      ⟨%subscriptionsValue, HsubscriptionsField, Hsubscriptions⟩⟩
    subst hFilter
    wp_apply wp_checkReference_loc $$ [] with -
    · itrivial
    wp_pures
    wp_load
    wp_pures
    rcases hSubscriptions : filterModel.resourceSubscriptions with _ | subscriptions
    · simp only [nullable]
      icases Hsubscriptions with %hUndefined
      subst hUndefined
      wp_pures
      wp_pures
      imodintro
      iapply Hpost
      ileft
      iexists false
      isplitr
      · ipureintro
        rfl
      isplitl [HfilterId HtoolsField HpromptsField HresourcesField HsubscriptionsField]
      · iexists filterLoc
        isplitr
        · ipureintro
          rfl
        iframe
        ipureintro
        rfl
      isplitl [Hid Hkind HuriField Hparams]
      · iexists eventLoc
        iframe
        ipureintro
        rfl
      · ipureintro
        simp [Intent.listenFilterAcceptsExactly, hSubscriptions]
    · simp only [nullable, arrayElem]
      icases Hsubscriptions with ⟨%arrayLoc, %hArray, #Harray⟩
      subst hArray
      wp_pures
      wp_pures
      wp_apply wp_checkReference_loc $$ [] with -
      · itrivial
      wp_pures
      wp_load
      wp_pures
      wp_apply wp_checkReference_loc $$ [] with -
      · itrivial
      wp_pures
      wp_apply wp_checkReference_loc $$ [] with -
      · itrivial
      wp_pures
      wp_load
      wp_pures
      wp_apply (wp_arrayIncludes (κ := List UInt16) (location := arrayLoc) (fraction := DFrac.discard)
        (elementOwn := strElem) (models := subscriptions) uri) $$ [Harray] with -
      · iexact Harray
      wp_pures
      imodintro
      iapply Hpost
      ileft
      iexists (decide (uri ∈ subscriptions))
      isplitr
      · ipureintro
        simp
      isplitl [HfilterId HtoolsField HpromptsField HresourcesField HsubscriptionsField]
      · iexists filterLoc
        isplitr
        · ipureintro
          rfl
        iframe
        iexists arrayLoc
        isplitr
        · ipureintro
          rfl
        iexact Harray
      isplitl [Hid Hkind HuriField Hparams]
      · iexists eventLoc
        iframe
        ipureintro
        rfl
      · ipureintro
        simp [Intent.listenFilterAcceptsExactly, hSubscriptions]

theorem listenFilterAccepts.wp_proof :
    listenFilterAccepts.spec (GF := GF) := by
  intro permission filter filterModel event eventModel
  iintro %post ⟨Hfilter, Hevent, -⟩ Hpost
  iapply (listenFilterAccepts.wp_core (GF := GF) permission filter filterModel event eventModel) $$ [Hfilter Hevent]
  · isplitl [Hfilter]
    · iexact Hfilter
    · isplitl [Hevent]
      · iexact Hevent
      · ipureintro
        trivial
  iintro !> %outcome Houtcome
  iapply Hpost
  icases Houtcome with (⟨%ret, %hOutcome, Hfilter, Hevent, -⟩ | ⟨%thrown, %hOutcome, -, -, %hThrown⟩)
  · ileft
    iexists ret
    iframe Hfilter Hevent
    ipureintro
    exact hOutcome
  · exact absurd hThrown id

end

end McpServerEventBus.src.server.serverEventBus
