import McpServerEventBus.TypeLemmas
import McpServerEventBus.Triple.src.server.serverEventBus.Triples.Defs
import McpServerEventBus.Spec.src.server.serverEventBus.honoredSubset
import McpServerEventBus.Spec.Intent.Predicates

namespace McpServerEventBus.src.server.serverEventBus
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

section
variable {hlc : HasLC} {GF : BundledGFunctors} [InductiveLangGS hlc GF]
local bi (IProp GF)


/-- The value that `honoredSubset` computes for whether the tools list-changed flag is honored. -/
theorem honoredSubset.toolsListChangedAllowed (permission : Perm) (flagValue capabilities : Val)
    (requestedFlag : Option Bool) (capabilitiesModel : Option «core-internal».types.types.ServerCapabilities.Model)
    (hFlag : flagValue = optionVal il_val(undefined) (fun x => il_val(#(.bool x))) requestedFlag) :
    {{ nullable il_val(undefined) («core-internal».types.types.ServerCapabilities.own (GF := GF) permission)
        capabilities capabilitiesModel }}
      il(if &flagValue = #(.bool true) then
          (let r₆ := (&(il_val(λ bit, &exceptionDoThrows (return: injl(if &capabilities = undefined then #(.bool true) else bit = #(.bool true))))))
             (let t₅ := (if (if &capabilities = null then #(.bool true) else &capabilities = undefined) then
                  undefined
                else
                  !((&capabilities) .ₗ utf16("tools")));
              if (if t₅ = null then #(.bool true) else t₅ = undefined) then
                undefined
              else
                !(t₅ .ₗ utf16("listChanged")));
           match r₆ with
           | injl(t₆) => injl(t₆)
           | injr(e) => injr(e))
        else
          injl(#(.bool false)))
    {{ (result : Val), RET result;
      ∃ allowed : Bool, ⌜result = il_val(injl(#(.bool allowed)))⌝ ∗
        nullable il_val(undefined) («core-internal».types.types.ServerCapabilities.own (GF := GF) permission)
          capabilities capabilitiesModel ∗
        ⌜(allowed = true ↔ (requestedFlag = some true ∧
          Intent.capabilityAdvertised capabilitiesModel Intent.toolsListChangedDeclared))⌝ }} := by
  iintro %post Hcapabilities Hpost
  subst hFlag
  rcases requestedFlag with _ | (_ | _)
  · simp only [optionVal]
    wp_pures
    iapply Hpost
    iexists false
    iframe
    ipureintro
    simp
  · simp only [optionVal]
    wp_pures
    iapply Hpost
    iexists false
    iframe
    ipureintro
    simp
  · simp only [optionVal]
    wp_pures
    rcases capabilitiesModel with _ | capabilitiesModel
    · simp only [nullable]
      icases Hcapabilities with %hUndefined
      subst hUndefined
      iterate 3 (try wp_pures)
      iapply Hpost
      iexists true
      isplitr
      · ipureintro
        rfl
      isplitr
      · ipureintro
        rfl
      · ipureintro
        simp [Intent.capabilityAdvertised]
    · simp only [nullable]
      unfold «core-internal».types.types.ServerCapabilities.own
      icases Hcapabilities with ⟨%capabilitiesLoc, %hLoc, HcapabilitiesId, Hexperimental, Hlogging, Hcompletions,
        Hprompts, Hresources, ⟨%toolsValue, HselectedCell, Hselected⟩, Htasks, Hextensions⟩
      subst hLoc
      iterate 3 (try wp_pures)
      wp_load
      rcases hTools : capabilitiesModel.tools with _ | toolsModel
      · simp only [nullable]
        icases Hselected with %hUndefined
        subst hUndefined
        iterate 3 (try wp_pures)
        iapply Hpost
        iexists false
        isplitr
        · ipureintro
          rfl
        isplitl
        · iexists capabilitiesLoc
          iframe
          imodintro
          ipureintro
          exact ⟨rfl, rfl⟩
        · ipureintro
          simp [Intent.capabilityAdvertised, Intent.toolsListChangedDeclared, hTools]
      · simp only [nullable]
        unfold «core-internal».types.types.ServerCapabilities.tools.own objId
        icases Hselected with ⟨%toolsLoc, %hToolsLoc, #HselectedId, #HlistChanged⟩
        subst hToolsLoc
        iterate 3 (try wp_pures)
        wp_load
        rcases hListChanged : toolsModel.listChanged with _ | (_ | _)
        all_goals
          simp only [optionVal]
          iterate 3 (try wp_pures)
          iapply Hpost
          iexists (decide (toolsModel.listChanged = some true))
          isplitr
          · ipureintro
            simp [hListChanged]
          isplitl
          · iexists capabilitiesLoc
            iframe
            imodintro
            isplitr
            · ipureintro
              rfl
            iexists toolsLoc
            isplitr
            · ipureintro
              rfl
            iframe ∗ #
          · ipureintro
            simp [Intent.capabilityAdvertised, Intent.toolsListChangedDeclared, hTools, hListChanged]

/-- The value that `honoredSubset` computes for whether the prompts list-changed flag is honored. -/
theorem honoredSubset.promptsListChangedAllowed (permission : Perm) (flagValue capabilities : Val)
    (requestedFlag : Option Bool) (capabilitiesModel : Option «core-internal».types.types.ServerCapabilities.Model)
    (hFlag : flagValue = optionVal il_val(undefined) (fun x => il_val(#(.bool x))) requestedFlag) :
    {{ nullable il_val(undefined) («core-internal».types.types.ServerCapabilities.own (GF := GF) permission)
        capabilities capabilitiesModel }}
      il(if &flagValue = #(.bool true) then
          (let r₁₆ := (&(il_val(λ bit, &exceptionDoThrows (return: injl(if &capabilities = undefined then #(.bool true) else bit = #(.bool true))))))
             (let t₁₅ := (if (if &capabilities = null then #(.bool true) else &capabilities = undefined) then
                  undefined
                else
                  !((&capabilities) .ₗ utf16("prompts")));
              if (if t₁₅ = null then #(.bool true) else t₁₅ = undefined) then
                undefined
              else
                !(t₁₅ .ₗ utf16("listChanged")));
           match r₁₆ with
           | injl(t₁₆) => injl(t₁₆)
           | injr(e) => injr(e))
        else
          injl(#(.bool false)))
    {{ (result : Val), RET result;
      ∃ allowed : Bool, ⌜result = il_val(injl(#(.bool allowed)))⌝ ∗
        nullable il_val(undefined) («core-internal».types.types.ServerCapabilities.own (GF := GF) permission)
          capabilities capabilitiesModel ∗
        ⌜(allowed = true ↔ (requestedFlag = some true ∧
          Intent.capabilityAdvertised capabilitiesModel Intent.promptsListChangedDeclared))⌝ }} := by
  iintro %post Hcapabilities Hpost
  subst hFlag
  rcases requestedFlag with _ | (_ | _)
  · simp only [optionVal]
    wp_pures
    iapply Hpost
    iexists false
    iframe
    ipureintro
    simp
  · simp only [optionVal]
    wp_pures
    iapply Hpost
    iexists false
    iframe
    ipureintro
    simp
  · simp only [optionVal]
    wp_pures
    rcases capabilitiesModel with _ | capabilitiesModel
    · simp only [nullable]
      icases Hcapabilities with %hUndefined
      subst hUndefined
      iterate 3 (try wp_pures)
      iapply Hpost
      iexists true
      isplitr
      · ipureintro
        rfl
      isplitr
      · ipureintro
        rfl
      · ipureintro
        simp [Intent.capabilityAdvertised]
    · simp only [nullable]
      unfold «core-internal».types.types.ServerCapabilities.own
      icases Hcapabilities with ⟨%capabilitiesLoc, %hLoc, HcapabilitiesId, Hexperimental, Hlogging, Hcompletions, ⟨%promptsValue, HpromptsCell, Hselected⟩, Hresources, Htools, Htasks, Hextensions⟩
      subst hLoc
      iterate 3 (try wp_pures)
      wp_load
      rcases hPrompts : capabilitiesModel.prompts with _ | promptsModel
      · simp only [nullable]
        icases Hselected with %hUndefined
        subst hUndefined
        iterate 3 (try wp_pures)
        iapply Hpost
        iexists false
        isplitr
        · ipureintro
          rfl
        isplitl
        · iexists capabilitiesLoc
          iframe
          imodintro
          ipureintro
          exact ⟨rfl, rfl⟩
        · ipureintro
          simp [Intent.capabilityAdvertised, Intent.promptsListChangedDeclared, hPrompts]
      · simp only [nullable]
        unfold «core-internal».types.types.ServerCapabilities.prompts.own objId
        icases Hselected with ⟨%promptsLoc, %hPromptsLoc, #HselectedId, #HlistChanged⟩
        subst hPromptsLoc
        iterate 3 (try wp_pures)
        wp_load
        rcases hListChanged : promptsModel.listChanged with _ | (_ | _)
        all_goals
          simp only [optionVal]
          iterate 3 (try wp_pures)
          iapply Hpost
          iexists (decide (promptsModel.listChanged = some true))
          isplitr
          · ipureintro
            simp [hListChanged]
          isplitl
          · iexists capabilitiesLoc
            iframe
            imodintro
            isplitr
            · ipureintro
              rfl
            iexists promptsLoc
            isplitr
            · ipureintro
              rfl
            iframe ∗ #
          · ipureintro
            simp [Intent.capabilityAdvertised, Intent.promptsListChangedDeclared, hPrompts, hListChanged]

/-- The value that `honoredSubset` computes for whether the resources list-changed flag is honored. -/
theorem honoredSubset.resourcesListChangedAllowed (permission : Perm) (flagValue capabilities : Val)
    (requestedFlag : Option Bool) (capabilitiesModel : Option «core-internal».types.types.ServerCapabilities.Model)
    (hFlag : flagValue = optionVal il_val(undefined) (fun x => il_val(#(.bool x))) requestedFlag) :
    {{ nullable il_val(undefined) («core-internal».types.types.ServerCapabilities.own (GF := GF) permission)
        capabilities capabilitiesModel }}
      il(if &flagValue = #(.bool true) then
          (let r₂₆ := (&(il_val(λ bit, &exceptionDoThrows (return: injl(if &capabilities = undefined then #(.bool true) else bit = #(.bool true))))))
             (let t₂₅ := (if (if &capabilities = null then #(.bool true) else &capabilities = undefined) then
                  undefined
                else
                  !((&capabilities) .ₗ utf16("resources")));
              if (if t₂₅ = null then #(.bool true) else t₂₅ = undefined) then
                undefined
              else
                !(t₂₅ .ₗ utf16("listChanged")));
           match r₂₆ with
           | injl(t₂₆) => injl(t₂₆)
           | injr(e) => injr(e))
        else
          injl(#(.bool false)))
    {{ (result : Val), RET result;
      ∃ allowed : Bool, ⌜result = il_val(injl(#(.bool allowed)))⌝ ∗
        nullable il_val(undefined) («core-internal».types.types.ServerCapabilities.own (GF := GF) permission)
          capabilities capabilitiesModel ∗
        ⌜(allowed = true ↔ (requestedFlag = some true ∧
          Intent.capabilityAdvertised capabilitiesModel Intent.resourcesListChangedDeclared))⌝ }} := by
  iintro %post Hcapabilities Hpost
  subst hFlag
  rcases requestedFlag with _ | (_ | _)
  · simp only [optionVal]
    wp_pures
    iapply Hpost
    iexists false
    iframe
    ipureintro
    simp
  · simp only [optionVal]
    wp_pures
    iapply Hpost
    iexists false
    iframe
    ipureintro
    simp
  · simp only [optionVal]
    wp_pures
    rcases capabilitiesModel with _ | capabilitiesModel
    · simp only [nullable]
      icases Hcapabilities with %hUndefined
      subst hUndefined
      iterate 3 (try wp_pures)
      iapply Hpost
      iexists true
      isplitr
      · ipureintro
        rfl
      isplitr
      · ipureintro
        rfl
      · ipureintro
        simp [Intent.capabilityAdvertised]
    · simp only [nullable]
      unfold «core-internal».types.types.ServerCapabilities.own
      icases Hcapabilities with ⟨%capabilitiesLoc, %hLoc, HcapabilitiesId, Hexperimental, Hlogging, Hcompletions, Hprompts, ⟨%resourcesValue, HresourcesCell, Hselected⟩, Htools, Htasks, Hextensions⟩
      subst hLoc
      iterate 3 (try wp_pures)
      wp_load
      rcases hResources : capabilitiesModel.resources with _ | resourcesModel
      · simp only [nullable]
        icases Hselected with %hUndefined
        subst hUndefined
        iterate 3 (try wp_pures)
        iapply Hpost
        iexists false
        isplitr
        · ipureintro
          rfl
        isplitl
        · iexists capabilitiesLoc
          iframe
          imodintro
          ipureintro
          exact ⟨rfl, rfl⟩
        · ipureintro
          simp [Intent.capabilityAdvertised, Intent.resourcesListChangedDeclared, hResources]
      · simp only [nullable]
        unfold «core-internal».types.types.ServerCapabilities.resources.own objId
        icases Hselected with ⟨%resourcesLoc, %hResourcesLoc, #HselectedId, #Hsubscribe, #HlistChanged⟩
        subst hResourcesLoc
        iterate 3 (try wp_pures)
        wp_load
        rcases hListChanged : resourcesModel.listChanged with _ | (_ | _)
        all_goals
          simp only [optionVal]
          iterate 3 (try wp_pures)
          iapply Hpost
          iexists (decide (resourcesModel.listChanged = some true))
          isplitr
          · ipureintro
            simp [hListChanged]
          isplitl
          · iexists capabilitiesLoc
            iframe
            imodintro
            isplitr
            · ipureintro
              rfl
            iexists resourcesLoc
            isplitr
            · ipureintro
              rfl
            iframe ∗ #
          · ipureintro
            simp [Intent.capabilityAdvertised, Intent.resourcesListChangedDeclared, hResources, hListChanged]

/-- The value that `honoredSubset` computes for whether the resources subscribe flag is honored. -/
theorem honoredSubset.subscribeAllowed (permission : Perm) (capabilities : Val)
    (nonEmpty : Bool) (capabilitiesModel : Option «core-internal».types.types.ServerCapabilities.Model)
    :
    {{ nullable il_val(undefined) («core-internal».types.types.ServerCapabilities.own (GF := GF) permission)
        capabilities capabilitiesModel }}
      il(if #(.bool nonEmpty) then
          (let r₄₅ := (&(il_val(λ bit, &exceptionDoThrows (return: injl(if &capabilities = undefined then #(.bool true) else bit = #(.bool true))))))
             (let t₄₄ := (if (if &capabilities = null then #(.bool true) else &capabilities = undefined) then
                  undefined
                else
                  !((&capabilities) .ₗ utf16("resources")));
              if (if t₄₄ = null then #(.bool true) else t₄₄ = undefined) then
                undefined
              else
                !(t₄₄ .ₗ utf16("subscribe")));
           match r₄₅ with
           | injl(t₄₅) => injl(t₄₅)
           | injr(e) => injr(e))
        else
          injl(#(.bool false)))
    {{ (result : Val), RET result;
      ∃ allowed : Bool, ⌜result = il_val(injl(#(.bool allowed)))⌝ ∗
        nullable il_val(undefined) («core-internal».types.types.ServerCapabilities.own (GF := GF) permission)
          capabilities capabilitiesModel ∗
        ⌜(allowed = true ↔ (nonEmpty = true ∧
          Intent.capabilityAdvertised capabilitiesModel Intent.resourcesSubscribeDeclared))⌝ }} := by
  iintro %post Hcapabilities Hpost
  cases nonEmpty
  · iterate 3 (try wp_pures)
    iapply Hpost
    iexists false
    iframe
    ipureintro
    simp
  · iterate 3 (try wp_pures)
    rcases capabilitiesModel with _ | capabilitiesModel
    · simp only [nullable]
      icases Hcapabilities with %hUndefined
      subst hUndefined
      iterate 3 (try wp_pures)
      iapply Hpost
      iexists true
      isplitr
      · ipureintro
        rfl
      isplitr
      · ipureintro
        rfl
      · ipureintro
        simp [Intent.capabilityAdvertised]
    · simp only [nullable]
      unfold «core-internal».types.types.ServerCapabilities.own
      icases Hcapabilities with ⟨%capabilitiesLoc, %hLoc, HcapabilitiesId, Hexperimental, Hlogging, Hcompletions, Hprompts, ⟨%resourcesValue, HresourcesCell, Hselected⟩, Htools, Htasks, Hextensions⟩
      subst hLoc
      iterate 3 (try wp_pures)
      wp_load
      rcases hResources : capabilitiesModel.resources with _ | resourcesModel
      · simp only [nullable]
        icases Hselected with %hUndefined
        subst hUndefined
        iterate 3 (try wp_pures)
        iapply Hpost
        iexists false
        isplitr
        · ipureintro
          rfl
        isplitl
        · iexists capabilitiesLoc
          iframe
          imodintro
          ipureintro
          exact ⟨rfl, rfl⟩
        · ipureintro
          simp [Intent.capabilityAdvertised, Intent.resourcesSubscribeDeclared, hResources]
      · simp only [nullable]
        unfold «core-internal».types.types.ServerCapabilities.resources.own objId
        icases Hselected with ⟨%resourcesLoc, %hResourcesLoc, #HselectedId, #Hlisted, #Hsubscribe⟩
        subst hResourcesLoc
        iterate 3 (try wp_pures)
        wp_load
        rcases hSubscribe : resourcesModel.subscribe with _ | (_ | _)
        all_goals
          simp only [optionVal]
          iterate 3 (try wp_pures)
          iapply Hpost
          iexists (decide (resourcesModel.subscribe = some true))
          isplitr
          · ipureintro
            simp [hSubscribe]
          isplitl
          · iexists capabilitiesLoc
            iframe
            imodintro
            isplitr
            · ipureintro
              rfl
            iexists resourcesLoc
            isplitr
            · ipureintro
              rfl
            iframe ∗ #
          · ipureintro
            simp [Intent.capabilityAdvertised, Intent.resourcesSubscribeDeclared, hResources, hSubscribe]

/-- The value that `honoredSubset` computes for whether some resource subscriptions were requested. -/
theorem honoredSubset.subscriptionsRequested (permission : Perm) (requestedLoc : Loc) (subscriptionsValue : Val)
    (requestedSubscriptions : Option (List (List UInt16))) :
    {{ (requestedLoc .ₗ "resourceSubscriptions") ↦{permission.dfrac} some subscriptionsValue ∗
        nullable il_val(undefined) (arrayElem strElem) subscriptionsValue requestedSubscriptions }}
      il(if #(.bool (!decide (subscriptionsValue = il_val(undefined)))) then
          (let r₃₈ := (let t₃₅ := #(.loc requestedLoc);
            let r₃₆ := &checkReference t₃₅ &(referenceTypeError (some "resourceSubscriptions") "get");
            match r₃₆ with
            | injl(t₃₇) => injl(!(t₃₇ .ₗ utf16("resourceSubscriptions")))
            | injr(e) => injr(e));
           match r₃₈ with
           | injl(t₃₈) => let r₄₂ := (let t₃₉ := t₃₈;
              let r₄₀ := &checkReference t₃₉ &(referenceTypeError (some "length") "get");
              match r₄₀ with
              | injl(t₄₁) => injl(&arrayLength t₄₁)
              | injr(e) => injr(e));
             match r₄₂ with
             | injl(t₄₂) => injl(~(t₄₂ ≤ #(.int 0)))
             | injr(e) => injr(e)
           | injr(e) => injr(e))
        else
          injl(#(.bool false)))
    {{ (result : Val), RET result;
      ∃ nonEmpty : Bool, ⌜result = il_val(injl(#(.bool nonEmpty)))⌝ ∗
        (requestedLoc .ₗ "resourceSubscriptions") ↦{permission.dfrac} some subscriptionsValue ∗
        nullable il_val(undefined) (arrayElem strElem) subscriptionsValue requestedSubscriptions ∗
        ⌜(nonEmpty = true ↔ ∃ subscriptions, requestedSubscriptions = some subscriptions ∧ subscriptions ≠ [])⌝ }} := by
  iintro %post ⟨Hcell, Hsubscriptions⟩ Hpost
  rcases requestedSubscriptions with _ | subscriptions
  · simp only [nullable]
    icases Hsubscriptions with %hUndefined
    subst hUndefined
    iterate 3 (try wp_pures)
    iapply Hpost
    iexists false
    iframe
    ipureintro
    simp
  · simp only [nullable, arrayElem]
    icases Hsubscriptions with ⟨%arrayLoc, %hArray, #Harray⟩
    subst hArray
    iterate 3 (try wp_pures)
    wp_apply wp_checkReference_loc $$ [] with -
    · itrivial
    iterate 3 (try wp_pures)
    wp_load
    iterate 3 (try wp_pures)
    wp_apply wp_checkReference_loc $$ [] with -
    · itrivial
    iterate 3 (try wp_pures)
    wp_apply (wp_arrayLength (location := arrayLoc) (fraction := DFrac.discard) (elementOwn := strElem)
      (models := subscriptions)) $$ [Harray] with -
    · iexact Harray
    iterate 3 (try wp_pures)
    iapply Hpost
    iexists (decide (¬ subscriptions.length ≤ 0))
    isplitr
    · ipureintro
      simp
    isplitl [Hcell]
    · iexact Hcell
    isplitr
    · iexists arrayLoc
      isplitr
      · ipureintro
        rfl
      iexact Harray
    · ipureintro
      cases subscriptions <;> simp

theorem honoredSubset.subscriptionsAllowedIff {requestedSubscriptions : Option (List (List UInt16))}
    {capabilityAllowed : Prop} {nonEmpty allowed : Bool}
    (hNonEmpty : nonEmpty = true ↔ ∃ subscriptions, requestedSubscriptions = some subscriptions ∧ subscriptions ≠ [])
    (hAllowed : allowed = true ↔ (nonEmpty = true ∧ capabilityAllowed)) :
    allowed = true ↔ ∃ subscriptions, requestedSubscriptions = some subscriptions ∧ subscriptions ≠ [] ∧ capabilityAllowed := by
  constructor
  · intro hTrue
    obtain ⟨hNonEmptyTrue, hCapability⟩ := hAllowed.mp hTrue
    obtain ⟨subscriptions, hSome, hNotEmpty⟩ := hNonEmpty.mp hNonEmptyTrue
    exact ⟨subscriptions, hSome, hNotEmpty, hCapability⟩
  · rintro ⟨subscriptions, hSome, hNotEmpty, hCapability⟩
    exact hAllowed.mpr ⟨hNonEmpty.mpr ⟨subscriptions, hSome, hNotEmpty⟩, hCapability⟩

theorem honoredSubset.flagHonoredOfIte (requestedFlag : Option Bool) (allowed : Prop)
    [Decidable (requestedFlag = some true ∧ allowed)] :
    Intent.listChangedFlagHonored requestedFlag (if requestedFlag = some true ∧ allowed then some true else none) allowed := by
  unfold Intent.listChangedFlagHonored
  by_cases hAllowed : requestedFlag = some true ∧ allowed
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hAllowed)]
    exact ⟨fun _ => rfl, fun hNot => absurd hAllowed hNot⟩
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hAllowed)]
    exact ⟨fun hYes => absurd hYes hAllowed, fun _ => rfl⟩

theorem honoredSubset.narrowsOfCapabilities (requested : Intent.SubscriptionFilter)
    (capabilities : Option Intent.ServerCapabilities)
    [Decidable (requested.toolsListChanged = some true ∧
      Intent.capabilityAdvertised capabilities Intent.toolsListChangedDeclared)]
    [Decidable (requested.promptsListChanged = some true ∧
      Intent.capabilityAdvertised capabilities Intent.promptsListChangedDeclared)]
    [Decidable (requested.resourcesListChanged = some true ∧
      Intent.capabilityAdvertised capabilities Intent.resourcesListChangedDeclared)]
    [Decidable (∃ subscriptions, requested.resourceSubscriptions = some subscriptions ∧ subscriptions ≠ [] ∧
      Intent.capabilityAdvertised capabilities Intent.resourcesSubscribeDeclared)] :
    Intent.honoredSubsetNarrowsToCapabilities requested capabilities
      ⟨if requested.toolsListChanged = some true ∧ Intent.capabilityAdvertised capabilities Intent.toolsListChangedDeclared
          then some true else none,
        if requested.promptsListChanged = some true ∧ Intent.capabilityAdvertised capabilities Intent.promptsListChangedDeclared
          then some true else none,
        if requested.resourcesListChanged = some true ∧ Intent.capabilityAdvertised capabilities Intent.resourcesListChangedDeclared
          then some true else none,
        if (∃ subscriptions, requested.resourceSubscriptions = some subscriptions ∧ subscriptions ≠ [] ∧
            Intent.capabilityAdvertised capabilities Intent.resourcesSubscribeDeclared)
          then requested.resourceSubscriptions else none⟩ := by
  refine ⟨honoredSubset.flagHonoredOfIte _ _, honoredSubset.flagHonoredOfIte _ _,
    honoredSubset.flagHonoredOfIte _ _, ?_⟩
  unfold Intent.resourceSubscriptionsHonored
  by_cases hAllowed : ∃ subscriptions, requested.resourceSubscriptions = some subscriptions ∧ subscriptions ≠ [] ∧
      Intent.capabilityAdvertised capabilities Intent.resourcesSubscribeDeclared
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hAllowed)]
    constructor
    · intro subscriptions hSome _ _
      exact hSome
    · intro hNot
      exact absurd hAllowed hNot
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hAllowed)]
    constructor
    · intro subscriptions hSome hNotEmpty hCapability
      exact absurd ⟨subscriptions, hSome, hNotEmpty, hCapability⟩ hAllowed
    · intro _
      rfl

theorem honoredSubset.objIdOfCell (location : Loc) :
    (location ↦ some il_val(#(.int 0)) : IProp GF) ⊢ objId .exclusive location := by
  unfold objId
  simp only [Perm.dfrac_exclusive]
  exact .rfl

/-- The value that a honored list-changed flag cell holds. -/
abbrev honoredSubset.flagValue : Bool → Val
  | true => il_val(#(.bool true))
  | false => il_val(undefined)

/-- A honored list-changed flag cell, which holds `true` or `undefined`, holds the model flag. -/
theorem honoredSubset.flagCellConvert {P : Prop} [Decidable P] {allowed : Bool} (cell : Loc) (hAllowed : allowed = true ↔ P) :
    (cell ↦ some (honoredSubset.flagValue allowed) : IProp GF) ⊢
      cell ↦ some (optionVal il_val(undefined) (fun x => il_val(#(.bool x))) (if P then some true else none)) := by
  cases allowed
  · have hNot : ¬ P := fun hP => absurd (hAllowed.mpr hP) (by simp)
    simp [hNot, optionVal]
  · have hP : P := hAllowed.mp rfl
    simp [hP, optionVal]

/-- The cells of a subscription filter that `honoredSubset` only reads give back the filter. -/
theorem honoredSubset.requestedOwnIntro (permission : Perm) (requestedLoc : Loc)
    (requestedModel : «core-internal».types.types.SubscriptionFilter.Model) (subscriptionsValue : Val) :
    objId permission requestedLoc -∗
    (requestedLoc .ₗ "toolsListChanged") ↦{permission.dfrac}
      some (optionVal il_val(undefined) (fun x => il_val(#(.bool x))) requestedModel.toolsListChanged) -∗
    (requestedLoc .ₗ "promptsListChanged") ↦{permission.dfrac}
      some (optionVal il_val(undefined) (fun x => il_val(#(.bool x))) requestedModel.promptsListChanged) -∗
    (requestedLoc .ₗ "resourcesListChanged") ↦{permission.dfrac}
      some (optionVal il_val(undefined) (fun x => il_val(#(.bool x))) requestedModel.resourcesListChanged) -∗
    (requestedLoc .ₗ "resourceSubscriptions") ↦{permission.dfrac} some subscriptionsValue -∗
    nullable il_val(undefined) (arrayElem strElem) subscriptionsValue requestedModel.resourceSubscriptions -∗
    «core-internal».types.types.SubscriptionFilter.own (GF := GF) permission il_val(#(.loc requestedLoc))
      requestedModel := by
  iintro Hid Htools Hprompts Hresources Hcell Hsubscriptions
  unfold «core-internal».types.types.SubscriptionFilter.own
  iexists requestedLoc
  iframe
  ipureintro
  rfl

theorem honoredSubset.nullableSomeIntro {α : Type _} (ownership : Val → α → IProp GF) (value : Val) (model : α) :
    ownership value model ⊢ nullable il_val(undefined) ownership value (some model) := by
  simp only [nullable]
  exact .rfl

theorem honoredSubset.nullableOfMatch {α : Type _} (ownership : Val → α → IProp GF) (value : Val)
    (model : Option α) :
    (match model with
      | none => iprop(⌜value = il_val(undefined)⌝)
      | some model => ownership value model) ⊢ nullable il_val(undefined) ownership value model := by
  cases model <;> exact .rfl

/-- As `requestedOwnIntro`, for a filter that requested some resource subscriptions. -/
theorem honoredSubset.requestedOwnIntroSome (permission : Perm) (requestedLoc arrayLoc : Loc)
    (requestedModel : «core-internal».types.types.SubscriptionFilter.Model)
    (subscriptions : List (List UInt16))
    (hSubscriptions : requestedModel.resourceSubscriptions = some subscriptions) :
    objId permission requestedLoc -∗
    (requestedLoc .ₗ "toolsListChanged") ↦{permission.dfrac}
      some (optionVal il_val(undefined) (fun x => il_val(#(.bool x))) requestedModel.toolsListChanged) -∗
    (requestedLoc .ₗ "promptsListChanged") ↦{permission.dfrac}
      some (optionVal il_val(undefined) (fun x => il_val(#(.bool x))) requestedModel.promptsListChanged) -∗
    (requestedLoc .ₗ "resourcesListChanged") ↦{permission.dfrac}
      some (optionVal il_val(undefined) (fun x => il_val(#(.bool x))) requestedModel.resourcesListChanged) -∗
    (requestedLoc .ₗ "resourceSubscriptions") ↦{permission.dfrac} some il_val(#(.loc arrayLoc)) -∗
    (∃ location, ⌜il_val(#(.loc arrayLoc)) = il_val(#(.loc location))⌝ ∗
      arrayAt location DFrac.discard strElem subscriptions) -∗
    «core-internal».types.types.SubscriptionFilter.own (GF := GF) permission il_val(#(.loc requestedLoc))
      requestedModel := by
  iintro Hid Htools Hprompts Hresources Hcell Hsubscriptions
  unfold «core-internal».types.types.SubscriptionFilter.own
  iexists requestedLoc
  iframe
  iframe
  rw [hSubscriptions]
  simp only [nullable, arrayElem]
  isplitr
  · ipureintro
    first | rfl | trivial
  iexact Hsubscriptions

/-- The final state of `honoredSubset`: the honored filter has the narrowed model. -/
theorem honoredSubset.finish (permission : Perm) (requestedModel : «core-internal».types.types.SubscriptionFilter.Model)
    (capabilitiesModel : Option «core-internal».types.types.ServerCapabilities.Model)
    (capabilities requested honoredSubscriptionsValue : Val) (honoredLoc : Loc)
    {allowedTools allowedPrompts allowedResources : Bool}
    (hTools : allowedTools = true ↔ (requestedModel.toolsListChanged = some true ∧
      Intent.capabilityAdvertised capabilitiesModel Intent.toolsListChangedDeclared))
    (hPrompts : allowedPrompts = true ↔ (requestedModel.promptsListChanged = some true ∧
      Intent.capabilityAdvertised capabilitiesModel Intent.promptsListChangedDeclared))
    (hResources : allowedResources = true ↔ (requestedModel.resourcesListChanged = some true ∧
      Intent.capabilityAdvertised capabilitiesModel Intent.resourcesListChangedDeclared))
    (honoredSubscriptions : Option (List (List UInt16)))
    [Decidable (requestedModel.toolsListChanged = some true ∧
      Intent.capabilityAdvertised capabilitiesModel Intent.toolsListChangedDeclared)]
    [Decidable (requestedModel.promptsListChanged = some true ∧
      Intent.capabilityAdvertised capabilitiesModel Intent.promptsListChangedDeclared)]
    [Decidable (requestedModel.resourcesListChanged = some true ∧
      Intent.capabilityAdvertised capabilitiesModel Intent.resourcesListChangedDeclared)]
    [Decidable (∃ subscriptions, requestedModel.resourceSubscriptions = some subscriptions ∧ subscriptions ≠ [] ∧
      Intent.capabilityAdvertised capabilitiesModel Intent.resourcesSubscribeDeclared)]
    (hSubscriptions : honoredSubscriptions =
      if (∃ subscriptions, requestedModel.resourceSubscriptions = some subscriptions ∧ subscriptions ≠ [] ∧
        Intent.capabilityAdvertised capabilitiesModel Intent.resourcesSubscribeDeclared)
      then requestedModel.resourceSubscriptions else none) :
    honoredLoc ↦ some il_val(#(.int 0)) -∗
    (honoredLoc .ₗ "toolsListChanged") ↦ some (honoredSubset.flagValue allowedTools) -∗
    (honoredLoc .ₗ "promptsListChanged") ↦ some (honoredSubset.flagValue allowedPrompts) -∗
    (honoredLoc .ₗ "resourcesListChanged") ↦ some (honoredSubset.flagValue allowedResources) -∗
    (honoredLoc .ₗ "resourceSubscriptions") ↦ some honoredSubscriptionsValue -∗
    nullable il_val(undefined) (arrayElem strElem) honoredSubscriptionsValue honoredSubscriptions -∗
    «core-internal».types.types.SubscriptionFilter.own (GF := GF) permission requested requestedModel -∗
    nullable il_val(undefined) («core-internal».types.types.ServerCapabilities.own (GF := GF) permission)
      capabilities capabilitiesModel -∗
    |==> (∃ (ret : Val) (retModel : «core-internal».types.types.SubscriptionFilter.Model),
      ⌜il_val(injl(#(.loc honoredLoc))) = il_val(injl(&ret))⌝ ∗
      «core-internal».types.types.SubscriptionFilter.own (GF := GF) permission requested requestedModel ∗
      nullable il_val(undefined) («core-internal».types.types.ServerCapabilities.own (GF := GF) permission)
        capabilities capabilitiesModel ∗
      «core-internal».types.types.SubscriptionFilter.own (GF := GF) permission ret retModel ∗
      ⌜Intent.honoredSubsetNarrowsToCapabilities requestedModel capabilitiesModel retModel⌝) := by
  iintro Hid Htools Hprompts Hresources Hsubscriptions HsubscriptionsOwn Hrequested Hcapabilities
  ihave Hid := honoredSubset.objIdOfCell honoredLoc $$ Hid
  have hToolsCell := honoredSubset.flagCellConvert (GF := GF) (honoredLoc .ₗ "toolsListChanged") hTools
  have hPromptsCell := honoredSubset.flagCellConvert (GF := GF) (honoredLoc .ₗ "promptsListChanged") hPrompts
  have hResourcesCell := honoredSubset.flagCellConvert (GF := GF) (honoredLoc .ₗ "resourcesListChanged") hResources
  ihave Htools := hToolsCell $$ Htools
  ihave Hprompts := hPromptsCell $$ Hprompts
  ihave Hresources := hResourcesCell $$ Hresources
  subst hSubscriptions
  imod («core-internal».types.types.SubscriptionFilter.toPermCells permission (l := honoredLoc)) $$ Hid Htools Hprompts
    Hresources Hsubscriptions HsubscriptionsOwn with Hhonored
  imodintro
  iexists il_val(#(.loc honoredLoc))
  iexists _
  iframe
  ipureintro
  exact ⟨rfl, honoredSubset.narrowsOfCapabilities requestedModel capabilitiesModel⟩

open Classical in
theorem honoredSubset.wp_core (permission : Perm) :
    honoredSubset.triple (GF := GF) permission (fun _ => True)
      (fun post => McpServerEventBus.Intent.honoredSubsetNarrowsToCapabilities post.old.requested post.old.capabilities post.ret)
      (fun _ => False) := by
  intro requested requestedModel capabilities capabilitiesModel
  iintro %post ⟨Hrequested, Hcapabilities, %hRequires⟩ Hpost
  wp_rec
  wp_pures
  wp_apply wp_allocObj _ (by decide) $$ [] with %honoredLoc Hhonored
  · itrivial
  simp only [fieldCells]
  icases Hhonored with ⟨HhonoredId, HhonoredTools, HhonoredPrompts, HhonoredResources, HhonoredSubscriptions, -⟩
  wp_pures
  wp_store
  wp_store
  wp_store
  wp_store
  wp_pures
  unfold «core-internal».types.types.SubscriptionFilter.own
  icases Hrequested with ⟨%requestedLoc, %hRequested, HrequestedId, HrequestedTools, HrequestedPrompts,
    HrequestedResources, ⟨%subscriptionsValue, HrequestedSubscriptions, Hsubscriptions⟩⟩
  subst hRequested
  wp_apply wp_checkReference_loc $$ [] with -
  · itrivial
  iterate 3 (try wp_pures)
  wp_load
  iterate 3 (try wp_pures)
  wp_apply (honoredSubset.toolsListChangedAllowed permission _ capabilities requestedModel.toolsListChanged
    capabilitiesModel rfl) $$ [Hcapabilities] with %outcome ⟨%allowed, %hOutcome, Hcapabilities, %hToolsAllowed⟩
  · iexact Hcapabilities
  subst hOutcome
  iterate 3 (try wp_pures)
  cases allowed
  case' false => iterate 3 (try wp_pures)
  case' true =>
    iterate 3 (try wp_pures)
    wp_apply wp_checkReference_loc $$ [] with -
    · itrivial
    iterate 3 (try wp_pures)
    wp_store
    iterate 3 (try wp_pures)
  all_goals
    wp_apply wp_checkReference_loc $$ [] with -
    · itrivial
    iterate 3 (try wp_pures)
    wp_load
    iterate 3 (try wp_pures)
    wp_apply (honoredSubset.promptsListChangedAllowed permission _ capabilities requestedModel.promptsListChanged
      capabilitiesModel rfl) $$ [Hcapabilities] with %outcome ⟨%allowed, %hOutcome, Hcapabilities, %hPromptsAllowed⟩
    · iexact Hcapabilities
    subst hOutcome
    iterate 3 (try wp_pures)
    cases allowed
    case' false => iterate 3 (try wp_pures)
    case' true =>
      iterate 3 (try wp_pures)
      wp_apply wp_checkReference_loc $$ [] with -
      · itrivial
      iterate 3 (try wp_pures)
      wp_store
      iterate 3 (try wp_pures)
  all_goals
    wp_apply wp_checkReference_loc $$ [] with -
    · itrivial
    iterate 3 (try wp_pures)
    wp_load
    iterate 3 (try wp_pures)
    wp_apply (honoredSubset.resourcesListChangedAllowed permission _ capabilities requestedModel.resourcesListChanged
      capabilitiesModel rfl) $$ [Hcapabilities] with %outcome ⟨%allowed, %hOutcome, Hcapabilities, %hResourcesAllowed⟩
    · iexact Hcapabilities
    subst hOutcome
    iterate 3 (try wp_pures)
    cases allowed
    case' false => iterate 3 (try wp_pures)
    case' true =>
      iterate 3 (try wp_pures)
      wp_apply wp_checkReference_loc $$ [] with -
      · itrivial
      iterate 3 (try wp_pures)
      wp_store
      iterate 3 (try wp_pures)
  all_goals
    wp_apply wp_checkReference_loc $$ [] with -
    · itrivial
    iterate 3 (try wp_pures)
    wp_load
    iterate 3 (try wp_pures)
    wp_apply (honoredSubset.subscriptionsRequested permission requestedLoc subscriptionsValue
      requestedModel.resourceSubscriptions) $$ [HrequestedSubscriptions Hsubscriptions] with %outcome
      ⟨%nonEmpty, %hOutcome, HrequestedSubscriptions, Hsubscriptions, %hNonEmpty⟩
    · isplitl [HrequestedSubscriptions]
      · iexact HrequestedSubscriptions
      · iexact Hsubscriptions
    subst hOutcome
    iterate 3 (try wp_pures)
    wp_apply (honoredSubset.subscribeAllowed permission capabilities nonEmpty capabilitiesModel)
      $$ [Hcapabilities] with %outcome ⟨%allowed, %hOutcome, Hcapabilities, %hSubscribeAllowed⟩
    · iexact Hcapabilities
    subst hOutcome
    iterate 3 (try wp_pures)
    cases allowed
    case' false =>
      iterate 3 (try wp_pures)
      have hNotAllowed := honoredSubset.subscriptionsAllowedIff hNonEmpty hSubscribeAllowed
      ihave Hrequested := honoredSubset.requestedOwnIntro permission requestedLoc requestedModel subscriptionsValue
        $$ HrequestedId HrequestedTools HrequestedPrompts HrequestedResources HrequestedSubscriptions Hsubscriptions
      imod (honoredSubset.finish (GF := GF) permission requestedModel capabilitiesModel capabilities
        il_val(#(.loc requestedLoc)) il_val(undefined) honoredLoc hToolsAllowed hPromptsAllowed hResourcesAllowed none
        (by
          rw [ite_eq_right_of_eq_false _ _ (eq_false (fun hAllowed => absurd (hNotAllowed.mpr hAllowed) (by simp)))]))
        $$ HhonoredId HhonoredTools HhonoredPrompts HhonoredResources HhonoredSubscriptions [] Hrequested
        Hcapabilities with Hresult
      · simp only [nullable]
        ipureintro
        trivial
      imodintro
      iapply Hpost
      ileft
      unfold «core-internal».types.types.SubscriptionFilter.own
      iexact Hresult
    case' true =>
      iterate 3 (try wp_pures)
      wp_apply wp_checkReference_loc $$ [] with -
      · itrivial
      iterate 3 (try wp_pures)
      wp_load
      iterate 3 (try wp_pures)
      rcases hSubscriptions : requestedModel.resourceSubscriptions with _ | subscriptions
      · exfalso
        obtain ⟨_, hSome, _⟩ := hNonEmpty.mp (by
          rcases hSubscribeAllowed.mp rfl with ⟨hNonEmptyTrue, _⟩
          exact hNonEmptyTrue)
        simp [hSubscriptions] at hSome
      · simp only [nullable, arrayElem]
        icases Hsubscriptions with #Hsubscriptions
        ihave ⟨%arrayLoc, %hArray, #Harray⟩ := Hsubscriptions
        subst hArray
        wp_apply (wp_arrayCopy (location := arrayLoc) (fraction := DFrac.discard) (P := strElem)
          (ms := subscriptions)) $$ [Harray] with %copyLoc ⟨-, Hcopy⟩
        · iexact Harray
        iterate 3 (try wp_pures)
        wp_apply wp_checkReference_loc $$ [] with -
        · itrivial
        iterate 3 (try wp_pures)
        wp_store
        iterate 3 (try wp_pures)
        have hAllowed := honoredSubset.subscriptionsAllowedIff hNonEmpty hSubscribeAllowed
        ihave Hrequested := honoredSubset.requestedOwnIntroSome permission requestedLoc _ requestedModel subscriptions hSubscriptions
          $$ HrequestedId HrequestedTools HrequestedPrompts HrequestedResources HrequestedSubscriptions Hsubscriptions
        ihave Hcapabilities := honoredSubset.nullableOfMatch _ _ _ $$ Hcapabilities
        imod arrayElem_intro $$ Hcopy with HcopyElem
        ihave HcopyElem := honoredSubset.nullableSomeIntro (arrayElem strElem) _ _ $$ HcopyElem
        imod (honoredSubset.finish (GF := GF) permission requestedModel capabilitiesModel capabilities
          il_val(#(.loc requestedLoc)) il_val(#(.loc copyLoc)) honoredLoc hToolsAllowed hPromptsAllowed
          hResourcesAllowed (some subscriptions)
          (by
            rw [ite_eq_left_of_eq_true _ _ (eq_true (hAllowed.mp rfl))]
            exact hSubscriptions.symm))
          $$ HhonoredId HhonoredTools HhonoredPrompts HhonoredResources HhonoredSubscriptions HcopyElem Hrequested
          Hcapabilities with Hresult
        imodintro
        iapply Hpost
        ileft
        unfold «core-internal».types.types.SubscriptionFilter.own
        simp only [nullable, arrayElem, hSubscriptions]
        iexact Hresult
theorem honoredSubset.wp_proof :
    honoredSubset.spec (GF := GF) := by
  intro permission requested requestedModel capabilities capabilitiesModel
  iintro %post ⟨Hrequested, Hcapabilities, -⟩ Hpost
  iapply (honoredSubset.wp_core (GF := GF) permission requested requestedModel capabilities capabilitiesModel)
    $$ [Hrequested Hcapabilities]
  · isplitl [Hrequested]
    · iexact Hrequested
    · isplitl [Hcapabilities]
      · iexact Hcapabilities
      · ipureintro
        trivial
  iintro !> %outcome Houtcome
  iapply Hpost
  icases Houtcome with (⟨%ret, %retModel, %hOutcome, Hrequested, Hcapabilities, Hret, -⟩ |
    ⟨%thrown, %hOutcome, -, -, %hThrown⟩)
  · ileft
    iexists ret, retModel
    iframe Hrequested Hcapabilities Hret
    ipureintro
    exact hOutcome
  · exact absurd hThrown id

end

end McpServerEventBus.src.server.serverEventBus
