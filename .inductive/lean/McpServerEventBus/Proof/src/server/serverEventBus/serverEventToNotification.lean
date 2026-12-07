import McpServerEventBus.TypeLemmas
import McpServerEventBus.Triple.src.server.serverEventBus.Triples.Defs
import McpServerEventBus.Spec.src.server.serverEventBus.serverEventToNotification
import McpServerEventBus.Spec.Intent.Predicates

namespace McpServerEventBus.src.server.serverEventBus
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

section
variable {hlc : HasLC} {GF : BundledGFunctors} [InductiveLangGS hlc GF]
local bi (IProp GF)

/-- The forwarded params of a list-changed event, with an `undefined` value left out. -/
def serverEventToNotification.listChangedParams : Option Unknown → Option Unknown
  | some .undefined => none
  | forwarded => forwarded

theorem serverEventToNotification.listChangedParams_own (paramsValue : Val) (params : Option Unknown) :
    nullable il_val(undefined) (unknownAt (GF := GF)) paramsValue params ⊢
      nullable il_val(undefined) (unknownAt (GF := GF)) paramsValue params ∗
      nullable il_val(undefined) (unknownAt (GF := GF)) paramsValue
        (serverEventToNotification.listChangedParams params) := by
  rcases params with _ | model
  · simp only [serverEventToNotification.listChangedParams, nullable]
    iintro #Hparams
    isplit <;> iexact Hparams
  · cases model
    case «undefined» =>
      simp only [serverEventToNotification.listChangedParams, nullable]
      iintro #Hparams
      isplit
      · iexact Hparams
      · iunfold unknownAt at Hparams
        iexact Hparams
    all_goals
      simp only [serverEventToNotification.listChangedParams, nullable]
      iintro #Hparams
      isplit <;> iexact Hparams

theorem serverEventToNotification.listChangedParams_notification (method : List UInt16) (params : Option Unknown) :
    Intent.listChangedNotification method params ⟨method, serverEventToNotification.listChangedParams params⟩ := by
  refine ⟨rfl, ?_, ?_⟩
  · rintro (hParams | hParams) <;> subst hParams <;> rfl
  · intro forwarded hParams hForwarded
    subst hParams
    cases forwarded <;> first | exact absurd rfl hForwarded | rfl

theorem serverEventToNotification.setEntry_lookup_self (entries : List (List UInt16 × Unknown))
    (key : List UInt16) (value : Unknown) :
    (Unknown.setEntry entries key value).lookup key = some value := by
  induction entries with
  | nil => simp [Unknown.setEntry]
  | cons entry rest hRest =>
    obtain ⟨entryKey, entryValue⟩ := entry
    by_cases hKey : entryKey = key
    · subst hKey
      simp [Unknown.setEntry]
    · have hBeq : (key == entryKey) = false := beq_false_of_ne (Ne.symm hKey)
      simp only [Unknown.setEntry, hKey, ite_false, List.lookup_cons, hBeq]
      exact hRest

theorem serverEventToNotification.setEntry_lookup_other (entries : List (List UInt16 × Unknown))
    (key otherKey : List UInt16) (value : Unknown) (hOther : otherKey ≠ key) :
    (Unknown.setEntry entries key value).lookup otherKey = entries.lookup otherKey := by
  have hBeqKey : (otherKey == key) = false := beq_false_of_ne hOther
  induction entries with
  | nil => simp [Unknown.setEntry, List.lookup_cons, hBeqKey]
  | cons entry rest hRest =>
    obtain ⟨entryKey, entryValue⟩ := entry
    by_cases hKey : entryKey = key
    · subst hKey
      simp [Unknown.setEntry, List.lookup_cons, hBeqKey]
    · simp only [Unknown.setEntry, hKey, ite_false, List.lookup_cons]
      cases (otherKey == entryKey)
      · exact hRest
      · rfl

theorem serverEventToNotification.resourceUpdated_notification (uri : List UInt16) (params : Option Unknown)
    (base : List (List UInt16 × Unknown))
    (hBase : ∀ entries, (params = some (.object entries) ∨
      ((params = none ∨ params = some .undefined) ∧ entries = [])) → base = entries) :
    Intent.serverEventMapsToNotification (.resource_updated uri params)
      ⟨utf16 "notifications/resources/updated",
        some (.object (Unknown.mergeEntries base [(utf16 "uri", .string uri)]))⟩ := by
  refine ⟨rfl, _, rfl, ?_, ?_⟩
  · simpa [Unknown.mergeEntries] using
      serverEventToNotification.setEntry_lookup_self base (utf16 "uri") (.string uri)
  · intro forwardedEntries hForwarded key hKey
    have hBaseEntries := hBase forwardedEntries hForwarded
    subst hBaseEntries
    simpa [Unknown.mergeEntries] using
      serverEventToNotification.setEntry_lookup_other base (utf16 "uri") key (.string uri) hKey

theorem serverEventToNotification.resourceUpdated_params (paramsValue : Val) (params : Option Unknown)
    (hModeled : params = none ∨ params = some .undefined ∨ params = some .null ∨
      (∃ flag, params = some (.bool flag)) ∨ (∃ number, params = some (.number number)) ∨
      (∃ entries, params = some (.object entries))) :
    ∃ (forwarded : Unknown) (base : List (List UInt16 × Unknown)),
      Unknown.spreadBase forwarded = some base ∧
      (∀ entries, (params = some (.object entries) ∨
        ((params = none ∨ params = some .undefined) ∧ entries = [])) → base = entries) ∧
      (nullable il_val(undefined) (unknownAt (GF := GF)) paramsValue params ⊢
        nullable il_val(undefined) (unknownAt (GF := GF)) paramsValue params ∗
        unknownAt (GF := GF) paramsValue forwarded) := by
  rcases hModeled with hParams | hParams | hParams | ⟨flag, hParams⟩ | ⟨number, hParams⟩ | ⟨entries, hParams⟩
  all_goals subst hParams
  · refine ⟨.undefined, [], rfl, ?_, ?_⟩
    · rintro entries (hEntries | ⟨-, rfl⟩) <;> first | simp at hEntries | rfl
    · simp only [nullable]
      iintro #Hparams
      isplit
      · iexact Hparams
      · iunfold unknownAt
        iexact Hparams
  · refine ⟨.undefined, [], rfl, ?_, ?_⟩
    · rintro entries (hEntries | ⟨-, rfl⟩) <;> first | simp at hEntries | rfl
    · simp only [nullable]
      iintro #Hparams
      isplit <;> iexact Hparams
  · refine ⟨.null, [], rfl, ?_, ?_⟩
    · rintro entries (hEntries | ⟨hNone, -⟩) <;> simp_all
    · simp only [nullable]
      iintro #Hparams
      isplit <;> iexact Hparams
  · refine ⟨.bool flag, [], rfl, ?_, ?_⟩
    · rintro entries (hEntries | ⟨hNone, -⟩) <;> simp_all
    · simp only [nullable]
      iintro #Hparams
      isplit <;> iexact Hparams
  · refine ⟨.number number, [], rfl, ?_, ?_⟩
    · rintro entries (hEntries | ⟨hNone, -⟩) <;> simp_all
    · simp only [nullable]
      iintro #Hparams
      isplit <;> iexact Hparams
  · refine ⟨.object entries, entries, rfl, ?_, ?_⟩
    · rintro forwardedEntries (hEntries | ⟨hNone, -⟩) <;> simp_all
    · simp only [nullable]
      iintro #Hparams
      isplit <;> iexact Hparams

theorem serverEventToNotification.wp_core (permission : Perm) :
    serverEventToNotification.triple (GF := GF) permission
      (fun pre => McpServerEventBus.Intent.resourceUpdateParamsModeled pre.event)
      (fun post => McpServerEventBus.Intent.serverEventMapsToNotification post.old.event post.ret)
      (fun _ => False) := by
  intro event eventModel
  iintro %post ⟨Hevent, %hRequires⟩ Hpost
  wp_rec
  wp_pures
  cases eventModel with
  | tools_list_changed params =>
    unfold ServerEvent.own
    icases Hevent with ⟨%eventLoc, %hEvent, Hid, Hkind, ⟨%paramsValue, Hparams, Hparamsown⟩⟩
    subst hEvent
    wp_pures
    wp_apply wp_checkReference_loc $$ [] with -
    · itrivial
    wp_pures
    wp_load
    wp_pures
    wp_apply serverEventToNotification.ret.wp_alloc $$ [] with %retLoc ⟨HretId, HretMethod, HretParams⟩
    · itrivial
    wp_pures
    wp_store
    wp_store
    wp_pures
    wp_apply wp_checkReference_loc $$ [] with -
    · itrivial
    wp_pures
    wp_load
    wp_pures
    ihave ⟨Hparamsown, HparamsRet⟩ := serverEventToNotification.listChangedParams_own (GF := GF) paramsValue params $$ Hparamsown
    by_cases hUndefined : paramsValue = il_val(undefined)
    · subst hUndefined
      iterate 3 (try wp_pures)
      imod serverEventToNotification.ret.toPermCells permission (l := retLoc) $$ HretId HretMethod HretParams HparamsRet with Hret
      imodintro
      iapply Hpost
      ileft
      iexists il_val(#retLoc), _
      isplitr
      · ipureintro
        rfl
      isplitl [Hid Hkind Hparams Hparamsown]
      · iexists eventLoc
        iframe
        ipureintro
        rfl
      iframe
      ipureintro
      exact serverEventToNotification.listChangedParams_notification _ params
    · rw [decide_eq_false hUndefined]
      iterate 3 (try wp_pures)
      wp_apply wp_checkReference_loc $$ [] with -
      · itrivial
      wp_pures
      wp_load
      wp_pures
      wp_store
      wp_pures
      imod serverEventToNotification.ret.toPermCells permission (l := retLoc) $$ HretId HretMethod HretParams HparamsRet with Hret
      imodintro
      iapply Hpost
      ileft
      iexists il_val(#retLoc), _
      isplitr
      · ipureintro
        rfl
      isplitl [Hid Hkind Hparams Hparamsown]
      · iexists eventLoc
        iframe
        ipureintro
        rfl
      iframe
      ipureintro
      exact serverEventToNotification.listChangedParams_notification _ params
  | prompts_list_changed params =>
    unfold ServerEvent.own
    icases Hevent with ⟨%eventLoc, %hEvent, Hid, Hkind, ⟨%paramsValue, Hparams, Hparamsown⟩⟩
    subst hEvent
    wp_pures
    wp_apply wp_checkReference_loc $$ [] with -
    · itrivial
    wp_pures
    wp_load
    wp_pures
    wp_apply serverEventToNotification.ret.wp_alloc $$ [] with %retLoc ⟨HretId, HretMethod, HretParams⟩
    · itrivial
    wp_pures
    wp_store
    wp_store
    wp_pures
    wp_apply wp_checkReference_loc $$ [] with -
    · itrivial
    wp_pures
    wp_load
    wp_pures
    ihave ⟨Hparamsown, HparamsRet⟩ := serverEventToNotification.listChangedParams_own (GF := GF) paramsValue params $$ Hparamsown
    by_cases hUndefined : paramsValue = il_val(undefined)
    · subst hUndefined
      iterate 3 (try wp_pures)
      imod serverEventToNotification.ret.toPermCells permission (l := retLoc) $$ HretId HretMethod HretParams HparamsRet with Hret
      imodintro
      iapply Hpost
      ileft
      iexists il_val(#retLoc), _
      isplitr
      · ipureintro
        rfl
      isplitl [Hid Hkind Hparams Hparamsown]
      · iexists eventLoc
        iframe
        ipureintro
        rfl
      iframe
      ipureintro
      exact serverEventToNotification.listChangedParams_notification _ params
    · rw [decide_eq_false hUndefined]
      iterate 3 (try wp_pures)
      wp_apply wp_checkReference_loc $$ [] with -
      · itrivial
      wp_pures
      wp_load
      wp_pures
      wp_store
      wp_pures
      imod serverEventToNotification.ret.toPermCells permission (l := retLoc) $$ HretId HretMethod HretParams HparamsRet with Hret
      imodintro
      iapply Hpost
      ileft
      iexists il_val(#retLoc), _
      isplitr
      · ipureintro
        rfl
      isplitl [Hid Hkind Hparams Hparamsown]
      · iexists eventLoc
        iframe
        ipureintro
        rfl
      iframe
      ipureintro
      exact serverEventToNotification.listChangedParams_notification _ params
  | resources_list_changed params =>
    unfold ServerEvent.own
    icases Hevent with ⟨%eventLoc, %hEvent, Hid, Hkind, ⟨%paramsValue, Hparams, Hparamsown⟩⟩
    subst hEvent
    wp_pures
    wp_apply wp_checkReference_loc $$ [] with -
    · itrivial
    wp_pures
    wp_load
    wp_pures
    wp_apply serverEventToNotification.ret.wp_alloc $$ [] with %retLoc ⟨HretId, HretMethod, HretParams⟩
    · itrivial
    wp_pures
    wp_store
    wp_store
    wp_pures
    wp_apply wp_checkReference_loc $$ [] with -
    · itrivial
    wp_pures
    wp_load
    wp_pures
    ihave ⟨Hparamsown, HparamsRet⟩ := serverEventToNotification.listChangedParams_own (GF := GF) paramsValue params $$ Hparamsown
    by_cases hUndefined : paramsValue = il_val(undefined)
    · subst hUndefined
      iterate 3 (try wp_pures)
      imod serverEventToNotification.ret.toPermCells permission (l := retLoc) $$ HretId HretMethod HretParams HparamsRet with Hret
      imodintro
      iapply Hpost
      ileft
      iexists il_val(#retLoc), _
      isplitr
      · ipureintro
        rfl
      isplitl [Hid Hkind Hparams Hparamsown]
      · iexists eventLoc
        iframe
        ipureintro
        rfl
      iframe
      ipureintro
      exact serverEventToNotification.listChangedParams_notification _ params
    · rw [decide_eq_false hUndefined]
      iterate 3 (try wp_pures)
      wp_apply wp_checkReference_loc $$ [] with -
      · itrivial
      wp_pures
      wp_load
      wp_pures
      wp_store
      wp_pures
      imod serverEventToNotification.ret.toPermCells permission (l := retLoc) $$ HretId HretMethod HretParams HparamsRet with Hret
      imodintro
      iapply Hpost
      ileft
      iexists il_val(#retLoc), _
      isplitr
      · ipureintro
        rfl
      isplitl [Hid Hkind Hparams Hparamsown]
      · iexists eventLoc
        iframe
        ipureintro
        rfl
      iframe
      ipureintro
      exact serverEventToNotification.listChangedParams_notification _ params
  | resource_updated uri params =>
    unfold ServerEvent.own
    icases Hevent with ⟨%eventLoc, %hEvent, Hid, Hkind, Huri, ⟨%paramsValue, Hparams, Hparamsown⟩⟩
    subst hEvent
    wp_pures
    wp_apply wp_checkReference_loc $$ [] with -
    · itrivial
    wp_pures
    wp_load
    wp_pures
    wp_apply wp_checkReference_loc $$ [] with -
    · itrivial
    wp_pures
    wp_load
    wp_pures
    wp_apply wp_checkReference_loc $$ [] with -
    · itrivial
    wp_pures
    wp_load
    wp_pures
    wp_apply serverEventToNotification.ret.wp_alloc $$ [] with %retLoc ⟨HretId, HretMethod, HretParams⟩
    · itrivial
    wp_pures
    wp_store
    wp_pures
    obtain ⟨forwarded, base, hSpread, hBase, hOwn⟩ :=
      serverEventToNotification.resourceUpdated_params (GF := GF) paramsValue params hRequires
    ihave ⟨Hparamsown, Hforwarded⟩ := hOwn $$ Hparamsown
    wp_apply (wp_unknownSpread hSpread [il_val((utf16("uri"), #(.str16 uri)))]
      [(utf16 "uri", .string uri)]) $$ [Hforwarded] with %spreadValue Hspread
    · isplitl [Hforwarded]
      · iexact Hforwarded
      · simp only [unknownEntries]
        isplitl []
        · iexists il_val(#(.str16 uri))
          isplitr
          · ipureintro
            rfl
          · iunfold unknownAt
            ipureintro
            rfl
        · iempintro
    wp_store
    wp_pures
    have hSpreadParams : unknownAt (GF := GF) spreadValue
        (.object (Unknown.mergeEntries base [(utf16 "uri", .string uri)])) ⊢
        nullable il_val(undefined) (unknownAt (GF := GF)) spreadValue
          (some (.object (Unknown.mergeEntries base [(utf16 "uri", .string uri)]))) := .rfl
    ihave HspreadParams := hSpreadParams $$ Hspread
    imod serverEventToNotification.ret.toPermCells permission (l := retLoc)
      (params := some (.object (Unknown.mergeEntries base [(utf16 "uri", .string uri)]))) $$ HretId HretMethod
      HretParams HspreadParams with Hret
    imodintro
    iapply Hpost
    ileft
    iexists il_val(#retLoc), _
    isplitr
    · ipureintro
      rfl
    isplitl [Hid Hkind Huri Hparams Hparamsown]
    · iexists eventLoc
      iframe
      ipureintro
      rfl
    iframe
    ipureintro
    exact serverEventToNotification.resourceUpdated_notification uri params base hBase

theorem serverEventToNotification.wp_proof :
    serverEventToNotification.spec (GF := GF) :=
  fun permission => serverEventToNotification.wp_core permission

end

end McpServerEventBus.src.server.serverEventBus
