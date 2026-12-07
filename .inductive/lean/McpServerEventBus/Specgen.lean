import McpServerEventBus.Spec.Intent.Predicates
import McpServerEventBus.Triple.src.server.serverEventBus.Triples.Defs

/-! Specgen intent backing

[[backing]]
cardIds = ["01a24d84-0c02-70f7-8428-822ac843a228"] # subscription-filter-exact-acceptance
theorem = "McpServerEventBus.«a subscription filter accepts a list-changed event only when its flag is true and a resource update only when it lists the URI»"
module = "McpServerEventBus.Proof.Guarantees.SubscriptionFilterExactAcceptance"
explanation = "For every filter and event, the result is true exactly when the matching list-changed flag is true, or, for resource_updated, when the filter lists resource subscriptions that contain the event's URI. The call never throws."
proposition = "McpServerEventBus.Specgen.«a subscription filter accepts a list-changed event only when its flag is true and a resource update only when it lists the URI»"
files = [{ path = ".inductive/lean/McpServerEventBus/Proof/Guarantees/SubscriptionFilterExactAcceptance.lean", purpose = "Prove the claim from the generated code's specs." }]

[[backing]]
cardIds = ["01a24d84-0c02-70f8-b0ea-4141ab54e4f2"] # subscription-filter-capability-narrowing
theorem = "McpServerEventBus.«the honored subset keeps a requested flag or subscription list only when the server capabilities allow it»"
module = "McpServerEventBus.Proof.Guarantees.SubscriptionFilterCapabilityNarrowing"
explanation = "Each list-changed flag is true in the result exactly when it was requested as true and the capabilities are omitted or declare the matching listChanged flag as true; otherwise it is absent. The requested resource subscriptions appear in the result exactly when they are non-empty and the capabilities are omitted or declare resources.subscribe as true; otherwise they are absent. The model compares the copied list by content: a frozen array has no observable identity, so its freshness is not separately stated."
proposition = "McpServerEventBus.Specgen.«the honored subset keeps a requested flag or subscription list only when the server capabilities allow it»"
files = [{ path = ".inductive/lean/McpServerEventBus/Proof/Guarantees/SubscriptionFilterCapabilityNarrowing.lean", purpose = "Prove the claim from the generated code's specs." }]

[[backing]]
cardIds = ["01a24d84-0c02-70f9-b362-9fe5260b0a44"] # server-event-wire-notification-mapping
theorem = "McpServerEventBus.«a server event maps to its notification method and params»"
module = "McpServerEventBus.Proof.Guarantees.ServerEventWireNotificationMapping"
explanation = "Each event kind maps to its exact notifications method string. A list-changed notification has no params when the event has none and otherwise the event's params. A resource_updated notification always has params whose uri is the event's uri and keeps every other field of the event's params (an object, or absent). Forwarded params that are not an object are not modeled."
proposition = "McpServerEventBus.Specgen.«a server event maps to its notification method and params»"
files = [{ path = ".inductive/lean/McpServerEventBus/Proof/Guarantees/ServerEventWireNotificationMapping.lean", purpose = "Prove the claim from the generated code's specs." }]
-/

def McpServerEventBus.Specgen.«a subscription filter accepts a list-changed event only when its flag is true and a resource update only when it lists the URI» : Prop := (
  ∀ {hlc : Iris.HasLC} {GF : Iris.BundledGFunctors} [Iris.InductiveLang.InductiveLangGS hlc GF]
    (permission : InductiveLean.TypeScript.Perm),
      McpServerEventBus.src.server.serverEventBus.listenFilterAccepts.triple (GF := GF) permission (fun _ => True)
        (fun post => McpServerEventBus.Intent.listenFilterAcceptsExactly post.old.filter post.old.event post.ret)
        (fun _ => False)
)

def McpServerEventBus.Specgen.«the honored subset keeps a requested flag or subscription list only when the server capabilities allow it» : Prop := (
  ∀ {hlc : Iris.HasLC} {GF : Iris.BundledGFunctors} [Iris.InductiveLang.InductiveLangGS hlc GF]
    (permission : InductiveLean.TypeScript.Perm),
      McpServerEventBus.src.server.serverEventBus.honoredSubset.triple (GF := GF) permission (fun _ => True)
        (fun post => McpServerEventBus.Intent.honoredSubsetNarrowsToCapabilities post.old.requested post.old.capabilities post.ret)
        (fun _ => False)
)

def McpServerEventBus.Specgen.«a server event maps to its notification method and params» : Prop := (
  ∀ {hlc : Iris.HasLC} {GF : Iris.BundledGFunctors} [Iris.InductiveLang.InductiveLangGS hlc GF]
    (permission : InductiveLean.TypeScript.Perm),
      McpServerEventBus.src.server.serverEventBus.serverEventToNotification.triple (GF := GF) permission
        (fun pre => McpServerEventBus.Intent.resourceUpdateParamsModeled pre.event)
        (fun post => McpServerEventBus.Intent.serverEventMapsToNotification post.old.event post.ret)
        (fun _ => False)
)
