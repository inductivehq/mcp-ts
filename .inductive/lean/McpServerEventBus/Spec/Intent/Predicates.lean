import McpServerEventBus.Triple.src.server.serverEventBus.Triples.Defs
import InductiveLean.Web

namespace McpServerEventBus.Intent
open Iris Iris.InductiveLang InductiveLean InductiveLean.TypeScript

/-- A subscription filter, as the program models it. -/
abbrev SubscriptionFilter := McpServerEventBus.«core-internal».types.types.SubscriptionFilter.Model

/-- The capabilities a server declares, as the program models them. -/
abbrev ServerCapabilities := McpServerEventBus.«core-internal».types.types.ServerCapabilities.Model

/-- A change event a server publishes, as the program models it. -/
abbrev ServerEvent := McpServerEventBus.src.server.serverEventBus.ServerEvent.Model

/-- A subscription filter accepts a list-changed event exactly when its matching flag is `true`,
and accepts a resource update exactly when it lists subscriptions that contain the event's URI. -/
def listenFilterAcceptsExactly (filter : SubscriptionFilter) (event : ServerEvent) (accepted : Bool) : Prop :=
  match event with
  | .tools_list_changed _ => (accepted = true ↔ filter.toolsListChanged = some true)
  | .prompts_list_changed _ => (accepted = true ↔ filter.promptsListChanged = some true)
  | .resources_list_changed _ => (accepted = true ↔ filter.resourcesListChanged = some true)
  | .resource_updated uri _ =>
    (accepted = true ↔ ∃ subscriptions, filter.resourceSubscriptions = some subscriptions ∧ uri ∈ subscriptions)

/-- The server capabilities are omitted, or satisfy `advertised`. -/
def capabilityAdvertised (capabilities : Option ServerCapabilities) (advertised : ServerCapabilities → Prop) : Prop :=
  capabilities = none ∨ ∃ declared, capabilities = some declared ∧ advertised declared

/-- The server declares that its tools list can change. -/
def toolsListChangedDeclared (capabilities : ServerCapabilities) : Prop :=
  ∃ tools, capabilities.tools = some tools ∧ tools.listChanged = some true

/-- The server declares that its prompts list can change. -/
def promptsListChangedDeclared (capabilities : ServerCapabilities) : Prop :=
  ∃ prompts, capabilities.prompts = some prompts ∧ prompts.listChanged = some true

/-- The server declares that its resources list can change. -/
def resourcesListChangedDeclared (capabilities : ServerCapabilities) : Prop :=
  ∃ resources, capabilities.resources = some resources ∧ resources.listChanged = some true

/-- The server declares that clients can subscribe to resources. -/
def resourcesSubscribeDeclared (capabilities : ServerCapabilities) : Prop :=
  ∃ resources, capabilities.resources = some resources ∧ resources.subscribe = some true

/-- A list-changed flag is honored as `true` when it was requested as `true` and `allowed`, and is
left out otherwise. -/
def listChangedFlagHonored (requestedFlag honoredFlag : Option Bool) (allowed : Prop) : Prop :=
  (requestedFlag = some true ∧ allowed → honoredFlag = some true) ∧
  (¬ (requestedFlag = some true ∧ allowed) → honoredFlag = none)

/-- Resource subscriptions are honored, with the requested URIs, when some were requested and
`allowed`, and are left out otherwise. -/
def resourceSubscriptionsHonored (requestedSubscriptions honoredSubscriptions : Option (List (List UInt16)))
    (allowed : Prop) : Prop :=
  (∀ subscriptions, requestedSubscriptions = some subscriptions → subscriptions ≠ [] → allowed →
    honoredSubscriptions = some subscriptions) ∧
  (¬ (∃ subscriptions, requestedSubscriptions = some subscriptions ∧ subscriptions ≠ [] ∧ allowed) →
    honoredSubscriptions = none)

/-- The honored subset keeps each requested flag and subscription list only when the server
capabilities are omitted or declare the matching capability. -/
def honoredSubsetNarrowsToCapabilities (requested : SubscriptionFilter) (capabilities : Option ServerCapabilities)
    (honored : SubscriptionFilter) : Prop :=
  listChangedFlagHonored requested.toolsListChanged honored.toolsListChanged
      (capabilityAdvertised capabilities toolsListChangedDeclared) ∧
  listChangedFlagHonored requested.promptsListChanged honored.promptsListChanged
      (capabilityAdvertised capabilities promptsListChangedDeclared) ∧
  listChangedFlagHonored requested.resourcesListChanged honored.resourcesListChanged
      (capabilityAdvertised capabilities resourcesListChangedDeclared) ∧
  resourceSubscriptionsHonored requested.resourceSubscriptions honored.resourceSubscriptions
      (capabilityAdvertised capabilities resourcesSubscribeDeclared)

/-- A list-changed notification has `method`, and carries the event's forwarded params when it has
some and no params otherwise. -/
def listChangedNotification (method : List UInt16) (eventParams : Option Unknown)
    (notification : McpServerEventBus.src.server.serverEventBus.serverEventToNotification.ret.Model) : Prop :=
  notification.method = method ∧
  (eventParams = none ∨ eventParams = some .undefined → notification.params = none) ∧
  (∀ forwarded, eventParams = some forwarded → forwarded ≠ .undefined → notification.params = some forwarded)

/-- A resource-updated notification names the event's URI in its params and keeps every other field
of the event's forwarded params. -/
def resourceUpdatedNotification (uri : List UInt16) (eventParams : Option Unknown)
    (notification : McpServerEventBus.src.server.serverEventBus.serverEventToNotification.ret.Model) : Prop :=
  notification.method = utf16 "notifications/resources/updated" ∧
  ∃ params, notification.params = some (.object params) ∧
    params.lookup (utf16 "uri") = some (.string uri) ∧
    ∀ forwardedEntries,
      (eventParams = some (.object forwardedEntries) ∨
        ((eventParams = none ∨ eventParams = some .undefined) ∧ forwardedEntries = [])) →
      ∀ key, key ≠ utf16 "uri" → params.lookup key = forwardedEntries.lookup key

/-- The forwarded params of a resource update are absent or a modeled non-string, non-array value. -/
def resourceUpdateParamsModeled (event : ServerEvent) : Prop :=
  match event with
  | .resource_updated _ eventParams =>
    eventParams = none ∨ eventParams = some .undefined ∨ eventParams = some .null ∨
      (∃ flag, eventParams = some (.bool flag)) ∨ (∃ number, eventParams = some (.number number)) ∨
      (∃ entries, eventParams = some (.object entries))
  | _ => True

/-- Each event maps to the notification with its method string. -/
def serverEventMapsToNotification (event : ServerEvent)
    (notification : McpServerEventBus.src.server.serverEventBus.serverEventToNotification.ret.Model) : Prop :=
  match event with
  | .tools_list_changed eventParams =>
    listChangedNotification (utf16 "notifications/tools/list_changed") eventParams notification
  | .prompts_list_changed eventParams =>
    listChangedNotification (utf16 "notifications/prompts/list_changed") eventParams notification
  | .resources_list_changed eventParams =>
    listChangedNotification (utf16 "notifications/resources/list_changed") eventParams notification
  | .resource_updated uri eventParams => resourceUpdatedNotification uri eventParams notification

end McpServerEventBus.Intent
