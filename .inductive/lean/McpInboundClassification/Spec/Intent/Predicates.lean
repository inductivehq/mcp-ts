import McpInboundClassification.Spec.Intent.Boundaries

namespace McpInboundClassification.Intent
open InductiveLean InductiveLean.TypeScript

/-- An inbound HTTP request, as the program models it. -/
abbrev InboundRequest := McpInboundClassification.src.shared.inboundClassification.InboundHttpRequest.Model

/-- The outcome of classifying an inbound request, as the program models it. -/
abbrev InboundOutcome := McpInboundClassification.src.shared.inboundClassification.InboundClassificationOutcome.Model

/-- A protocol version is modern when it does not sort before the first modern revision, 2026-07-28,
comparing UTF-16 code units. -/
def IsModernProtocolVersion (version : List UInt16) : Prop := ¬ version < utf16 "2026-07-28"

/-- `trimmed` is `raw` without leading and trailing tabs and spaces. -/
def OwsTrimmed (raw trimmed : List UInt16) : Prop :=
  ∃ leading trailing, raw = leading ++ trimmed ++ trailing ∧
    (∀ unit ∈ leading ++ trailing, unit = 9 ∨ unit = 32) ∧
    (∀ first, trimmed.head? = some first → first ≠ 9 ∧ first ≠ 32) ∧
    (∀ last, trimmed.getLast? = some last → last ≠ 9 ∧ last ≠ 32)

/-- The header is present, and its value without surrounding tabs and spaces is `trimmed`. -/
def HeaderTrimmed (header : Option (List UInt16)) (trimmed : List UInt16) : Prop :=
  ∃ raw, header = some raw ∧ OwsTrimmed raw trimmed

/-- The key under which a request's `_meta` names the protocol version it claims. -/
def protocolVersionMetaKey : List UInt16 := utf16 "io.modelcontextprotocol/protocolVersion"

/-- The params are an object whose `_meta` is an object with entries `metaEntries`. -/
def MetaEntriesOf (params : Unknown) (metaEntries : List (List UInt16 × Unknown)) : Prop :=
  ∃ paramEntries, params = .object paramEntries ∧
    paramEntries.lookup (utf16 "_meta") = some (.object metaEntries)

/-- The params carry a protocol-version claim: their `_meta` has the protocol version key. -/
def HasClaim (params : Unknown) : Prop :=
  ∃ metaEntries, MetaEntriesOf params metaEntries ∧ (metaEntries.lookup protocolVersionMetaKey).isSome = true

/-- The params claim the protocol version `claimed`, as a string. -/
def ClaimedVersion (params : Unknown) (claimed : List UInt16) : Prop :=
  ∃ metaEntries, MetaEntriesOf params metaEntries ∧
    metaEntries.lookup protocolVersionMetaKey = some (.string claimed)

/-- The params claim the modern protocol version `claimed`, and the modern codec finds no issue in
their `_meta` envelope. -/
def ValidModernClaim (boundary : InboundBoundary) (params : Unknown) (claimed : List UInt16) : Prop :=
  IsModernProtocolVersion claimed ∧
    ∃ metaEntries, MetaEntriesOf params metaEntries ∧
      metaEntries.lookup protocolVersionMetaKey = some (.string claimed) ∧
      boundary.envelopeIssues (.object metaEntries) = []

/-- The request is a POST of a JSON-RPC request object. -/
def PostedRequest (boundary : InboundBoundary) (request : InboundRequest) : Prop :=
  boundary.stringCase.toUpperCase request.httpMethod = utf16 "POST" ∧
  (∃ entries, request.body = .object entries) ∧
  boundary.isRequest request.body ∧ ¬ boundary.isResultResponse request.body ∧
  ¬ boundary.isErrorResponse request.body

/-- The request is a POST of a JSON-RPC notification object. -/
def PostedNotification (boundary : InboundBoundary) (request : InboundRequest) : Prop :=
  boundary.stringCase.toUpperCase request.httpMethod = utf16 "POST" ∧
  (∃ entries, request.body = .object entries) ∧
  ¬ boundary.isRequest request.body ∧ boundary.isNotification request.body ∧
  ¬ boundary.isResultResponse request.body ∧ ¬ boundary.isErrorResponse request.body

/-- The outcome is a rejection with HTTP status `status` and error code `code`. -/
def RejectsWith (outcome : InboundOutcome) (status code : Int) : Prop :=
  ∃ rung cell message data settled, outcome = .reject rung cell status code message data settled

/-- The request names a modern protocol version in its protocol-version header. -/
def NamesModernVersionInHeader (request : InboundRequest) : Prop :=
  ∃ trimmed, HeaderTrimmed request.protocolVersionHeader trimmed ∧ IsModernProtocolVersion trimmed

/-- A non-POST request is legacy traffic. An `initialize` request without a valid modern envelope
claim is legacy, or is rejected with -32020 when the protocol-version header names a modern
revision. An `initialize` request with a valid modern claim is never legacy: the claim decides. -/
def nonPostAndEnvelopePrecedence (boundary : InboundBoundary) (request : InboundRequest)
    (outcome : InboundOutcome) : Prop :=
  (boundary.stringCase.toUpperCase request.httpMethod ≠ utf16 "POST" →
    outcome = .legacy (utf16 "http-method") none) ∧
  (PostedRequest boundary request → request.body.get (utf16 "method") = .string (utf16 "initialize") →
    (∀ claimed, ¬ ValidModernClaim boundary (request.body.get (utf16 "params")) claimed) →
      (NamesModernVersionInHeader request → RejectsWith outcome 400 (-32020)) ∧
      (¬ NamesModernVersionInHeader request → ∃ requestedVersion, outcome = .legacy (utf16 "initialize") requestedVersion)) ∧
  (PostedRequest boundary request → request.body.get (utf16 "method") = .string (utf16 "initialize") →
    ∀ claimed, ValidModernClaim boundary (request.body.get (utf16 "params")) claimed →
      (∀ reason requestedVersion, outcome ≠ .legacy reason requestedVersion) ∧
      (request.protocolVersionHeader = none → request.mcpMethodHeader = none →
        outcome = .modern_request request.body { era := utf16 "modern", revision := some claimed }))

/-- A header disagrees with `expected`: it is present and, trimmed, is another value. -/
def HeaderDisagrees (header : Option (List UInt16)) (expected : List UInt16) : Prop :=
  ∃ trimmed, HeaderTrimmed header trimmed ∧ trimmed ≠ expected

/-- A request or notification whose protocol-version claim fails validation, and an un-enveloped
request under a modern protocol-version header, are rejected with -32602. A disagreement between the
protocol-version header and the claimed version, or between the Mcp-Method header and the body
method, is rejected with -32020. All are HTTP 400. -/
def envelopeAndHeaderRejections (boundary : InboundBoundary) (request : InboundRequest)
    (outcome : InboundOutcome) : Prop :=
  let params := request.body.get (utf16 "params")
  (PostedRequest boundary request → request.body.get (utf16 "method") ≠ .string (utf16 "initialize") →
    HasClaim params → ∀ metaEntries, MetaEntriesOf params metaEntries →
      boundary.envelopeIssues (.object metaEntries) ≠ [] → RejectsWith outcome 400 (-32602)) ∧
  (PostedNotification boundary request → HasClaim params → (∀ claimed, ¬ ClaimedVersion params claimed) →
    RejectsWith outcome 400 (-32602)) ∧
  (PostedRequest boundary request → request.body.get (utf16 "method") ≠ .string (utf16 "initialize") →
    ¬ HasClaim params → NamesModernVersionInHeader request → RejectsWith outcome 400 (-32602)) ∧
  (∀ method claimed metaEntries,
    PostedRequest boundary request → request.body.get (utf16 "method") = .string method →
    method ≠ utf16 "initialize" → MetaEntriesOf params metaEntries →
    metaEntries.lookup protocolVersionMetaKey = some (.string claimed) →
    boundary.envelopeIssues (.object metaEntries) = [] →
    (HeaderDisagrees request.protocolVersionHeader claimed ∨ HeaderDisagrees request.mcpMethodHeader method) →
      RejectsWith outcome 400 (-32020)) ∧
  (∀ method claimed,
    PostedNotification boundary request → request.body.get (utf16 "method") = .string method →
    ClaimedVersion params claimed →
    (HeaderDisagrees request.protocolVersionHeader claimed ∨
      (IsModernProtocolVersion claimed ∧ HeaderDisagrees request.mcpMethodHeader method)) →
      RejectsWith outcome 400 (-32020)) ∧
  (∀ method,
    PostedNotification boundary request → request.body.get (utf16 "method") = .string method →
    ¬ HasClaim params → NamesModernVersionInHeader request →
    HeaderDisagrees request.mcpMethodHeader method → RejectsWith outcome 400 (-32020))

/-- The result is a rejection with HTTP status `status` and error code `code`. -/
def ResultRejectsWith (result : Option InboundOutcome) (status code : Int) : Prop :=
  ∃ rung cell message data settled, result = some (.reject rung cell status code message data settled)

/-- The request header that names the body field a method mirrors, for the methods that mirror one. -/
def McpNameSourceField (method field : List UInt16) : Prop :=
  ((method = utf16 "tools/call" ∨ method = utf16 "prompts/get") ∧ field = utf16 "name") ∨
  (method = utf16 "resources/read" ∧ field = utf16 "uri") ∨
  ((method = utf16 "tasks/get" ∨ method = utf16 "tasks/update" ∨ method = utf16 "tasks/cancel") ∧
    field = utf16 "taskId")

/-- The string that the params hold under `field`, if there is one. -/
def paramString (params : Unknown) (field : List UInt16) : Option (List UInt16) :=
  match params.get field with
  | .string value => some value
  | _ => none

/-- The standard-header rules for a modern route: a notification is never rejected. A request needs
the protocol-version header, then the Mcp-Method header, then, for a method that mirrors a body
field, an Mcp-Name header that decodes and agrees with that field. Every failure is HTTP 400 with
-32020. -/
def standardHeaderRules (boundary : InboundBoundary) (request : InboundRequest) (route : InboundOutcome)
    (result : Option InboundOutcome) : Prop :=
  match route with
  | .modern_notification _ _ => result = none
  | .modern_request message _ =>
    (request.protocolVersionHeader = none → ResultRejectsWith result 400 (-32020)) ∧
    (request.protocolVersionHeader ≠ none → request.mcpMethodHeader = none →
      ResultRejectsWith result 400 (-32020)) ∧
    (request.protocolVersionHeader ≠ none → request.mcpMethodHeader ≠ none →
      ∀ method, message.get (utf16 "method") = .string method →
        ((¬ ∃ field, McpNameSourceField method field) → result = none) ∧
        (∀ field, McpNameSourceField method field →
          (request.mcpNameHeader = none →
            (paramString (message.get (utf16 "params")) field ≠ none → ResultRejectsWith result 400 (-32020)) ∧
            (paramString (message.get (utf16 "params")) field = none → result = none)) ∧
          (∀ trimmed, HeaderTrimmed request.mcpNameHeader trimmed →
            (boundary.decodeParameter trimmed = none → ResultRejectsWith result 400 (-32020)) ∧
            (∀ decoded, boundary.decodeParameter trimmed = some decoded →
              (∀ bodyValue, paramString (message.get (utf16 "params")) field = some bodyValue →
                bodyValue ≠ decoded → ResultRejectsWith result 400 (-32020)) ∧
              ((paramString (message.get (utf16 "params")) field = none ∨
                paramString (message.get (utf16 "params")) field = some decoded) → result = none)))))
  | _ => True

/-- A modern-only endpoint refuses legacy routes: a non-POST with 405, a batch or posted response
with 400 and -32600, a notification not at all, and an `initialize` or no-claim request with 400 and
-32022, whose data lists the supported versions and echoes the requested version only when there is
one. -/
def modernOnlyStrictRules (route : InboundOutcome) (supportedVersions : List (List UInt16))
    (result : Option InboundOutcome) : Prop :=
  match route with
  | .legacy reason requestedVersion =>
    (reason = utf16 "http-method" → ∃ rung cell code message data settled,
      result = some (.reject rung cell 405 code message data settled)) ∧
    ((reason = utf16 "batch" ∨ reason = utf16 "response") → ResultRejectsWith result 400 (-32600)) ∧
    (reason = utf16 "notification" → result = none) ∧
    ((reason = utf16 "initialize" ∨ reason = utf16 "no-claim") →
      ∃ rung cell message data settled, result = some (.reject rung cell 400 (-32022) message data settled) ∧
        ∃ entries, data = .object entries ∧
          entries.lookup (utf16 "supported") = some (.array (supportedVersions.map Unknown.string)) ∧
          entries.lookup (utf16 "requested") = requestedVersion.map Unknown.string)
  | _ => True

end McpInboundClassification.Intent
