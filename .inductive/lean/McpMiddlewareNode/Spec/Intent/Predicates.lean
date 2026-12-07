import McpMiddlewareNode.Triple.server.server.middleware.hostHeaderValidation.Triples.Defs
import McpMiddlewareNode.Triple.server.server.middleware.originValidation.Triples.Defs
import McpMiddlewareNode.Spec.Effect
import InductiveLean.TypeScript.Json.Defs
import InductiveLean.Web

namespace McpMiddlewareNode.Intent
open Iris Iris.InductiveLang InductiveLean InductiveLean.TypeScript InductiveLean.Web

/-- A request value that is neither `null` nor `undefined`, as its TypeScript type `Request` guarantees. -/
def IsNonNullish (value : Val) : Prop := value ≠ il_val(null) ∧ value ≠ il_val(undefined)

/-- A header that is missing, `null`, `undefined` or the empty string. -/
def HeaderAbsent (header : Option (Option (List UInt16))) : Prop :=
  header = none ∨ header = some none ∨ header = some (some [])

/-- Host header validation rejects an absent Host header with error code `missing_host`. -/
def hostHeaderMissingRejected (hostHeader : Option (Option (List UInt16)))
    (result : McpMiddlewareNode.server.server.middleware.hostHeaderValidation.HostHeaderValidationResult.Model) : Prop :=
  HeaderAbsent hostHeader →
    ∃ message hostHeaderEcho hostname,
      result = .false (utf16 "missing_host") message hostHeaderEcho hostname

/-- The Host header `hostHeader`, parsed as an HTTP URL, has the hostname of `parsed`, and that
hostname is in the allowlist. -/
def hostHeaderAllowed (urlBoundary : UrlBoundary) (allowedHostnames : List (List UInt16))
    (hostHeader : List UInt16) (parsed : ParsedUrl) : Prop :=
  urlBoundary.parse (utf16 "http://" ++ hostHeader) = some parsed ∧ parsed.hostname ∈ allowedHostnames

/-- A present Host header is accepted, with its parsed hostname, exactly when it parses as an HTTP
URL whose hostname is allowed; otherwise it is rejected as `invalid_host_header` or
`invalid_host`. -/
def hostHeaderAllowlistEnforced (urlBoundary : UrlBoundary) (hostHeader : Option (Option (List UInt16)))
    (allowedHostnames : List (List UInt16))
    (result : McpMiddlewareNode.server.server.middleware.hostHeaderValidation.HostHeaderValidationResult.Model) : Prop :=
  ∀ header, hostHeader = some (some header) → header ≠ [] →
    (∀ parsed, hostHeaderAllowed urlBoundary allowedHostnames header parsed →
      result = .true parsed.hostname) ∧
    ((¬ ∃ parsed, hostHeaderAllowed urlBoundary allowedHostnames header parsed) →
      ∃ errorCode message hostHeaderEcho hostname,
        result = .false errorCode message hostHeaderEcho hostname ∧
        (errorCode = utf16 "invalid_host_header" ∨ errorCode = utf16 "invalid_host"))

/-- A request's Host header (`none` when absent) passes validation. -/
def hostHeaderPasses (urlBoundary : UrlBoundary) (allowedHostnames : List (List UInt16))
    (hostHeader : Option (List UInt16)) : Prop :=
  ∃ header parsed, hostHeader = some header ∧ header ≠ [] ∧
    hostHeaderAllowed urlBoundary allowedHostnames header parsed

/-- Origin validation allows an absent Origin header. -/
def originHeaderAbsentAllowed (originHeader : Option (Option (List UInt16)))
    (result : McpMiddlewareNode.server.server.middleware.originValidation.OriginValidationResult.Model) : Prop :=
  HeaderAbsent originHeader → ∃ origin hostname, result = .true origin hostname

/-- Origin validation rejects a present Origin header that does not parse, or parses with an empty
hostname, with error code `invalid_origin_header`. -/
def originHeaderUnparseableDenied (urlBoundary : UrlBoundary) (originHeader : Option (Option (List UInt16)))
    (result : McpMiddlewareNode.server.server.middleware.originValidation.OriginValidationResult.Model) : Prop :=
  ∀ header, originHeader = some (some header) → header ≠ [] →
    (urlBoundary.parse header = none ∨
      ∃ parsed, urlBoundary.parse header = some parsed ∧ parsed.hostname = []) →
    ∃ message originHeaderEcho hostname,
      result = .false (utf16 "invalid_origin_header") message originHeaderEcho hostname

/-- The parsed origin's hostname is allowlisted, or its scheme is neither `http:` nor `https:` and
the allowlist holds the wildcard `<scheme>//*`. -/
def originAllowlisted (allowedOriginHostnames : List (List UInt16)) (parsed : ParsedUrl) : Prop :=
  parsed.hostname ∈ allowedOriginHostnames ∨
    (parsed.protocol ≠ utf16 "http:" ∧ parsed.protocol ≠ utf16 "https:" ∧
      (parsed.protocol ++ utf16 "//*") ∈ allowedOriginHostnames)

/-- The Origin header parses to `parsed` with a non-empty hostname that is allowlisted. -/
def originAllowed (urlBoundary : UrlBoundary) (allowedOriginHostnames : List (List UInt16))
    (header : List UInt16) (parsed : ParsedUrl) : Prop :=
  urlBoundary.parse header = some parsed ∧ parsed.hostname ≠ [] ∧
    originAllowlisted allowedOriginHostnames parsed

/-- A parsed Origin with a non-empty hostname is accepted exactly when it is allowlisted, and
otherwise fails with `invalid_origin`. -/
def originAllowlistAndSchemeRules (urlBoundary : UrlBoundary)
    (originHeader : Option (Option (List UInt16))) (allowedOriginHostnames : List (List UInt16))
    (result : McpMiddlewareNode.server.server.middleware.originValidation.OriginValidationResult.Model) : Prop :=
  ∀ header, originHeader = some (some header) → header ≠ [] →
    (∀ parsed, originAllowed urlBoundary allowedOriginHostnames header parsed →
      ∃ origin hostname, result = .true origin hostname) ∧
    (∀ parsed, urlBoundary.parse header = some parsed → parsed.hostname ≠ [] →
      ¬ originAllowlisted allowedOriginHostnames parsed →
      ∃ message originHeaderEcho hostname,
        result = .false (utf16 "invalid_origin") message originHeaderEcho hostname)

/-- A request's Origin header (`none` when absent) passes validation. -/
def originHeaderPasses (urlBoundary : UrlBoundary) (allowedOriginHostnames : List (List UInt16))
    (originHeader : Option (List UInt16)) : Prop :=
  originHeader = none ∨ originHeader = some [] ∨
    ∃ header parsed, originHeader = some header ∧
      originAllowed urlBoundary allowedOriginHostnames header parsed

/-- Built-in localhost allowlist returned by `localhostAllowedHostnames` and `localhostAllowedOrigins`. -/
def localhostAllowlist : List (List UInt16) :=
  [utf16 "localhost", utf16 "127.0.0.1", utf16 "[::1]"]

/-- A JSON-RPC 2.0 error payload carrying `code := -32000`, a string error message, and `id := null`. -/
def isForbiddenJsonRpcErrorPayload (payload : Unknown) : Prop :=
  ∃ entries errEntries msg,
    payload = .object entries ∧
    entries.lookup (utf16 "jsonrpc") = some (.string (utf16 "2.0")) ∧
    entries.lookup (utf16 "error") = some (.object errEntries) ∧
    errEntries.lookup (utf16 "code") = some (.number (-32000)) ∧
    errEntries.lookup (utf16 "message") = some (.string msg) ∧
    entries.lookup (utf16 "id") = some .null

/-- Recorded-effect behavior of the Node `hostHeaderValidation` guard: when `req` is non-nullish and
passes `validateHostHeader` against `allowedHostnames`, it returns `true` with unchanged effects;
when `req` fails validation and `res` is non-nullish, it writes `writeHead 403` with JSON content
type and `end` with a JSON-RPC 2.0 error payload (`code := -32000`, `id := null`) and returns
`false`. Nullish `req` (or nullish `res` on rejection) throws without emitting HTTP responses. -/
def nodeHostGuardRelation (urlBoundary : UrlBoundary) (hostHeader : Option (List UInt16))
    (allowedHostnames : List (List UInt16))
    (s₀ : McpMiddlewareNode.Eff) (req res : Val) (s₁ : McpMiddlewareNode.Eff) (outcome : Sum Bool Val) : Prop :=
  (IsNonNullish req →
    (hostHeaderPasses urlBoundary allowedHostnames hostHeader →
      outcome = .inl true ∧ s₁ = s₀) ∧
    (¬ hostHeaderPasses urlBoundary allowedHostnames hostHeader →
      (IsNonNullish res →
        outcome = .inl false ∧
        ∃ headers payload,
          headers = .object [(utf16 "Content-Type", .string (utf16 "application/json"))] ∧
          isForbiddenJsonRpcErrorPayload payload ∧
          s₁ = s₀ ++ [.writeHead 403 headers, .endBody (.string (Json.render payload))]) ∧
      (¬ IsNonNullish res → ∃ thrown, outcome = .inr thrown ∧ s₁ = s₀))) ∧
  (¬ IsNonNullish req → ∃ thrown, outcome = .inr thrown ∧ s₁ = s₀)

/-- Recorded-effect behavior of the Node `originValidation` guard: when `req` is non-nullish and
passes `validateOriginHeader` against `allowedOriginHostnames`, it returns `true` with unchanged
effects; when `req` fails validation and `res` is non-nullish, it writes `writeHead 403` with JSON
content type and `end` with a JSON-RPC 2.0 error payload (`code := -32000`, `id := null`) and
returns `false`. Nullish `req` (or nullish `res` on rejection) throws without emitting HTTP
responses. -/
def nodeOriginGuardRelation (urlBoundary : UrlBoundary) (originHeader : Option (List UInt16))
    (allowedOriginHostnames : List (List UInt16))
    (s₀ : McpMiddlewareNode.Eff) (req res : Val) (s₁ : McpMiddlewareNode.Eff) (outcome : Sum Bool Val) : Prop :=
  (IsNonNullish req →
    (originHeaderPasses urlBoundary allowedOriginHostnames originHeader →
      outcome = .inl true ∧ s₁ = s₀) ∧
    (¬ originHeaderPasses urlBoundary allowedOriginHostnames originHeader →
      (IsNonNullish res →
        outcome = .inl false ∧
        ∃ headers payload,
          headers = .object [(utf16 "Content-Type", .string (utf16 "application/json"))] ∧
          isForbiddenJsonRpcErrorPayload payload ∧
          s₁ = s₀ ++ [.writeHead 403 headers, .endBody (.string (Json.render payload))]) ∧
      (¬ IsNonNullish res → ∃ thrown, outcome = .inr thrown ∧ s₁ = s₀))) ∧
  (¬ IsNonNullish req → ∃ thrown, outcome = .inr thrown ∧ s₁ = s₀)

end McpMiddlewareNode.Intent
