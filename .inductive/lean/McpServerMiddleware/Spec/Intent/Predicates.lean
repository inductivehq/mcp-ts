import McpServerMiddleware.Triple.src.server.middleware.hostHeaderValidation.Triples.Defs
import McpServerMiddleware.Triple.src.server.middleware.originValidation.Triples.Defs
import InductiveLean.Web

namespace McpServerMiddleware.Intent
open Iris Iris.InductiveLang InductiveLean InductiveLean.TypeScript InductiveLean.Web

/-- A request value that is neither `null` nor `undefined`, as its TypeScript type `Request` guarantees. -/
def IsNonNullish (value : Val) : Prop := value ≠ il_val(null) ∧ value ≠ il_val(undefined)

/-- A header that is missing, `null`, `undefined` or the empty string. -/
def HeaderAbsent (header : Option (Option (List UInt16))) : Prop :=
  header = none ∨ header = some none ∨ header = some (some [])

/-- Host header validation rejects an absent Host header with error code `missing_host`. -/
def hostHeaderMissingRejected (hostHeader : Option (Option (List UInt16)))
    (result : McpServerMiddleware.src.server.middleware.hostHeaderValidation.HostHeaderValidationResult.Model) : Prop :=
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
    (result : McpServerMiddleware.src.server.middleware.hostHeaderValidation.HostHeaderValidationResult.Model) : Prop :=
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
    (result : McpServerMiddleware.src.server.middleware.originValidation.OriginValidationResult.Model) : Prop :=
  HeaderAbsent originHeader → ∃ origin hostname, result = .true origin hostname

/-- Origin validation rejects a present Origin header that does not parse, or parses with an empty
hostname, with error code `invalid_origin_header`. -/
def originHeaderUnparseableDenied (urlBoundary : UrlBoundary) (originHeader : Option (Option (List UInt16)))
    (result : McpServerMiddleware.src.server.middleware.originValidation.OriginValidationResult.Model) : Prop :=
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
    (result : McpServerMiddleware.src.server.middleware.originValidation.OriginValidationResult.Model) : Prop :=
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

/-- `response` is a 403 JSON-RPC 2.0 error response with code -32000 and id null, built by
`Response.json`. -/
def isForbiddenJsonRpcResponse (fetchBoundary : FetchBoundary) (response : Val) : Prop :=
  ∃ data init, fetchBoundary.responseJsonEnsures data init response ∧
    responseInitStatus init = some 403 ∧
    unknownStringField data (utf16 "jsonrpc") = some (utf16 "2.0") ∧
    unknownIntField (data.get (utf16 "error")) (utf16 "code") = some (-32000) ∧
    data.get (utf16 "id") = .null

/-- With the request's Host header passing validation the result is `undefined`; otherwise it is a
403 JSON-RPC error response. -/
def hostResponseForbidsInvalidHost (urlBoundary : UrlBoundary) (fetchBoundary : FetchBoundary)
    (request : Val) (allowedHostnames : List (List UInt16)) (result : Option Val) : Prop :=
  (hostHeaderPasses urlBoundary allowedHostnames (fetchBoundary.requestHeader request (utf16 "host")) →
    result = none) ∧
  (¬ hostHeaderPasses urlBoundary allowedHostnames (fetchBoundary.requestHeader request (utf16 "host")) →
    ∃ response, result = some response ∧ isForbiddenJsonRpcResponse fetchBoundary response)

/-- With the request's Origin header passing validation the result is `undefined`; otherwise it is
a 403 JSON-RPC error response. -/
def originResponseForbidsInvalidOrigin (urlBoundary : UrlBoundary) (fetchBoundary : FetchBoundary)
    (request : Val) (allowedOriginHostnames : List (List UInt16)) (result : Option Val) : Prop :=
  (originHeaderPasses urlBoundary allowedOriginHostnames (fetchBoundary.requestHeader request (utf16 "origin")) →
    result = none) ∧
  (¬ originHeaderPasses urlBoundary allowedOriginHostnames (fetchBoundary.requestHeader request (utf16 "origin")) →
    ∃ response, result = some response ∧ isForbiddenJsonRpcResponse fetchBoundary response)

end McpServerMiddleware.Intent
