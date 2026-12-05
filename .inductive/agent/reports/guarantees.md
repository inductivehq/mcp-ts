# Guarantee report

## Verified (7)

- ✅ `protocol-era-version-partition (01a2455a-b886-757f-a752-03b1ee2adf60)`: legacyProtocolVersions returns only versions strictly before '2026-07-28' and modernProtocolVersions returns only versions greater than or equal to '2026-07-28', each preserving the input list's order.
  - `McpProtocolEras.«legacy and modern version lists partition a list by the first modern version and keep its order»`: For every permission and every version list, a returned legacyProtocolVersions result is exactly the input versions strictly before 2026-07-28 in UTF-16 lexicographic order, in input order, and a returned modernProtocolVersions result is exactly the versions not before it, in input order. Throwing is not constrained by the card.
  - proof: 1 backing clause verified in `.inductive/lean/McpProtocolEras/Proof/protocolEraVersionPartition.lean`
  - .inductive/lean/McpProtocolEras/Proof/protocolEraVersionPartition.lean: Lean checks finished at 2026-12-05T19:17:15.786Z
- ✅ `host-header-missing-rejected (01a2455a-d7d9-73d2-aa26-c6e2132b0764)`: Host header validation rejects a missing, null, undefined, or empty Host header with ok false and error code missing_host.
  - `McpServerMiddleware.«a missing Host header is rejected with missing_host»`: For every allowlist, when the Host header is undefined, null or empty, a returned result is a rejection (ok false) with error code missing_host. No trusted boundary is reached.
  - proof: 1 backing clause verified in `.inductive/lean/McpServerMiddleware/Proof/hostHeaderMissingRejected.lean`
  - .inductive/lean/McpServerMiddleware/Proof/hostHeaderMissingRejected.lean: Lean checks finished at 2026-12-05T19:17:15.786Z
- ✅ `host-header-allowlist-enforced (01a2455a-d8c3-738d-a9f7-2df0bec7ce05)`: Host header validation accepts a Host header only when it parses as an HTTP URL whose hostname appears in the allowed hostnames list, returning ok true with that parsed hostname; otherwise it rejects with ok false and error code invalid_host_header or invalid_host.
  - `McpServerMiddleware.«a Host header is accepted only when its parsed hostname is allowlisted»`: Modulo the trusted URL boundary (new URL throws iff the input is invalid, and URL.hostname returns the parsed hostname, here an abstract parser model), a present Host header parsed as http:// plus the header is accepted with that parsed hostname exactly when the hostname is allowlisted; an unparsable header is rejected with invalid_host_header and a parsed but non-allowlisted hostname with invalid_host.
  - proof: 1 backing clause verified in `.inductive/lean/McpServerMiddleware/Proof/hostHeaderAllowlistEnforced.lean`
  - .inductive/lean/McpServerMiddleware/Proof/hostHeaderAllowlistEnforced.lean: Lean checks finished at 2026-12-05T19:17:15.786Z
- ✅ `origin-header-absent-allowed (01a2455a-da9d-754f-bfb7-4ff22807c701)`: Origin header validation allows requests with a missing, null, undefined, or empty Origin header, returning ok true.
  - `McpServerMiddleware.«an absent Origin header is allowed»`: For every allowlist, when the Origin header is undefined, null or empty, a returned result is ok true. No trusted boundary is reached.
  - proof: 1 backing clause verified in `.inductive/lean/McpServerMiddleware/Proof/originHeaderAbsentAllowed.lean`
  - .inductive/lean/McpServerMiddleware/Proof/originHeaderAbsentAllowed.lean: Lean checks finished at 2026-12-05T19:17:15.786Z
- ✅ `origin-header-deny-on-failure (01a2455a-db87-77f9-8b21-045271c0c613)`: Origin header validation rejects any present Origin header that cannot be parsed as a URL or whose parsed hostname is empty (including opaque null origins) with ok false and error code invalid_origin_header.
  - `McpServerMiddleware.«an unparsable or hostless Origin header is rejected with invalid_origin_header»`: Modulo the trusted URL boundary (abstract parser model for new URL and URL.hostname), a present Origin header that does not parse, or parses with an empty hostname, is rejected with ok false and error code invalid_origin_header.
  - proof: 1 backing clause verified in `.inductive/lean/McpServerMiddleware/Proof/originHeaderDenyOnFailure.lean`
  - .inductive/lean/McpServerMiddleware/Proof/originHeaderDenyOnFailure.lean: Lean checks finished at 2026-12-05T19:17:15.786Z
- ✅ `origin-header-allowlist-and-scheme-rules (01a2455a-dc86-736d-acf9-4eadd04a0138)`: Origin header validation accepts a parsed Origin with a non-empty hostname only when its hostname is in the allowlist or its non-HTTP(S) scheme matches a '\<scheme>//\*' wildcard in the allowlist; http://\* and https://\* wildcards are never honored, and disallowed origins fail with error code invalid_origin.
  - `McpServerMiddleware.«an Origin is accepted only by hostname or by a non-HTTP scheme wildcard»`: Modulo the trusted URL boundary (abstract parser model for new URL, URL.hostname and URL.protocol), a parsed Origin with a non-empty hostname is accepted (ok true, echoing the header and hostname) exactly when its hostname is allowlisted or its scheme is neither http: nor https: and scheme followed by //\* is allowlisted; otherwise it is rejected with invalid_origin.
  - proof: 1 backing clause verified in `.inductive/lean/McpServerMiddleware/Proof/originHeaderAllowlistAndSchemeRules.lean`
  - .inductive/lean/McpServerMiddleware/Proof/originHeaderAllowlistAndSchemeRules.lean: Lean checks finished at 2026-12-05T19:17:15.786Z
- ✅ `protocol-era-boundary (01a2455a-de6b-7709-ae69-deb9d33e624e)`: isModernProtocolVersion returns true if and only if the protocol version string is greater than or equal to '2026-07-28' in UTF-16 lexicographic order.
  - `McpProtocolEras.«a version is modern exactly when it is not before 2026-07-28 in UTF-16 order»`: For every version string, a returned isModernProtocolVersion result is true if and only if the string is greater than or equal to 2026-07-28 in UTF-16 code unit lexicographic order.
  - proof: 1 backing clause verified in `.inductive/lean/McpProtocolEras/Proof/protocolEraBoundary.lean`
  - .inductive/lean/McpProtocolEras/Proof/protocolEraBoundary.lean: Lean checks finished at 2026-12-05T19:17:15.786Z

## Pending confirmation (0)

_None._

## Confirmed but not verified (0)

_None._

## Not expressible (2)

- 🚫 `host-header-response-403 (01a2455a-d9b3-717d-b20c-a1bfc44bbfd2)`: hostHeaderValidationResponse returns undefined when the request's Host header passes validateHostHeader, and returns a 403 JSON-RPC 2.0 error response with code -32000 and id null when validation fails.
  - blocked by: The 403 status and the JSON-RPC body are passed to Response.json as an init object. The generated Response.json contract takes init as an opaque value with no heap ownership, so no contract under the trusted Fetch boundary can relate the response's status 403 to the status field of the object the code builds. The pass case (undefined) is expressible, but the complete claim is not without extending the trusted boundary.
- 🚫 `origin-header-response-403 (01a2455a-dd78-72b7-8118-7305dbc01611)`: originValidationResponse returns undefined when the request's Origin header passes validateOriginHeader, and returns a 403 JSON-RPC 2.0 error response with code -32000 and id null when validation fails.
  - blocked by: The 403 status and the JSON-RPC body are passed to Response.json as an init object. The generated Response.json contract takes init as an opaque value with no heap ownership, so no contract under the trusted Fetch boundary can relate the response's status 403 to the status field of the object the code builds. The pass case (undefined) is expressible, but the complete claim is not without extending the trusted boundary.

## Trusted boundaries

- WHATWG URL parsing (new URL(input), URL.hostname, URL.protocol) is a trusted runtime boundary: new URL(input) throws if and only if input is not a valid URL according to the runtime parser, and when it succeeds, URL.hostname and URL.protocol return the parsed URL's hostname and scheme (with trailing colon). Proofs quantify over an abstract URL parser model via the generated URL.new, URL.hostname, and URL.protocol contracts.
- Web Fetch Request/Headers/Response APIs (Request.headers, Headers.get, Response.json) are a trusted runtime boundary: req.headers.get(name) returns the request's header value for name (or null when absent), and Response.json(data, init) constructs an HTTP JSON Response from the passed JSON body data and response init options. Proofs assume contracts for Request.headers, Headers.get, and Response.json.
- Translation from human intent to formal statements and the connection to source remain trusted.
- The Lean axiom audit permits only propext, Classical.choice and Quot.sound.
