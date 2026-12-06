# Guarantee report

## Verified (9)

- ✅ `protocol-era-version-partition (01a2455a-b886-757f-a752-03b1ee2adf60)`: legacyProtocolVersions returns only versions strictly before '2026-07-28' and modernProtocolVersions returns only versions greater than or equal to '2026-07-28', each preserving the input list's order.
  - `McpProtocolEras.«the era filters keep only legacy or only modern versions in order»`: legacyProtocolVersions returns exactly the input versions strictly before 2026-07-28 and modernProtocolVersions exactly those greater than or equal to it, in the input order, and neither throws. Order is Lean's lexicographic order on UTF-16 code units.
  - proof: 1 backing clause verified in `.inductive/lean/McpProtocolEras/Proof/Guarantees/ProtocolEraVersionPartition.lean`
  - .inductive/lean/McpProtocolEras/Proof/Guarantees/ProtocolEraVersionPartition.lean: Lean checks finished at 2026-12-05T22:52:48.739Z
- ✅ `host-header-missing-rejected (01a2455a-d7d9-73d2-aa26-c6e2132b0764)`: Host header validation rejects a missing, null, undefined, or empty Host header with ok false and error code missing_host.
  - `McpServerMiddleware.«a missing Host header is rejected with missing_host»`: Host header validation rejects an absent (missing, null, undefined or empty) Host header with ok false and error code missing_host. The call never throws. Assumes the URL boundary contracts for new URL, URL.hostname and URL.protocol (UrlContract); the missing-host case does not depend on them.
  - proof: 1 backing clause verified in `.inductive/lean/McpServerMiddleware/Proof/Guarantees/HostHeaderMissingRejected.lean`
  - .inductive/lean/McpServerMiddleware/Proof/Guarantees/HostHeaderMissingRejected.lean: Lean checks finished at 2026-12-05T22:52:48.739Z
- ✅ `host-header-allowlist-enforced (01a2455a-d8c3-738d-a9f7-2df0bec7ce05)`: Host header validation accepts a Host header only when it parses as an HTTP URL whose hostname appears in the allowed hostnames list, returning ok true with that parsed hostname; otherwise it rejects with ok false and error code invalid_host_header or invalid_host.
  - `McpServerMiddleware.«a Host header is accepted only for an allowed hostname»`: A present Host header that parses as an HTTP URL (http:// plus the header) whose hostname is in the allowlist yields ok true with that parsed hostname; every other present header yields ok false with invalid_host_header or invalid_host. Assumes the WHATWG URL boundary (UrlContract) that new URL throws exactly when the parser rejects the input and that URL.hostname returns the parsed hostname.
  - proof: 1 backing clause verified in `.inductive/lean/McpServerMiddleware/Proof/Guarantees/HostHeaderAllowlistEnforced.lean`
  - .inductive/lean/McpServerMiddleware/Proof/Guarantees/HostHeaderAllowlistEnforced.lean: Lean checks finished at 2026-12-05T22:52:48.739Z
- ✅ `host-header-response-403 (01a2455a-d9b3-717d-b20c-a1bfc44bbfd2)`: hostHeaderValidationResponse returns undefined when the request's Host header passes validateHostHeader, and returns a 403 JSON-RPC 2.0 error response with code -32000 and id null when validation fails.
  - `McpServerMiddleware.«the Host response is undefined when valid and a 403 JSON-RPC error otherwise»`: When the request's host header (read through Request.headers and Headers.get) passes validation the result is undefined; otherwise it is a response built by Response.json with status 403 and a JSON-RPC 2.0 body with error code -32000 and id null. Assumes the URL boundary (UrlContract) and the Fetch boundary (FetchContract: Request.headers returns the request's non-nullish Headers, Headers.get looks a name up, Response.json returns the response related to its data and init); requires the request to be non-nullish, as its TypeScript type guarantees.
  - proof: 1 backing clause verified in `.inductive/lean/McpServerMiddleware/Proof/Guarantees/HostHeaderResponseForbidden.lean`
  - .inductive/lean/McpServerMiddleware/Proof/Guarantees/HostHeaderResponseForbidden.lean: Lean checks finished at 2026-12-05T22:52:48.739Z
- ✅ `origin-header-absent-allowed (01a2455a-da9d-754f-bfb7-4ff22807c701)`: Origin header validation allows requests with a missing, null, undefined, or empty Origin header, returning ok true.
  - `McpServerMiddleware.«an absent Origin header is allowed»`: Origin header validation returns ok true for a missing, null, undefined or empty Origin header, and never throws.
  - proof: 1 backing clause verified in `.inductive/lean/McpServerMiddleware/Proof/Guarantees/OriginHeaderAbsentAllowed.lean`
  - .inductive/lean/McpServerMiddleware/Proof/Guarantees/OriginHeaderAbsentAllowed.lean: Lean checks finished at 2026-12-05T22:52:48.739Z
- ✅ `origin-header-deny-on-failure (01a2455a-db87-77f9-8b21-045271c0c613)`: Origin header validation rejects any present Origin header that cannot be parsed as a URL or whose parsed hostname is empty (including opaque null origins) with ok false and error code invalid_origin_header.
  - `McpServerMiddleware.«an unparseable or hostless Origin header is rejected»`: A present non-empty Origin header that new URL rejects, or that parses with an empty hostname (such as the opaque null origin), yields ok false with invalid_origin_header. Assumes the WHATWG URL boundary (UrlContract).
  - proof: 1 backing clause verified in `.inductive/lean/McpServerMiddleware/Proof/Guarantees/OriginHeaderDeniedOnFailure.lean`
  - .inductive/lean/McpServerMiddleware/Proof/Guarantees/OriginHeaderDeniedOnFailure.lean: Lean checks finished at 2026-12-05T22:52:48.739Z
- ✅ `origin-header-allowlist-and-scheme-rules (01a2455a-dc86-736d-acf9-4eadd04a0138)`: Origin header validation accepts a parsed Origin with a non-empty hostname only when its hostname is in the allowlist or its non-HTTP(S) scheme matches a '\<scheme>//\*' wildcard in the allowlist; http://\* and https://\* wildcards are never honored, and disallowed origins fail with error code invalid_origin.
  - `McpServerMiddleware.«an Origin is accepted only by hostname or non-HTTP scheme wildcard»`: A parsed Origin with a non-empty hostname is accepted exactly when its hostname is allowlisted or its scheme (URL.protocol, with trailing colon) is neither http: nor https: and the allowlist holds \<scheme>//\*; http://\* and https:// wildcards are never honored, and every other such Origin fails with invalid_origin. Assumes the WHATWG URL boundary (UrlContract).
  - proof: 1 backing clause verified in `.inductive/lean/McpServerMiddleware/Proof/Guarantees/OriginHeaderAllowlistAndSchemeRules.lean`
  - .inductive/lean/McpServerMiddleware/Proof/Guarantees/OriginHeaderAllowlistAndSchemeRules.lean: Lean checks finished at 2026-12-05T22:52:48.739Z
- ✅ `origin-header-response-403 (01a2455a-dd78-72b7-8118-7305dbc01611)`: originValidationResponse returns undefined when the request's Origin header passes validateOriginHeader, and returns a 403 JSON-RPC 2.0 error response with code -32000 and id null when validation fails.
  - `McpServerMiddleware.«the Origin response is undefined when valid and a 403 JSON-RPC error otherwise»`: When the request's origin header passes validation the result is undefined; otherwise it is a Response.json response with status 403 and a JSON-RPC 2.0 body with error code -32000 and id null. Assumes the URL boundary (UrlContract) and the Fetch boundary (FetchContract); requires the request to be non-nullish, as its TypeScript type guarantees.
  - proof: 1 backing clause verified in `.inductive/lean/McpServerMiddleware/Proof/Guarantees/OriginHeaderResponseForbidden.lean`
  - .inductive/lean/McpServerMiddleware/Proof/Guarantees/OriginHeaderResponseForbidden.lean: Lean checks finished at 2026-12-05T22:52:48.739Z
- ✅ `protocol-era-boundary (01a2455a-de6b-7709-ae69-deb9d33e624e)`: isModernProtocolVersion returns true if and only if the protocol version string is greater than or equal to '2026-07-28' in UTF-16 lexicographic order.
  - `McpProtocolEras.«a version is modern exactly when it is at least 2026-07-28»`: isModernProtocolVersion returns true if and only if the version is greater than or equal to 2026-07-28 in UTF-16 lexicographic order (Lean's order on code-unit lists).
  - proof: 1 backing clause verified in `.inductive/lean/McpProtocolEras/Proof/Guarantees/ProtocolEraBoundary.lean`
  - .inductive/lean/McpProtocolEras/Proof/Guarantees/ProtocolEraBoundary.lean: Lean checks finished at 2026-12-05T22:52:48.739Z

## Pending confirmation (0)

_None._

## Confirmed but not verified (0)

_None._

## Not expressible (0)

_None._

## Trusted boundaries

- WHATWG URL parsing (new URL(input), URL.hostname, URL.protocol) is a trusted runtime boundary: new URL(input) throws if and only if input is not a valid URL according to the runtime parser, and when it succeeds, URL.hostname and URL.protocol return the parsed URL's hostname and scheme (with trailing colon). Proofs quantify over an abstract URL parser model via the generated URL.new, URL.hostname, and URL.protocol contracts.
- Web Fetch Request/Headers/Response APIs (Request.headers, Headers.get, Response.json) are a trusted runtime boundary: req.headers.get(name) returns the request's header value for name (or null when absent), and Response.json(data, init) constructs an HTTP JSON Response from the passed JSON body data and response init options. Proofs assume contracts for Request.headers, Headers.get, and Response.json.
- Translation from human intent to formal statements and the connection to source remain trusted.
- The Lean axiom audit permits only propext, Classical.choice and Quot.sound.
