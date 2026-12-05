# Guarantee report

## Verified (4)

- ✅ `protocol-era-version-partition (01a2455a-b886-757f-a752-03b1ee2adf60)`: legacyProtocolVersions returns only versions strictly before '2026-07-28' and modernProtocolVersions returns only versions greater than or equal to '2026-07-28', each preserving the input list's order.
  - `McpProtocolEras.«legacy and modern protocol versions partition the list in order»`: For every supported-versions list, legacyProtocolVersions never throws and returns an order-preserving subsequence that holds every copy of each version before 2026-07-28 and nothing else; modernProtocolVersions does the same for versions from 2026-07-28 on. Versions compare as UTF-16 code unit lists.
  - proof: 1 backing clause verified in `.inductive/lean/McpProtocolEras/Proof/ProtocolEraPartition.lean`
  - .inductive/lean/McpProtocolEras/Proof/ProtocolEraPartition.lean: Lean checks finished at 2026-12-05T09:05:56.734Z
- ✅ `host-header-missing-rejected (01a2455a-d7d9-73d2-aa26-c6e2132b0764)`: Host header validation rejects a missing, null, undefined, or empty Host header with ok false and error code missing_host.
  - `McpServerMiddleware.«a missing or empty Host header is rejected as missing_host»`: For every allowlist, validateHostHeader never throws and, when the Host header is undefined, null or the empty string, returns ok false with error code missing_host. The generated contracts of the external URL.hostname and new URL are premises because the validator reaches them; they are not used for this case.
  - proof: 1 backing clause verified in `.inductive/lean/McpServerMiddleware/Proof/HostHeaderMissingRejected.lean`
  - .inductive/lean/McpServerMiddleware/Proof/HostHeaderMissingRejected.lean: Lean checks finished at 2026-12-05T09:05:56.734Z
- ✅ `origin-header-absent-allowed (01a2455a-da9d-754f-bfb7-4ff22807c701)`: Origin header validation allows requests with a missing, null, undefined, or empty Origin header, returning ok true.
  - `McpServerMiddleware.«a missing or empty Origin header is allowed»`: For every allowlist, validateOriginHeader never throws and, when the Origin header is undefined, null or the empty string, returns ok true. The generated contracts of the external new URL, URL.hostname and URL.protocol are premises because the validator reaches them; they are not used for this case.
  - proof: 1 backing clause verified in `.inductive/lean/McpServerMiddleware/Proof/OriginHeaderAbsentAllowed.lean`
  - .inductive/lean/McpServerMiddleware/Proof/OriginHeaderAbsentAllowed.lean: Lean checks finished at 2026-12-05T09:05:56.734Z
- ✅ `protocol-era-boundary (01a2455a-de6b-7709-ae69-deb9d33e624e)`: isModernProtocolVersion returns true if and only if the protocol version string is greater than or equal to '2026-07-28' in UTF-16 lexicographic order.
  - `McpProtocolEras.«a protocol version is modern exactly when it is at least 2026-07-28»`: isModernProtocolVersion never throws and returns true exactly when the version is at least 2026-07-28 in UTF-16 lexicographic order.
  - proof: 1 backing clause verified in `.inductive/lean/McpProtocolEras/Proof/ProtocolEraBoundary.lean`
  - .inductive/lean/McpProtocolEras/Proof/ProtocolEraBoundary.lean: Lean checks finished at 2026-12-05T09:05:56.734Z

## Pending confirmation (0)

_None._

## Confirmed but not verified (0)

_None._

## Not expressible (5)

- 🚫 `host-header-allowlist-enforced (01a2455a-d8c3-738d-a9f7-2df0bec7ce05)`: Host header validation accepts a Host header only when it parses as an HTTP URL whose hostname appears in the allowed hostnames list, returning ok true with that parsed hostname; otherwise it rejects with ok false and error code invalid_host_header or invalid_host.
  - blocked by: The claim is about which Host values parse as an HTTP URL and what hostname that parse yields. URL parsing is an external with no model: the generated contracts of new URL and URL.hostname say nothing about the parsed value, and the project has no trusted URL model. A statement over only the returned hostname would leave the parsing part uncovered.
- 🚫 `host-header-response-403 (01a2455a-d9b3-717d-b20c-a1bfc44bbfd2)`: hostHeaderValidationResponse returns undefined when the request's Host header passes validateHostHeader, and returns a 403 JSON-RPC 2.0 error response with code -32000 and id null when validation fails.
  - blocked by: The claim says the result is a 403 JSON-RPC 2.0 response with code -32000 and id null. Request.headers, Headers.get and Response.json are externals whose generated contracts say nothing about the headers read or the status and body of the response, and the project has no trusted model of them. The result also depends on URL parsing, which has no model.
- 🚫 `origin-header-deny-on-failure (01a2455a-db87-77f9-8b21-045271c0c613)`: Origin header validation rejects any present Origin header that cannot be parsed as a URL or whose parsed hostname is empty (including opaque null origins) with ok false and error code invalid_origin_header.
  - blocked by: The claim is about which Origin values fail to parse as a URL and which parse with an empty hostname. URL parsing is an external with no model: the generated contracts of new URL and URL.hostname say nothing about the parsed value, and the project has no trusted URL model.
- 🚫 `origin-header-allowlist-and-scheme-rules (01a2455a-dc86-736d-acf9-4eadd04a0138)`: Origin header validation accepts a parsed Origin with a non-empty hostname only when its hostname is in the allowlist or its non-HTTP(S) scheme matches a '\<scheme>//\*' wildcard in the allowlist; http://\* and https://\* wildcards are never honored, and disallowed origins fail with error code invalid_origin.
  - blocked by: The claim is about the hostname and scheme that parsing an Origin yields. The generated contracts of new URL, URL.hostname and URL.protocol say nothing about the parsed value, and the project has no trusted URL model.
- 🚫 `origin-header-response-403 (01a2455a-dd78-72b7-8118-7305dbc01611)`: originValidationResponse returns undefined when the request's Origin header passes validateOriginHeader, and returns a 403 JSON-RPC 2.0 error response with code -32000 and id null when validation fails.
  - blocked by: The claim says the result is a 403 JSON-RPC 2.0 response with code -32000 and id null. Request.headers, Headers.get and Response.json are externals whose generated contracts say nothing about the headers read or the status and body of the response, and the project has no trusted model of them. The result also depends on URL parsing, which has no model.

## Trusted boundaries

- Translation from human intent to formal statements and the connection to source remain trusted.
- The Lean axiom audit permits only propext, Classical.choice and Quot.sound.
