import McpServerMiddleware.Triple.src.server.middleware.hostHeaderValidation.Triples.Defs
import McpServerMiddleware.Triple.src.server.middleware.originValidation.Triples.Defs
import McpServerMiddleware.Spec.URL.hostname
import McpServerMiddleware.Spec.URL.new
import McpServerMiddleware.Spec.URL.protocol

/-! Specgen intent backing

[[backing]]
cardIds = ["01a2455a-d7d9-73d2-aa26-c6e2132b0764"] # host-header-missing-rejected
theorem = "McpServerMiddleware.«a missing or empty Host header is rejected as missing_host»"
module = "McpServerMiddleware.Proof.HostHeaderMissingRejected"
explanation = "For every allowlist, validateHostHeader never throws and, when the Host header is undefined, null or the empty string, returns ok false with error code missing_host. The generated contracts of the external URL.hostname and new URL are premises because the validator reaches them; they are not used for this case."
proposition = "McpServerMiddleware.Specgen.«a missing or empty Host header is rejected as missing_host»"
files = [{ path = ".inductive/lean/McpServerMiddleware/Proof/HostHeaderMissingRejected.lean", purpose = "Prove the missing Host header claim from the generated triple of validateHostHeader." }]

[[backing]]
cardIds = ["01a2455a-da9d-754f-bfb7-4ff22807c701"] # origin-header-absent-allowed
theorem = "McpServerMiddleware.«a missing or empty Origin header is allowed»"
module = "McpServerMiddleware.Proof.OriginHeaderAbsentAllowed"
explanation = "For every allowlist, validateOriginHeader never throws and, when the Origin header is undefined, null or the empty string, returns ok true. The generated contracts of the external new URL, URL.hostname and URL.protocol are premises because the validator reaches them; they are not used for this case."
proposition = "McpServerMiddleware.Specgen.«a missing or empty Origin header is allowed»"
files = [{ path = ".inductive/lean/McpServerMiddleware/Proof/OriginHeaderAbsentAllowed.lean", purpose = "Prove the absent Origin header claim from the generated triple of validateOriginHeader." }]

[[blockers]]
cardId = "01a2455a-d8c3-738d-a9f7-2df0bec7ce05" # host-header-allowlist-enforced
reason = "The claim is about which Host values parse as an HTTP URL and what hostname that parse yields. URL parsing is an external with no model: the generated contracts of new URL and URL.hostname say nothing about the parsed value, and the project has no trusted URL model. A statement over only the returned hostname would leave the parsing part uncovered."

[[blockers]]
cardId = "01a2455a-d9b3-717d-b20c-a1bfc44bbfd2" # host-header-response-403
reason = "The claim says the result is a 403 JSON-RPC 2.0 response with code -32000 and id null. Request.headers, Headers.get and Response.json are externals whose generated contracts say nothing about the headers read or the status and body of the response, and the project has no trusted model of them. The result also depends on URL parsing, which has no model."

[[blockers]]
cardId = "01a2455a-db87-77f9-8b21-045271c0c613" # origin-header-deny-on-failure
reason = "The claim is about which Origin values fail to parse as a URL and which parse with an empty hostname. URL parsing is an external with no model: the generated contracts of new URL and URL.hostname say nothing about the parsed value, and the project has no trusted URL model."

[[blockers]]
cardId = "01a2455a-dc86-736d-acf9-4eadd04a0138" # origin-header-allowlist-and-scheme-rules
reason = "The claim is about the hostname and scheme that parsing an Origin yields. The generated contracts of new URL, URL.hostname and URL.protocol say nothing about the parsed value, and the project has no trusted URL model."

[[blockers]]
cardId = "01a2455a-dd78-72b7-8118-7305dbc01611" # origin-header-response-403
reason = "The claim says the result is a 403 JSON-RPC 2.0 response with code -32000 and id null. Request.headers, Headers.get and Response.json are externals whose generated contracts say nothing about the headers read or the status and body of the response, and the project has no trusted model of them. The result also depends on URL parsing, which has no model."
-/

def McpServerMiddleware.Specgen.«a missing or empty Host header is rejected as missing_host» : Prop := (
  ∀ {hlc : Iris.HasLC} {GF : Iris.BundledGFunctors}
    [Iris.InductiveLang.InductiveLangGS hlc GF] [McpServerMiddleware.Impls]
    (permission : InductiveLean.TypeScript.Perm),
    McpServerMiddleware.URL.hostname.spec (GF := GF) →
    McpServerMiddleware.URL.new.spec (GF := GF) →
    McpServerMiddleware.src.server.middleware.hostHeaderValidation.validateHostHeader.triple (GF := GF) permission
      (fun pre => pre.hostHeader = none ∨ pre.hostHeader = some none ∨ pre.hostHeader = some (some []))
      (fun post =>
        ∃ message hostHeaderEcho hostname,
          post.ret = McpServerMiddleware.src.server.middleware.hostHeaderValidation.HostHeaderValidationResult.Model.false
            [0x6D, 0x69, 0x73, 0x73, 0x69, 0x6E, 0x67, 0x5F, 0x68, 0x6F, 0x73, 0x74]
            message hostHeaderEcho hostname)
      (fun _ => False)
)

def McpServerMiddleware.Specgen.«a missing or empty Origin header is allowed» : Prop := (
  ∀ {hlc : Iris.HasLC} {GF : Iris.BundledGFunctors}
    [Iris.InductiveLang.InductiveLangGS hlc GF] [McpServerMiddleware.Impls]
    (permission : InductiveLean.TypeScript.Perm),
    McpServerMiddleware.URL.new.spec (GF := GF) →
    McpServerMiddleware.URL.hostname.spec (GF := GF) →
    McpServerMiddleware.URL.protocol.spec (GF := GF) →
    McpServerMiddleware.src.server.middleware.originValidation.validateOriginHeader.triple (GF := GF) permission
      (fun pre => pre.originHeader = none ∨ pre.originHeader = some none ∨ pre.originHeader = some (some []))
      (fun post =>
        ∃ origin hostname,
          post.ret = McpServerMiddleware.src.server.middleware.originValidation.OriginValidationResult.Model.true
            origin hostname)
      (fun _ => False)
)
