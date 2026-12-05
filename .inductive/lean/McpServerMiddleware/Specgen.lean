import McpServerMiddleware.Models.UrlParserBoundary

/-! Specgen intent backing

[[backing]]
cardIds = ["01a2455a-d7d9-73d2-aa26-c6e2132b0764"] # host-header-missing-rejected
theorem = "McpServerMiddleware.«a missing Host header is rejected with missing_host»"
module = "McpServerMiddleware.Proof.hostHeaderMissingRejected"
explanation = "For every allowlist, when the Host header is undefined, null or empty, a returned result is a rejection (ok false) with error code missing_host. No trusted boundary is reached."
proposition = "McpServerMiddleware.Specgen.«a missing Host header is rejected with missing_host»"
files = [{ path = ".inductive/lean/McpServerMiddleware/Proof/hostHeaderMissingRejected.lean", purpose = "Prove the missing Host header claim for validateHostHeader." }]

[[backing]]
cardIds = ["01a2455a-d8c3-738d-a9f7-2df0bec7ce05"] # host-header-allowlist-enforced
theorem = "McpServerMiddleware.«a Host header is accepted only when its parsed hostname is allowlisted»"
module = "McpServerMiddleware.Proof.hostHeaderAllowlistEnforced"
explanation = "Modulo the trusted URL boundary (new URL throws iff the input is invalid, and URL.hostname returns the parsed hostname, here an abstract parser model), a present Host header parsed as http:// plus the header is accepted with that parsed hostname exactly when the hostname is allowlisted; an unparsable header is rejected with invalid_host_header and a parsed but non-allowlisted hostname with invalid_host."
proposition = "McpServerMiddleware.Specgen.«a Host header is accepted only when its parsed hostname is allowlisted»"
files = [{ path = ".inductive/lean/McpServerMiddleware/Proof/hostHeaderAllowlistEnforced.lean", purpose = "Prove the Host allowlist claim for validateHostHeader under the URL contracts." }]

[[backing]]
cardIds = ["01a2455a-da9d-754f-bfb7-4ff22807c701"] # origin-header-absent-allowed
theorem = "McpServerMiddleware.«an absent Origin header is allowed»"
module = "McpServerMiddleware.Proof.originHeaderAbsentAllowed"
explanation = "For every allowlist, when the Origin header is undefined, null or empty, a returned result is ok true. No trusted boundary is reached."
proposition = "McpServerMiddleware.Specgen.«an absent Origin header is allowed»"
files = [{ path = ".inductive/lean/McpServerMiddleware/Proof/originHeaderAbsentAllowed.lean", purpose = "Prove the absent Origin header claim for validateOriginHeader." }]

[[backing]]
cardIds = ["01a2455a-db87-77f9-8b21-045271c0c613"] # origin-header-deny-on-failure
theorem = "McpServerMiddleware.«an unparsable or hostless Origin header is rejected with invalid_origin_header»"
module = "McpServerMiddleware.Proof.originHeaderDenyOnFailure"
explanation = "Modulo the trusted URL boundary (abstract parser model for new URL and URL.hostname), a present Origin header that does not parse, or parses with an empty hostname, is rejected with ok false and error code invalid_origin_header."
proposition = "McpServerMiddleware.Specgen.«an unparsable or hostless Origin header is rejected with invalid_origin_header»"
files = [{ path = ".inductive/lean/McpServerMiddleware/Proof/originHeaderDenyOnFailure.lean", purpose = "Prove the deny-on-failure claim for validateOriginHeader under the URL contracts." }]

[[backing]]
cardIds = ["01a2455a-dc86-736d-acf9-4eadd04a0138"] # origin-header-allowlist-and-scheme-rules
theorem = "McpServerMiddleware.«an Origin is accepted only by hostname or by a non-HTTP scheme wildcard»"
module = "McpServerMiddleware.Proof.originHeaderAllowlistAndSchemeRules"
explanation = "Modulo the trusted URL boundary (abstract parser model for new URL, URL.hostname and URL.protocol), a parsed Origin with a non-empty hostname is accepted (ok true, echoing the header and hostname) exactly when its hostname is allowlisted or its scheme is neither http: nor https: and scheme followed by //* is allowlisted; otherwise it is rejected with invalid_origin."
proposition = "McpServerMiddleware.Specgen.«an Origin is accepted only by hostname or by a non-HTTP scheme wildcard»"
files = [{ path = ".inductive/lean/McpServerMiddleware/Proof/originHeaderAllowlistAndSchemeRules.lean", purpose = "Prove the Origin allowlist and scheme rules claim for validateOriginHeader under the URL contracts." }]

[[blockers]]
cardId = "01a2455a-d9b3-717d-b20c-a1bfc44bbfd2" # host-header-response-403
reason = "The 403 status and the JSON-RPC body are passed to Response.json as an init object. The generated Response.json contract takes init as an opaque value with no heap ownership, so no contract under the trusted Fetch boundary can relate the response's status 403 to the status field of the object the code builds. The pass case (undefined) is expressible, but the complete claim is not without extending the trusted boundary."

[[blockers]]
cardId = "01a2455a-dd78-72b7-8118-7305dbc01611" # origin-header-response-403
reason = "The 403 status and the JSON-RPC body are passed to Response.json as an init object. The generated Response.json contract takes init as an opaque value with no heap ownership, so no contract under the trusted Fetch boundary can relate the response's status 403 to the status field of the object the code builds. The pass case (undefined) is expressible, but the complete claim is not without extending the trusted boundary."
-/

def McpServerMiddleware.Specgen.«a missing Host header is rejected with missing_host» : Prop := (
  ∀ {hlc : Iris.HasLC} {GF : Iris.BundledGFunctors}
    [Iris.InductiveLang.InductiveLangGS hlc GF] [McpServerMiddleware.Impls]
    (permission : InductiveLean.TypeScript.Perm),
    McpServerMiddleware.src.server.middleware.hostHeaderValidation.validateHostHeader.triple (GF := GF) permission
      (fun pre => McpServerMiddleware.Models.isMissingHeader pre.hostHeader)
      (fun post => ∃ message hostHeader hostname,
        post.ret = McpServerMiddleware.src.server.middleware.hostHeaderValidation.HostHeaderValidationResult.Model.false
          (McpServerMiddleware.Models.toUtf16 "missing_host") message hostHeader hostname)
      (fun _ => True)
)

def McpServerMiddleware.Specgen.«a Host header is accepted only when its parsed hostname is allowlisted» : Prop := (
  ∀ {hlc : Iris.HasLC} {GF : Iris.BundledGFunctors}
    [Iris.InductiveLang.InductiveLangGS hlc GF] [McpServerMiddleware.Impls]
    (permission : InductiveLean.TypeScript.Perm)
    (parser : McpServerMiddleware.Models.UrlParserModel),
    McpServerMiddleware.URL.new.triple (GF := GF)
      (McpServerMiddleware.Models.urlNewRequires parser) (McpServerMiddleware.Models.urlNewEnsures parser)
      (McpServerMiddleware.Models.urlNewThrows parser) →
    McpServerMiddleware.URL.hostname.triple (GF := GF)
      (McpServerMiddleware.Models.urlHostnameRequires parser) (McpServerMiddleware.Models.urlHostnameEnsures parser) →
    McpServerMiddleware.src.server.middleware.hostHeaderValidation.validateHostHeader.triple (GF := GF) permission
      (fun pre => ∃ header, pre.hostHeader = some (some header) ∧ header ≠ [])
      (fun post => ∀ header, post.old.hostHeader = some (some header) →
        ∀ parts, parser.parse (McpServerMiddleware.Models.httpUrlPrefix ++ header) = some parts →
          (parts.hostname ∈ post.old.allowedHostnames →
            post.ret = McpServerMiddleware.src.server.middleware.hostHeaderValidation.HostHeaderValidationResult.Model.true
              parts.hostname) ∧
          (parts.hostname ∉ post.old.allowedHostnames →
            ∃ message hostHeader hostname,
              post.ret = McpServerMiddleware.src.server.middleware.hostHeaderValidation.HostHeaderValidationResult.Model.false
                (McpServerMiddleware.Models.toUtf16 "invalid_host") message hostHeader hostname))
      (fun _ => True) ∧
    McpServerMiddleware.src.server.middleware.hostHeaderValidation.validateHostHeader.triple (GF := GF) permission
      (fun pre => ∃ header, pre.hostHeader = some (some header) ∧ header ≠ [] ∧
        parser.parse (McpServerMiddleware.Models.httpUrlPrefix ++ header) = none)
      (fun post => ∃ message hostHeader hostname,
        post.ret = McpServerMiddleware.src.server.middleware.hostHeaderValidation.HostHeaderValidationResult.Model.false
          (McpServerMiddleware.Models.toUtf16 "invalid_host_header") message hostHeader hostname)
      (fun _ => True)
)

def McpServerMiddleware.Specgen.«an absent Origin header is allowed» : Prop := (
  ∀ {hlc : Iris.HasLC} {GF : Iris.BundledGFunctors}
    [Iris.InductiveLang.InductiveLangGS hlc GF] [McpServerMiddleware.Impls]
    (permission : InductiveLean.TypeScript.Perm),
    McpServerMiddleware.src.server.middleware.originValidation.validateOriginHeader.triple (GF := GF) permission
      (fun pre => McpServerMiddleware.Models.isMissingHeader pre.originHeader)
      (fun post => ∃ origin hostname,
        post.ret = McpServerMiddleware.src.server.middleware.originValidation.OriginValidationResult.Model.true
          origin hostname)
      (fun _ => True)
)

def McpServerMiddleware.Specgen.«an unparsable or hostless Origin header is rejected with invalid_origin_header» : Prop := (
  ∀ {hlc : Iris.HasLC} {GF : Iris.BundledGFunctors}
    [Iris.InductiveLang.InductiveLangGS hlc GF] [McpServerMiddleware.Impls]
    (permission : InductiveLean.TypeScript.Perm)
    (parser : McpServerMiddleware.Models.UrlParserModel),
    McpServerMiddleware.URL.new.triple (GF := GF)
      (McpServerMiddleware.Models.urlNewRequires parser) (McpServerMiddleware.Models.urlNewEnsures parser)
      (McpServerMiddleware.Models.urlNewThrows parser) →
    McpServerMiddleware.URL.hostname.triple (GF := GF)
      (McpServerMiddleware.Models.urlHostnameRequires parser) (McpServerMiddleware.Models.urlHostnameEnsures parser) →
    McpServerMiddleware.URL.protocol.triple (GF := GF)
      (McpServerMiddleware.Models.urlProtocolRequires parser) (McpServerMiddleware.Models.urlProtocolEnsures parser) →
    McpServerMiddleware.src.server.middleware.originValidation.validateOriginHeader.triple (GF := GF) permission
      (fun pre => ∃ header, pre.originHeader = some (some header) ∧ header ≠ [] ∧
        (parser.parse header = none ∨ ∃ parts, parser.parse header = some parts ∧ parts.hostname = []))
      (fun post => ∃ message originHeader hostname,
        post.ret = McpServerMiddleware.src.server.middleware.originValidation.OriginValidationResult.Model.false
          (McpServerMiddleware.Models.toUtf16 "invalid_origin_header") message originHeader hostname)
      (fun _ => True)
)

def McpServerMiddleware.Specgen.«an Origin is accepted only by hostname or by a non-HTTP scheme wildcard» : Prop := (
  ∀ {hlc : Iris.HasLC} {GF : Iris.BundledGFunctors}
    [Iris.InductiveLang.InductiveLangGS hlc GF] [McpServerMiddleware.Impls]
    (permission : InductiveLean.TypeScript.Perm)
    (parser : McpServerMiddleware.Models.UrlParserModel),
    McpServerMiddleware.URL.new.triple (GF := GF)
      (McpServerMiddleware.Models.urlNewRequires parser) (McpServerMiddleware.Models.urlNewEnsures parser)
      (McpServerMiddleware.Models.urlNewThrows parser) →
    McpServerMiddleware.URL.hostname.triple (GF := GF)
      (McpServerMiddleware.Models.urlHostnameRequires parser) (McpServerMiddleware.Models.urlHostnameEnsures parser) →
    McpServerMiddleware.URL.protocol.triple (GF := GF)
      (McpServerMiddleware.Models.urlProtocolRequires parser) (McpServerMiddleware.Models.urlProtocolEnsures parser) →
    McpServerMiddleware.src.server.middleware.originValidation.validateOriginHeader.triple (GF := GF) permission
      (fun pre => ∃ header parts, pre.originHeader = some (some header) ∧ header ≠ [] ∧
        parser.parse header = some parts ∧ parts.hostname ≠ [])
      (fun post => ∀ header parts, post.old.originHeader = some (some header) →
        parser.parse header = some parts → parts.hostname ≠ [] →
          (McpServerMiddleware.Models.originAllowed post.old.allowedOriginHostnames parts →
            post.ret = McpServerMiddleware.src.server.middleware.originValidation.OriginValidationResult.Model.true
              (some header) (some parts.hostname)) ∧
          (¬ McpServerMiddleware.Models.originAllowed post.old.allowedOriginHostnames parts →
            ∃ message originHeader hostname,
              post.ret = McpServerMiddleware.src.server.middleware.originValidation.OriginValidationResult.Model.false
                (McpServerMiddleware.Models.toUtf16 "invalid_origin") message originHeader hostname))
      (fun _ => True)
)
