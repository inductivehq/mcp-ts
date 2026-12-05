import McpServerMiddleware.Spec.Intent.Boundaries
import McpServerMiddleware.Spec.Intent.Predicates
import McpServerMiddleware.Triple.src.server.middleware.hostHeaderValidation.Triples.Defs
import McpServerMiddleware.Triple.src.server.middleware.originValidation.Triples.Defs

/-! Specgen intent backing

[[backing]]
cardIds = ["01a2455a-d7d9-73d2-aa26-c6e2132b0764"] # host-header-missing-rejected
theorem = "McpServerMiddleware.«a missing Host header is rejected with missing_host»"
module = "McpServerMiddleware.Proof.Guarantees.HostHeaderMissingRejected"
explanation = "Host header validation rejects an absent (missing, null, undefined or empty) Host header with ok false and error code missing_host. The call never throws. Assumes the URL boundary contracts for new URL, URL.hostname and URL.protocol (UrlContract); the missing-host case does not depend on them."
proposition = "McpServerMiddleware.Specgen.«a missing Host header is rejected with missing_host»"
files = [{ path = ".inductive/lean/McpServerMiddleware/Proof/Guarantees/HostHeaderMissingRejected.lean", purpose = "Prove the claim from the generated code's specs." }]

[[backing]]
cardIds = ["01a2455a-d8c3-738d-a9f7-2df0bec7ce05"] # host-header-allowlist-enforced
theorem = "McpServerMiddleware.«a Host header is accepted only for an allowed hostname»"
module = "McpServerMiddleware.Proof.Guarantees.HostHeaderAllowlistEnforced"
explanation = "A present Host header that parses as an HTTP URL (http:// plus the header) whose hostname is in the allowlist yields ok true with that parsed hostname; every other present header yields ok false with invalid_host_header or invalid_host. Assumes the WHATWG URL boundary (UrlContract) that new URL throws exactly when the parser rejects the input and that URL.hostname returns the parsed hostname."
proposition = "McpServerMiddleware.Specgen.«a Host header is accepted only for an allowed hostname»"
files = [{ path = ".inductive/lean/McpServerMiddleware/Proof/Guarantees/HostHeaderAllowlistEnforced.lean", purpose = "Prove the claim from the generated code's specs." }]

[[backing]]
cardIds = ["01a2455a-d9b3-717d-b20c-a1bfc44bbfd2"] # host-header-response-403
theorem = "McpServerMiddleware.«the Host response is undefined when valid and a 403 JSON-RPC error otherwise»"
module = "McpServerMiddleware.Proof.Guarantees.HostHeaderResponseForbidden"
explanation = "When the request's host header (read through Request.headers and Headers.get) passes validation the result is undefined; otherwise it is a response built by Response.json with status 403 and a JSON-RPC 2.0 body with error code -32000 and id null. Assumes the URL boundary (UrlContract) and the Fetch boundary (FetchContract: Request.headers returns the request's non-nullish Headers, Headers.get looks a name up, Response.json returns the response related to its data and init); requires the request to be non-nullish, as its TypeScript type guarantees."
proposition = "McpServerMiddleware.Specgen.«the Host response is undefined when valid and a 403 JSON-RPC error otherwise»"
files = [{ path = ".inductive/lean/McpServerMiddleware/Proof/Guarantees/HostHeaderResponseForbidden.lean", purpose = "Prove the claim from the generated code's specs." }]

[[backing]]
cardIds = ["01a2455a-da9d-754f-bfb7-4ff22807c701"] # origin-header-absent-allowed
theorem = "McpServerMiddleware.«an absent Origin header is allowed»"
module = "McpServerMiddleware.Proof.Guarantees.OriginHeaderAbsentAllowed"
explanation = "Origin header validation returns ok true for a missing, null, undefined or empty Origin header, and never throws."
proposition = "McpServerMiddleware.Specgen.«an absent Origin header is allowed»"
files = [{ path = ".inductive/lean/McpServerMiddleware/Proof/Guarantees/OriginHeaderAbsentAllowed.lean", purpose = "Prove the claim from the generated code's specs." }]

[[backing]]
cardIds = ["01a2455a-db87-77f9-8b21-045271c0c613"] # origin-header-deny-on-failure
theorem = "McpServerMiddleware.«an unparseable or hostless Origin header is rejected»"
module = "McpServerMiddleware.Proof.Guarantees.OriginHeaderDeniedOnFailure"
explanation = "A present non-empty Origin header that new URL rejects, or that parses with an empty hostname (such as the opaque null origin), yields ok false with invalid_origin_header. Assumes the WHATWG URL boundary (UrlContract)."
proposition = "McpServerMiddleware.Specgen.«an unparseable or hostless Origin header is rejected»"
files = [{ path = ".inductive/lean/McpServerMiddleware/Proof/Guarantees/OriginHeaderDeniedOnFailure.lean", purpose = "Prove the claim from the generated code's specs." }]

[[backing]]
cardIds = ["01a2455a-dc86-736d-acf9-4eadd04a0138"] # origin-header-allowlist-and-scheme-rules
theorem = "McpServerMiddleware.«an Origin is accepted only by hostname or non-HTTP scheme wildcard»"
module = "McpServerMiddleware.Proof.Guarantees.OriginHeaderAllowlistAndSchemeRules"
explanation = "A parsed Origin with a non-empty hostname is accepted exactly when its hostname is allowlisted or its scheme (URL.protocol, with trailing colon) is neither http: nor https: and the allowlist holds <scheme>//*; http://* and https:// wildcards are never honored, and every other such Origin fails with invalid_origin. Assumes the WHATWG URL boundary (UrlContract)."
proposition = "McpServerMiddleware.Specgen.«an Origin is accepted only by hostname or non-HTTP scheme wildcard»"
files = [{ path = ".inductive/lean/McpServerMiddleware/Proof/Guarantees/OriginHeaderAllowlistAndSchemeRules.lean", purpose = "Prove the claim from the generated code's specs." }]

[[backing]]
cardIds = ["01a2455a-dd78-72b7-8118-7305dbc01611"] # origin-header-response-403
theorem = "McpServerMiddleware.«the Origin response is undefined when valid and a 403 JSON-RPC error otherwise»"
module = "McpServerMiddleware.Proof.Guarantees.OriginHeaderResponseForbidden"
explanation = "When the request's origin header passes validation the result is undefined; otherwise it is a Response.json response with status 403 and a JSON-RPC 2.0 body with error code -32000 and id null. Assumes the URL boundary (UrlContract) and the Fetch boundary (FetchContract); requires the request to be non-nullish, as its TypeScript type guarantees."
proposition = "McpServerMiddleware.Specgen.«the Origin response is undefined when valid and a 403 JSON-RPC error otherwise»"
files = [{ path = ".inductive/lean/McpServerMiddleware/Proof/Guarantees/OriginHeaderResponseForbidden.lean", purpose = "Prove the claim from the generated code's specs." }]
-/

def McpServerMiddleware.Specgen.«a missing Host header is rejected with missing_host» : Prop := (
  ∀ {hlc : Iris.HasLC} {GF : Iris.BundledGFunctors} [Iris.InductiveLang.InductiveLangGS hlc GF] [McpServerMiddleware.Impls]
    (urlBoundary : InductiveLean.Web.UrlBoundary),
    McpServerMiddleware.Intent.UrlContract (GF := GF) urlBoundary →
    ∀ (permission : InductiveLean.TypeScript.Perm),
      McpServerMiddleware.src.server.middleware.hostHeaderValidation.validateHostHeader.triple (GF := GF) permission (fun _ => True)
        (fun post => McpServerMiddleware.Intent.hostHeaderMissingRejected post.old.hostHeader post.ret)
        (fun _ => False)
)

def McpServerMiddleware.Specgen.«a Host header is accepted only for an allowed hostname» : Prop := (
  ∀ {hlc : Iris.HasLC} {GF : Iris.BundledGFunctors} [Iris.InductiveLang.InductiveLangGS hlc GF] [McpServerMiddleware.Impls]
    (urlBoundary : InductiveLean.Web.UrlBoundary),
    McpServerMiddleware.Intent.UrlContract (GF := GF) urlBoundary →
    ∀ (permission : InductiveLean.TypeScript.Perm),
      McpServerMiddleware.src.server.middleware.hostHeaderValidation.validateHostHeader.triple (GF := GF) permission (fun _ => True)
        (fun post => McpServerMiddleware.Intent.hostHeaderAllowlistEnforced urlBoundary post.old.hostHeader post.old.allowedHostnames post.ret)
        (fun _ => False)
)

def McpServerMiddleware.Specgen.«the Host response is undefined when valid and a 403 JSON-RPC error otherwise» : Prop := (
  ∀ {hlc : Iris.HasLC} {GF : Iris.BundledGFunctors} [Iris.InductiveLang.InductiveLangGS hlc GF] [McpServerMiddleware.Impls]
    (urlBoundary : InductiveLean.Web.UrlBoundary) (fetchBoundary : InductiveLean.Web.FetchBoundary),
    McpServerMiddleware.Intent.UrlContract (GF := GF) urlBoundary →
    McpServerMiddleware.Intent.FetchContract (GF := GF) fetchBoundary →
    ∀ (permission : InductiveLean.TypeScript.Perm),
      McpServerMiddleware.src.server.middleware.hostHeaderValidation.hostHeaderValidationResponse.triple (GF := GF) permission
        (fun pre => McpServerMiddleware.Intent.IsNonNullish pre.req)
        (fun post => McpServerMiddleware.Intent.hostResponseForbidsInvalidHost urlBoundary fetchBoundary post.old.req post.old.allowedHostnames post.ret)
        (fun _ => False)
)

def McpServerMiddleware.Specgen.«an absent Origin header is allowed» : Prop := (
  ∀ {hlc : Iris.HasLC} {GF : Iris.BundledGFunctors} [Iris.InductiveLang.InductiveLangGS hlc GF] [McpServerMiddleware.Impls]
    (urlBoundary : InductiveLean.Web.UrlBoundary),
    McpServerMiddleware.Intent.UrlContract (GF := GF) urlBoundary →
    ∀ (permission : InductiveLean.TypeScript.Perm),
      McpServerMiddleware.src.server.middleware.originValidation.validateOriginHeader.triple (GF := GF) permission (fun _ => True)
        (fun post => McpServerMiddleware.Intent.originHeaderAbsentAllowed post.old.originHeader post.ret)
        (fun _ => False)
)

def McpServerMiddleware.Specgen.«an unparseable or hostless Origin header is rejected» : Prop := (
  ∀ {hlc : Iris.HasLC} {GF : Iris.BundledGFunctors} [Iris.InductiveLang.InductiveLangGS hlc GF] [McpServerMiddleware.Impls]
    (urlBoundary : InductiveLean.Web.UrlBoundary),
    McpServerMiddleware.Intent.UrlContract (GF := GF) urlBoundary →
    ∀ (permission : InductiveLean.TypeScript.Perm),
      McpServerMiddleware.src.server.middleware.originValidation.validateOriginHeader.triple (GF := GF) permission (fun _ => True)
        (fun post => McpServerMiddleware.Intent.originHeaderUnparseableDenied urlBoundary post.old.originHeader post.ret)
        (fun _ => False)
)

def McpServerMiddleware.Specgen.«an Origin is accepted only by hostname or non-HTTP scheme wildcard» : Prop := (
  ∀ {hlc : Iris.HasLC} {GF : Iris.BundledGFunctors} [Iris.InductiveLang.InductiveLangGS hlc GF] [McpServerMiddleware.Impls]
    (urlBoundary : InductiveLean.Web.UrlBoundary),
    McpServerMiddleware.Intent.UrlContract (GF := GF) urlBoundary →
    ∀ (permission : InductiveLean.TypeScript.Perm),
      McpServerMiddleware.src.server.middleware.originValidation.validateOriginHeader.triple (GF := GF) permission (fun _ => True)
        (fun post => McpServerMiddleware.Intent.originAllowlistAndSchemeRules urlBoundary post.old.originHeader post.old.allowedOriginHostnames post.ret)
        (fun _ => False)
)

def McpServerMiddleware.Specgen.«the Origin response is undefined when valid and a 403 JSON-RPC error otherwise» : Prop := (
  ∀ {hlc : Iris.HasLC} {GF : Iris.BundledGFunctors} [Iris.InductiveLang.InductiveLangGS hlc GF] [McpServerMiddleware.Impls]
    (urlBoundary : InductiveLean.Web.UrlBoundary) (fetchBoundary : InductiveLean.Web.FetchBoundary),
    McpServerMiddleware.Intent.UrlContract (GF := GF) urlBoundary →
    McpServerMiddleware.Intent.FetchContract (GF := GF) fetchBoundary →
    ∀ (permission : InductiveLean.TypeScript.Perm),
      McpServerMiddleware.src.server.middleware.originValidation.originValidationResponse.triple (GF := GF) permission
        (fun pre => McpServerMiddleware.Intent.IsNonNullish pre.req)
        (fun post => McpServerMiddleware.Intent.originResponseForbidsInvalidOrigin urlBoundary fetchBoundary post.old.req post.old.allowedOriginHostnames post.ret)
        (fun _ => False)
)
