import McpServerMiddleware.Triple.URL.Triples.Defs
import McpServerMiddleware.Triple.src.server.middleware.hostHeaderValidation.Triples.Defs
import McpServerMiddleware.Triple.src.server.middleware.originValidation.Triples.Defs

namespace McpServerMiddleware.Models
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

/-- The UTF-16 code units of an ASCII text. -/
def toUtf16 (text : String) : List UInt16 :=
  text.toList.map (fun character => character.toNat.toUInt16)

/-- What the trusted WHATWG parser reports about a parsed URL: its hostname and its scheme with the trailing colon. -/
structure UrlParts where
  hostname : List UInt16
  scheme : List UInt16

/-- An abstract model of the trusted runtime URL parser: `parse` is none exactly for invalid input, and `urlOf` is the URL object that a successful parse yields. -/
structure UrlParserModel where
  parse : List UInt16 → Option UrlParts
  urlOf : UrlParts → Val
  urlOfInjective : Function.Injective urlOf
  urlOfIsReference : ∀ parts, ∃ location : Loc, urlOf parts = il_val(#(.loc location))

/-- Trusted: `new URL(input)` returns the parsed URL when the input parses, and throws otherwise. -/
def urlNewRequires (_ : UrlParserModel) (pre : McpServerMiddleware.URL.new.Pre) : Prop :=
  pre.base = Unknown.undefined

def urlNewEnsures (model : UrlParserModel) (post : McpServerMiddleware.URL.new.Post) : Prop :=
  ∃ parts, model.parse post.old.input = some parts ∧ post.ret = model.urlOf parts

def urlNewThrows (model : UrlParserModel) (thrown : McpServerMiddleware.URL.new.Thrown) : Prop :=
  model.parse thrown.old.input = none

/-- Trusted: `URL.hostname` of a parsed URL is its parsed hostname. -/
def urlHostnameRequires (model : UrlParserModel) (pre : McpServerMiddleware.URL.hostname.Pre) : Prop :=
  ∃ parts, pre.self = model.urlOf parts

def urlHostnameEnsures (model : UrlParserModel) (post : McpServerMiddleware.URL.hostname.Post) : Prop :=
  ∀ parts, post.old.self = model.urlOf parts → post.ret = parts.hostname

/-- Trusted: `URL.protocol` of a parsed URL is its parsed scheme with the trailing colon. -/
def urlProtocolRequires (model : UrlParserModel) (pre : McpServerMiddleware.URL.protocol.Pre) : Prop :=
  ∃ parts, pre.self = model.urlOf parts

def urlProtocolEnsures (model : UrlParserModel) (post : McpServerMiddleware.URL.protocol.Post) : Prop :=
  ∀ parts, post.old.self = model.urlOf parts → post.ret = parts.scheme

/-- A header value that is missing: undefined, null, or the empty string. -/
def isMissingHeader (header : Option (Option (List UInt16))) : Prop :=
  header = none ∨ header = some none ∨ header = some (some [])

/-- The prefix that Host validation puts before the header to parse it as an HTTP URL. -/
def httpUrlPrefix : List UInt16 := toUtf16 "http://"

/-- The origin allowlist permits a parsed origin by hostname, or by a non-HTTP(S) scheme wildcard. -/
def originAllowed (allowedOriginHostnames : List (List UInt16)) (parts : UrlParts) : Prop :=
  parts.hostname ∈ allowedOriginHostnames ∨
    (parts.scheme ≠ toUtf16 "http:" ∧ parts.scheme ≠ toUtf16 "https:" ∧
      (parts.scheme ++ toUtf16 "//*") ∈ allowedOriginHostnames)

end McpServerMiddleware.Models
