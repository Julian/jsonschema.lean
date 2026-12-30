module

public import UnicodeBasic

@[expose] public section

namespace Jsonschema.Unicode

/-!
# ECMA-262 Unicode Property Escapes (`\p{...}` / `\P{...}`)

Thin ECMA-262 property-name resolver backed by `fgdorais/lean4-unicode-basic` (`UnicodeBasic`).
Supports all 30 basic and 8 derived Unicode General Categories (short and long names, with optional
`General_Category=` / `gc=` prefix), `ASCII`, `Any`, `Assigned`, and the ECMA-262 binary Unicode
properties exposed by `UnicodeBasic`, with `O(1)` compiled table lookup and kernel-reducible B-tree
definitions (`@[expose]`).
-/

/-- Return whether `c` belongs to Unicode General Category `Space_Separator` (`Zs`). -/
@[inline] def isSpaceSeparator (c : Char) : Bool :=
  c ∈ _root_.Unicode.GC.Zs

/-- Pre-resolved ECMA-262 Unicode property identifier for `O(1)` dispatch during regex matching. -/
inductive UnicodeProperty where
  | gc (cat : _root_.Unicode.GC)
  | ascii
  | any
  | assigned
  | alphabetic
  | asciiHexDigit
  | bidiControl
  | bidiMirrored
  | cased
  | caseIgnorable
  | dash
  | defaultIgnorableCodePoint
  | deprecated
  | diacritic
  | extender
  | graphemeBase
  | graphemeExtend
  | hexDigit
  | idContinue
  | idStart
  | ideographic
  | idsBinaryOperator
  | idsTrinaryOperator
  | joinControl
  | logicalOrderException
  | lowercase
  | math
  | noncharacterCodePoint
  | patternSyntax
  | patternWhiteSpace
  | quotationMark
  | radical
  | regionalIndicator
  | sentenceTerminal
  | softDotted
  | terminalPunctuation
  | unifiedIdeograph
  | uppercase
  | variationSelector
  | whiteSpace
  | xidContinue
  | xidStart
  deriving Repr, DecidableEq

/-- Resolve an ECMA-262 General Category name or alias (`L`, `Letter`, `Lu`, `Uppercase_Letter`, ...). -/
def resolveGeneralCategory (name : String) : Option _root_.Unicode.GC :=
  match name with
  | "L" | "Letter" => some _root_.Unicode.GC.L
  | "LC" | "Cased_Letter" => some _root_.Unicode.GC.LC
  | "Lu" | "Uppercase_Letter" => some _root_.Unicode.GC.Lu
  | "Ll" | "Lowercase_Letter" => some _root_.Unicode.GC.Ll
  | "Lt" | "Titlecase_Letter" => some _root_.Unicode.GC.Lt
  | "Lm" | "Modifier_Letter" => some _root_.Unicode.GC.Lm
  | "Lo" | "Other_Letter" => some _root_.Unicode.GC.Lo
  | "M" | "Mark" | "Combining_Mark" => some _root_.Unicode.GC.M
  | "Mn" | "Nonspacing_Mark" => some _root_.Unicode.GC.Mn
  | "Mc" | "Spacing_Mark" => some _root_.Unicode.GC.Mc
  | "Me" | "Enclosing_Mark" => some _root_.Unicode.GC.Me
  | "N" | "Number" => some _root_.Unicode.GC.N
  | "Nd" | "Decimal_Number" | "digit" => some _root_.Unicode.GC.Nd
  | "Nl" | "Letter_Number" => some _root_.Unicode.GC.Nl
  | "No" | "Other_Number" => some _root_.Unicode.GC.No
  | "P" | "Punctuation" | "punct" => some _root_.Unicode.GC.P
  | "Pc" | "Connector_Punctuation" => some _root_.Unicode.GC.Pc
  | "Pd" | "Dash_Punctuation" => some _root_.Unicode.GC.Pd
  | "Ps" | "Open_Punctuation" => some _root_.Unicode.GC.Ps
  | "Pe" | "Close_Punctuation" => some _root_.Unicode.GC.Pe
  | "Pi" | "Initial_Punctuation" => some _root_.Unicode.GC.Pi
  | "Pf" | "Final_Punctuation" => some _root_.Unicode.GC.Pf
  | "Po" | "Other_Punctuation" => some _root_.Unicode.GC.Po
  | "S" | "Symbol" => some _root_.Unicode.GC.S
  | "Sm" | "Math_Symbol" => some _root_.Unicode.GC.Sm
  | "Sc" | "Currency_Symbol" => some _root_.Unicode.GC.Sc
  | "Sk" | "Modifier_Symbol" => some _root_.Unicode.GC.Sk
  | "So" | "Other_Symbol" => some _root_.Unicode.GC.So
  | "Z" | "Separator" => some _root_.Unicode.GC.Z
  | "Zs" | "Space_Separator" => some _root_.Unicode.GC.Zs
  | "Zl" | "Line_Separator" => some _root_.Unicode.GC.Zl
  | "Zp" | "Paragraph_Separator" => some _root_.Unicode.GC.Zp
  | "C" | "Other" => some _root_.Unicode.GC.C
  | "Cc" | "Control" | "cntrl" => some _root_.Unicode.GC.Cc
  | "Cf" | "Format" => some _root_.Unicode.GC.Cf
  | "Cs" | "Surrogate" => some _root_.Unicode.GC.Cs
  | "Co" | "Private_Use" => some _root_.Unicode.GC.Co
  | "Cn" | "Unassigned" => some _root_.Unicode.GC.Cn
  | _ => none

/-- Split a property string at the first `'='`, if present (kernel-reducible). -/
def splitFirstEqGo (before : List Char) : List Char → Option (String × String)
  | [] => none
  | '=' :: rest => some (String.ofList before.reverse, String.ofList rest)
  | c :: rest => splitFirstEqGo (c :: before) rest

/-- Resolve a Unicode property escape name (as used in `\p{...}`) once at regex compile time. -/
def resolveProperty (prop : String) : Option UnicodeProperty :=
  match splitFirstEqGo [] prop.toList with
  | some (k, v) =>
    if k == "General_Category" || k == "gc" then
      (resolveGeneralCategory v).map .gc
    else
      none
  | none =>
    match resolveGeneralCategory prop with
    | some cat => some (.gc cat)
    | none =>
      match prop with
      | "ASCII" => some .ascii
      | "Any" => some .any
      | "Assigned" => some .assigned
      | "Alphabetic" | "Alpha" => some .alphabetic
      | "ASCII_Hex_Digit" | "AHex" => some .asciiHexDigit
      | "Bidi_Control" | "Bidi_C" => some .bidiControl
      | "Bidi_Mirrored" | "Bidi_M" => some .bidiMirrored
      | "Cased" => some .cased
      | "Case_Ignorable" | "CI" => some .caseIgnorable
      | "Dash" => some .dash
      | "Default_Ignorable_Code_Point" | "DI" => some .defaultIgnorableCodePoint
      | "Deprecated" | "Dep" => some .deprecated
      | "Diacritic" | "Dia" => some .diacritic
      | "Extender" | "Ext" => some .extender
      | "Grapheme_Base" | "Gr_Base" => some .graphemeBase
      | "Grapheme_Extend" | "Gr_Ext" => some .graphemeExtend
      | "Hex_Digit" | "Hex" => some .hexDigit
      | "ID_Continue" | "IDC" => some .idContinue
      | "ID_Start" | "IDS" => some .idStart
      | "Ideographic" | "Ideo" => some .ideographic
      | "IDS_Binary_Operator" | "IDSB" => some .idsBinaryOperator
      | "IDS_Trinary_Operator" | "IDST" => some .idsTrinaryOperator
      | "Join_Control" | "Join_C" => some .joinControl
      | "Logical_Order_Exception" | "LOE" => some .logicalOrderException
      | "Lowercase" | "Lower" => some .lowercase
      | "Math" => some .math
      | "Noncharacter_Code_Point" | "NChar" => some .noncharacterCodePoint
      | "Pattern_Syntax" | "Pat_Syn" => some .patternSyntax
      | "Pattern_White_Space" | "Pat_WS" => some .patternWhiteSpace
      | "Quotation_Mark" | "QMark" => some .quotationMark
      | "Radical" => some .radical
      | "Regional_Indicator" | "RI" => some .regionalIndicator
      | "Sentence_Terminal" | "STerm" => some .sentenceTerminal
      | "Soft_Dotted" | "SD" => some .softDotted
      | "Terminal_Punctuation" | "Term" => some .terminalPunctuation
      | "Unified_Ideograph" | "UIdeo" => some .unifiedIdeograph
      | "Uppercase" | "Upper" => some .uppercase
      | "Variation_Selector" | "VS" => some .variationSelector
      | "White_Space" | "WSpace" | "space" => some .whiteSpace
      | "XID_Continue" | "XIDC" => some .xidContinue
      | "XID_Start" | "XIDS" => some .xidStart
      | _ => none

/-- Match a pre-resolved Unicode property against `c` with zero string splitting. -/
@[inline] def matchResolvedProperty (p : UnicodeProperty) (c : Char) : Bool :=
  match p with
  | .gc cat => c ∈ cat
  | .ascii => c.val < 0x80
  | .any => true
  | .assigned => c ∈ ~~~_root_.Unicode.GC.Cn
  | .alphabetic => _root_.Unicode.isAlphabetic c
  | .asciiHexDigit => _root_.Unicode.isASCIIHexDigit c
  | .bidiControl => _root_.Unicode.isBidiControl c
  | .bidiMirrored => _root_.Unicode.isBidiMirrored c
  | .cased => _root_.Unicode.isCased c
  | .caseIgnorable => _root_.Unicode.isCaseIgnorable c
  | .dash => _root_.Unicode.isDash c
  | .defaultIgnorableCodePoint => _root_.Unicode.isDefaultIgnorableCodePoint c
  | .deprecated => _root_.Unicode.isDeprecated c
  | .diacritic => _root_.Unicode.isDiacritic c
  | .extender => _root_.Unicode.isExtender c
  | .graphemeBase => _root_.Unicode.isGraphemeBase c
  | .graphemeExtend => _root_.Unicode.isGraphemeExtend c
  | .hexDigit => _root_.Unicode.isHexDigit c
  | .idContinue => _root_.Unicode.isIDContinue c
  | .idStart => _root_.Unicode.isIDStart c
  | .ideographic => _root_.Unicode.isIdeographic c
  | .idsBinaryOperator => _root_.Unicode.isIDSBinaryOperator c
  | .idsTrinaryOperator => _root_.Unicode.isIDSTrinaryOperator c
  | .joinControl => _root_.Unicode.isJoinControl c
  | .logicalOrderException => _root_.Unicode.isLogicalOrderException c
  | .lowercase => _root_.Unicode.isLowercase c
  | .math => _root_.Unicode.isMath c
  | .noncharacterCodePoint => _root_.Unicode.isNoncharacterCodePoint c
  | .patternSyntax => _root_.Unicode.isPatternSyntax c
  | .patternWhiteSpace => _root_.Unicode.isPatternWhiteSpace c
  | .quotationMark => _root_.Unicode.isQuotationMark c
  | .radical => _root_.Unicode.isRadical c
  | .regionalIndicator => _root_.Unicode.isRegionalIndicator c
  | .sentenceTerminal => _root_.Unicode.isSentenceTerminal c
  | .softDotted => _root_.Unicode.isSoftDotted c
  | .terminalPunctuation => _root_.Unicode.isTerminalPunctuation c
  | .unifiedIdeograph => _root_.Unicode.isUnifiedIdeograph c
  | .uppercase => _root_.Unicode.isUppercase c
  | .variationSelector => _root_.Unicode.isVariationSelector c
  | .whiteSpace => _root_.Unicode.isWhiteSpace c
  | .xidContinue => _root_.Unicode.isXIDContinue c
  | .xidStart => _root_.Unicode.isXIDStart c

/-- Match a Unicode General Category or binary property escape name (as used in `\p{...}`). -/
def matchProperty (prop : String) (c : Char) : Option Bool :=
  (resolveProperty prop).map (matchResolvedProperty · c)

end Jsonschema.Unicode
