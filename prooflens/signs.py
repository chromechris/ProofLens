"""Slips of writing that change or hide what a formula says, put right by fixed code.

Each is a known accident of writing Lean's text in LaTeX, and is repaired only where Lean's own
lines show what was meant: `V = {1}` typeset without its braces reads V = 1, `ψ a ^ n` written
\\psi a^n reads ψ(aⁿ) where Lean has (ψ a)ⁿ, `k⟦X⟧` is not k(X). Nothing here asks a model."""
from __future__ import annotations

import re

from .compose import _GREEK

_MATH = re.compile(r"\$[^$]*\$")
_SPAN = re.compile(r"(\$[^$]*\$|`[^`\n]*`)")
_LETTER = {letter: "\\" + name for name, letter in _GREEK.items() if not name.startswith("var")}
_LETTERS = "|".join(_GREEK)
_SETS = {"ℕ": r"\mathbb{N}", "ℤ": r"\mathbb{Z}", "ℚ": r"\mathbb{Q}", "ℝ": r"\mathbb{R}", "ℂ": r"\mathbb{C}"}
_LOW = str.maketrans("₀₁₂₃₄₅₆₇₈₉", "0123456789")
_NAME = r"[^\W\d_][\w₀-₉]*'*"


def _bare(formula: str) -> str:
    """A formula or a piece of Lean, reduced to what both write alike."""
    s = re.sub(r"\\(?:text|operatorname|mathrm|mathbf|mathit)\s*\{([^{}]*)\}", r"\1", formula)
    s = re.sub(r"\\([A-Za-z]+)", lambda m: _GREEK.get(m[1], {"cdot": "*", "bullet": "•"}.get(m[1], m[0])), s)
    return re.sub(r"[\s{}_\\,]", "", s.translate(_LOW))


def _spelled(name: str) -> str:
    """A pattern for a variable's name as LaTeX writes it."""
    bare, primes = name.rstrip("'"), name[len(name.rstrip("'")):]
    low = re.fullmatch(r"([^\W\d_₀-₉]+)_?([₀-₉\d]+)", bare)
    stem = low[1] if low else bare
    said = re.escape(_LETTER[stem]) + r"(?![A-Za-z])" if stem in _LETTER else r"(?<![A-Za-z\\])" + re.escape(stem)
    if stem == "φ" or stem == "ε":
        said = r"\\(?:var)?" + _LETTER[stem][1:] + r"(?![A-Za-z])"
    if low:
        said += r"_\{?" + low[2].translate(_LOW) + r"\}?"
    said = r"(?:" + said + r"|\\(?:text|operatorname|mathrm)\{\s*" + re.escape(bare) + r"\s*\})"
    return said + primes + r"(?!')"


def _close(text: str, start: int, opening: str = "{", closing: str = "}") -> int:
    depth = 0
    for i in range(start, len(text)):
        depth += (text[i] == opening) - (text[i] == closing)
        if depth == 0:
            return i
    return -1


# --- the braces of a set ------------------------------------------------------------------------

def _listed(record: str) -> set[str]:
    """The sets Lean's text gives by listing or describing their elements."""
    return {_bare(s) for s in re.findall(r"(?<![@.])\{([^{}⦃⦄]+)\}", record)
            if " : Type" not in s and " := " not in s and not re.fullmatch(r"[\w\s]+ : [^|]+", s)}


def _braces(maths: str, sets: set[str]) -> str:
    out, at = [], 0
    for m in re.finditer(r"\{", maths):
        if m.start() < at:
            continue
        before = maths[:m.start()].rstrip()
        # Braces that belong to a command, an exponent or an index are LaTeX's own.
        if before.endswith(("\\", "^", "_", "}", "]")) or re.search(r"\\[A-Za-z]+\*?$", before) \
                and not re.search(r"\\(?:in|notin|subseteq|subset|cup|cap|setminus|neq?|to|times|leq?|geq?|"
                                  r"leftrightarrow|iff)$", before):
            continue
        end = _close(maths, m.start())
        if end < 0 or _bare(maths[m.start() + 1:end]) not in sets:
            continue
        out.append(maths[at:m.start()] + "\\{" + maths[m.start() + 1:end] + "\\}")
        at = end + 1
    return "".join(out) + maths[at:]


def _sets(text: str, record: str) -> str:
    sets = _listed(record)
    if not sets:
        return text
    parts = _SPAN.split(text)
    for i, part in enumerate(parts):
        if i % 2 and part.startswith("$"):
            parts[i] = _braces(part, sets)
        elif not i % 2:  # `{1}` or `\{1\}` in the running text, where only a formula shows braces
            parts[i] = re.sub(r"\\?\{([^{}\\$]{1,40})\\?\}",
                              lambda m: "$\\{" + m[1] + "\\}$" if _bare(m[1]) in sets else m[0], part)
    text = "".join(parts)
    return re.sub(r"(\bsingletons?(?: set)? )\$([^$={}]{1,20})\$",
                  lambda m: f"{m[1]}$\\{{{m[2]}\\}}$" if _bare(m[2]) in sets else m[0], text)


# --- (f x)^n --------------------------------------------------------------------------------------

_NOT_FUNCTIONS = {"fun", "in", "if", "then", "else", "let", "have", "show", "from", "with", "at", "by", "and", "or", "of"}


# In Lean's text: not an argument of what stands before it, as f is in `essSup f μ`.
_ALONE = (r"(?<![\w.'✝↑⇑])(?:(?<![\w)\]⟩'✝] )|"
          + "|".join(rf"(?<=\b{word} )" for word in ("if", "then", "else", "and", "or", "in", "by")) + ")")
_KEYWORD = r"\b(?:if|then|else|and|or|for|in|where|fun|with)\s*"


def _heads(maths: str, at: int) -> bool:
    """Whether what begins at `at` in a formula is a function applied, and not an argument."""
    before = re.sub(r"(?:\s|\\[, ;])+$", "", maths[:at])
    if re.search(r"\\(?:text|operatorname|mathrm)\{\s*" + _KEYWORD + r"\}$", before) \
            or re.search(r"\\(?:big\w+|sum|prod|int)(?:[_^](?:\{[^{}]*\}|\w))+$", before):
        return True
    command = re.search(r"\\([A-Za-z]+)$", before)
    return command[1] not in _GREEK if command else not re.search(r"[\w)}\]']$", before)


def _applied(maths: str, f: str, x: str, after: str, write) -> str:
    said = re.compile(r"(" + _spelled(f) + r")(?:\s|\\,|\\ )*(" + _spelled(x) + r")" + after)
    return said.sub(lambda n: write(n[1], n[2]) if _heads(maths, n.start()) else n[0], maths)


def _powers_of_values(text: str, record: str) -> str:
    """Lean's `f x ^ n` is the power of a value, (f x)^n. Written f x^n it reads as f of a power."""
    pairs = {(f, x) for f, x in re.findall(_ALONE + "(" + _NAME + r") (" + _NAME + r") \^", record)
             if f not in _NOT_FUNCTIONS}
    for f, x in pairs:
        if re.search(r"(?<![\w.'])" + re.escape(f) + r" \(" + re.escape(x) + r" \^", record):
            continue  # both are there: which one is meant cannot be told
        text = _MATH.sub(lambda m: _applied(m[0], f, x, r"\s*(?=\^)", lambda a, b: f"({a} {b})"), text)
    return text


# --- single signs ---------------------------------------------------------------------------------

def _power_series(text: str, record: str) -> str:
    """`k⟦X⟧`, the formal power series, told as k⟨X⟩ or k(X), which are other rings."""
    for ring in set(re.findall(r"(" + _NAME + r")⟦X⟧", record)):
        said = r"(" + _spelled(ring) + r")\s*"
        others = [r"\\langle\s*X\s*\\rangle(?![A-Za-z])"] if f"{ring}⟨X⟩" not in record else []
        if f"{ring}(X)" not in record and "RatFunc" not in record:
            others.append(r"\(\s*X\s*\)")
        for other in others:
            text = _MATH.sub(lambda m, o=other: re.sub(said + o, lambda n: n[1] + "[[X]]", m[0]), text)
    return text


_INTERVAL = {"Icc": "[]", "Ioo": "()", "Ico": "[)", "Ioc": "(]"}
_END = r"(?:-?\d+|-?[A-Za-z](?:_\w)?'*|[A-Za-z]\([A-Za-z]\))"


def _images(text: str, record: str, lean_reader: bool) -> str:
    """`f '' s`, the image of s, told as f''(s) or f^{''}(s): the second derivative of f."""
    for f in set(re.findall(r"(?<![\w.'])(" + _NAME + r") '' ", record)):
        if re.search(r"(?<![\w.'])" + re.escape(f) + r"''", record):
            continue
        said = r"(" + _spelled(f)[:-len("(?!')")] + r")\s*(?:''|\^\{\s*(?:''|\\prime\s*\\prime)\s*\})\s*"
        text = _MATH.sub(lambda m: re.sub(said + r"(?=\()", r"\1", re.sub(
            said + r"(\([^(),]*,[^(),]*\))", r"\1(\2)", re.sub(
            said + r"\[([^\[\]()]*)([\])])", r"\1([\2\3)", m[0]))), text)
    if not lean_reader and not re.search(r"[∑∏][^,`]*∈ (?:Finset\.)?I[co][co]", record):
        # Lean's names for intervals, for a reader who does not know them. (The Icc 1 n of a sum
        # is 1, ..., n and no interval of numbers.)
        def interval(m: re.Match) -> str:
            left, right = _INTERVAL[m[1] or m[2]]
            return f"{left}{m[3] or m[5]}, {m[4] or m[6]}{right}"
        text = _MATH.sub(lambda m: re.sub(
            r"\\(?:text|operatorname|mathrm)\{\s*(?:Set\.)?(?:(Icc|Ioo|Ico|Ioc)\s*\}\s*|(Icc|Ioo|Ico|Ioc)\s+\}\s*)"
            r"(?:\\[ ,])?\s*(?:\(\s*(" + _END + r")\s*,\s*(" + _END + r")\s*\)|(" + _END + r")\s*(?:,|\\[ ,]|\s)\s*(" + _END + r")(?![\w(^]))",
            interval, m[0]), text)
    return text


_CODE = {"longrightarrow": "⟶", "cong": "≅", "cdots": "⋯", "ldots": "…", "dots": "…", "gg": "≫", "ggg": "⋙",
         "Rightarrow": "⇒", "bullet": "•", "otimes": "⊗", "oplus": "⊕", "setminus": "\\", "parallel": "‖"}


def code(text: str) -> str:
    """LaTeX's names of signs inside quoted code, which is shown letter for letter."""
    return re.sub(r"`[^`\n]+`", lambda m: re.sub(
        r"\\([A-Za-z]+)(?![A-Za-z])", lambda n: _CODE.get(n[1], n[0]), m[0]), text)


def _typos(text: str, record: str, objects: set[str]) -> str:
    # `\(` and `\)` inside dollars end the formula there.
    text = _MATH.sub(lambda m: re.sub(r"(?<!\\)\\([()])", r"\1", m[0]), text)
    # `\R`, a variable called R written as a command: the real numbers, or nothing at all.
    text = _MATH.sub(lambda m: re.sub(r"\\([A-Z])(?![A-Za-z])", lambda n: n[1] if n[1] in objects else n[0], m[0]), text)
    if "ᵐᵒᵖ" in record:
        text = re.sub(r"\^\{\s*\{?m\}?\s*\^\s*\{?\s*(?:\\(?:text|mathrm|operatorname)\{)?op\}?\s*\}?\s*\}", r"^{\\text{op}}", text)
    if "=ᵐ[" in record:  # equal except on a set of measure zero
        text = re.sub(r"=\s*\^\s*(?:\\mu(?![A-Za-z])|\{\s*\\mu\s*\}|m\b|\{\s*m\s*\}|\{?\\text\{m\}\}?)(?:\s*\[[^\[\]]*\])?",
                      r"=_{\\text{a.e.}}", text)
    if "⋙" in record and "↠" not in record:
        text = re.sub(r"\\twoheadrightarrow(?![A-Za-z])", r"\\ggg", text)
    # The names Lean gives to unnamed structures, inst✝², come back as inst^{\uplus^2}: noise.
    text = re.sub(r"\\text\{\s*inst\s*\}\s*(?:'+|\^\s*(?:\{(?:[^{}]|\{[^{}]*\})*\}|\\\w+|\w))?\s*:\s*", "", text)
    text = re.sub(r"\b([Tt])he (?:tactic `by`|`by` tactic)", r"\1he keyword `by`", text)
    text = re.sub(r"(\w)\s*``(?!`)\s*", r"\1 ", text)
    text = re.sub(r"(?<=[.!?])\s*\"\"\s*$", "", text)
    # `e.symm` of an equivalence is its inverse; "symmetry" is only what the name comes from.
    if re.search(r"\w\.symm\b", record) and re.search(r"[≃≅]", record):
        text = re.sub(r"\b(the|its|whose) symmetry\b(?=(?: of (?:the equivalence )?[$`]| is | continuous))",
                      r"\1 inverse", text, flags=re.I)
    return text


_CLASSES_RE = re.compile(r"\b(\w*[Rr]ing) (" + _NAME + r")")


def _semirings(text: str, record: str) -> str:
    """"Let R be a ring" where Lean only has a semiring."""
    kinds: dict[str, set[str]] = {}
    for kind, name in _CLASSES_RE.findall(record):
        kinds.setdefault(name, set()).add(kind)
    only = {n for n, ks in kinds.items() if ks <= {"Semiring", "CommSemiring"}}
    if not only:
        return text

    def fix(m: re.Match) -> str:
        said = {_bare(x) for f in re.findall(r"\$([^$]*)\$", m[1]) for x in re.split(r",", f)}
        plain = {n.translate(_LOW).replace("_", "") for n in only}
        return m[1] + m[2] + "semi" + m[3] if said and said <= plain else m[0]
    return re.sub(r"((?:\$[^$]{1,20}\$(?:,? and |, )?)+)( (?:be|is|are) (?:an? )?(?:commutative )?)(rings?\b)(?! hom)", fix, text)


# Maps that respect a structure: Lean's arrow, what such a map is called, the arrow as a pattern.
_KINDS = [("a", "morphism", "⟶"), ("a", "homomorphism", r"→\*"), ("an", "additive homomorphism", r"→\+(?!\*)"),
          ("a", "ring homomorphism", r"→\+\*"), ("a", "linear map", r"→ₗ\[[^\]]*\]"), ("a", "semilinear map", r"→ₛₗ\[[^\]]*\]"),
          ("a", "continuous linear map", r"→L\[[^\]]*\]"), ("an", "algebra homomorphism", r"→ₐ\[[^\]]*\]"), ("a", "functor", "⥤")]


def _morphisms(text: str, record: str) -> str:
    """"A function f : X → Y" where Lean has a morphism `f : X ⟶ Y`, or a homomorphism
    `f : X →* Y`: a function with more to it, without which a claim about it may be false."""
    if "unction" not in text:
        return text
    for article, kind, arrow in _KINDS:
        for f in set(re.findall(r"(?<![\w.'])(" + _NAME + r") : [^`,:→⟶⥤]+ " + arrow + " ", record)):
            if re.search(r"(?<![\w.'])" + re.escape(f) + r" : [^`,:→⟶⥤]+ → ", record):
                continue
            text = re.sub(r"\b(a|the|A|The) function (?=\$\s*" + _spelled(f) + r"\s*(?::|\\colon|\$))",
                          lambda m, k=kind, a=article: (m[1] if m[1].lower() == "the" else a if m[1] == "a" else a.capitalize())
                          + " " + k + " ", text)
    return text


def _joins(text: str, record: str) -> str:
    """Lean's ⊔ and ⊓ (of submodules the sum, not the union) told with the signs for sets."""
    for lean, other, latex, sets in (("⊔", "∪", r"\\sqcup", "cup"), ("⊓", "∩", r"\\sqcap", "cap")):
        if lean in record and not re.search(other + "|⋃|⋂|union|inter", record):
            text = _MATH.sub(lambda m, s=sets, l=latex: re.sub(r"\\" + s + r"(?![A-Za-z])", l, m[0]), text)
    return text


def _values(text: str, record: str) -> str:
    """`f' x`, a function applied to x, printed f'x: a product to a reader who does not know Lean."""
    functions = {n for names in re.findall(r"`((?:" + _NAME + r" )+): [^`]*→[^`]*`", record) for n in names.split()
                 if len(n.rstrip("'")) == 1}
    for f, x in set(re.findall(_ALONE + r"([^\W\d_]'*) ([^\W\d_]'*)(?![\w'✝.])", record)):
        if f not in functions or re.search(r"(?<![\w.'])" + re.escape(f) + " " + re.escape(x) + r" (?:: |[^\W\d_]\b)", record):
            continue
        # Nothing may follow that would be a further argument, or make x the function.
        text = _MATH.sub(lambda m: _applied(m[0], f, x, r"(?!(?:\s|\\[, ])*(?:[\w({_]|\\(?:" + _LETTERS + r")(?![A-Za-z])|\\(?:text|operatorname|mathrm)\{(?!\s*(?:then|else|and|or|if|for|is)\b)))",
                                            lambda a, b: f"{a}({b})"), text)
    return text


def unclosed(text: str) -> str:
    """A formula with more brackets of one side than of the other, or ""."""
    for formula in _MATH.findall(text):
        bare = re.sub(r"\\(?:big|Big|bigg|Bigg|left|right)[lr]?\s*\.?", "", formula)
        # ]a, ∞[ and [a, ∞[ are intervals too, written the French way.
        bare = re.sub(r"[\[\]]([^\[\]]*,\s*\+?\\infty\s*)\[", r"(\1)", bare)
        bare = re.sub(r"\](\s*-\s*\\infty\s*,[^\[\]]*)[\[\]]", r"(\1)", bare)
        if sum(map(bare.count, "([")) != sum(map(bare.count, ")]")):
            return f"The brackets of the formula {formula[:120]} do not match. Copy it from the line, bracket by bracket."
    return ""


def put_right(text: str, record: str, objects: set[str], lean_reader: bool) -> str:
    """Every repair of this file. `record`: everything Lean's lines of the part say. Doing it
    twice changes nothing."""
    text = _typos(text, record, objects)
    text = _sets(text, record)
    text = _powers_of_values(text, record)
    text = _power_series(text, record)
    text = _joins(_images(text, record, lean_reader), record)
    if not lean_reader:
        text = _values(text, record)
    return _morphisms(_semirings(text, record), record)


# --- what is over what ----------------------------------------------------------------------------

_ATOM = r"(?:" + _NAME + r"|\((?:[^()]|\((?:[^()]|\([^()]*\))*\))*\))"
_OVER_RE = re.compile(r"(?<![\w.])(?:Algebra|Module)(?:\.[A-Z]\w*)? (" + _ATOM + r") (" + _ATOM + r")")
_PLACE = (r"(?:the localization of \$[^$]*\$ (?:away from|at) (?:every |each |all )?\$[^$]*\$"
          r"|(?:the localization )?\$[^$]*\$)")
_SAID_OVER = re.compile(
    r"(?:(?:the|an|a) (?:algebra|ring|module) )?\$([^$]*)\$(?P<middle> (?:is|has|as|be|being|are) (?:an? )?[^$,.;]*?"
    r"(?:algebra|module|present|finite)[^$,.;]*? over )(?P<top>" + _PLACE + r")")
_ALGEBRA_OVER = re.compile(r"(\b(?:algebra|module) )\$([^$]*)\$( over )\$([^$]*)\$")


def _is(said: str, lean: str) -> bool:
    if "localization" in said.lower() or re.search(r"\[1\s*/|_\{?[A-Za-z]\}?\s*\$?$|\[\\frac\{?1", said):
        return "Localization" in lean
    return _bare(said.replace("$", "")) == _bare(lean.strip("()"))


def over_the_right_way(text: str, record: str) -> str:
    """"R is an algebra over S" where Lean has `Algebra R S`, S as an algebra over R: turned round."""
    pairs = [(a, b) for a, b in _OVER_RE.findall(record) if a != b]
    if not pairs:
        return text

    def reversed_(top: str, base: str) -> bool:
        return any(_is(base, b) and _is(top, a) for a, b in pairs) \
            and not any(_is(base, a) and _is(top, b) for a, b in pairs)

    text = _SAID_OVER.sub(lambda m: f"{m['top']}{m['middle']}${m[1]}$" if reversed_(m[1], m["top"]) else m[0], text)
    return _ALGEBRA_OVER.sub(lambda m: f"{m[1]}${m[4]}${m[3]}${m[2]}$" if reversed_(m[2], m[4]) else m[0], text)


# --- conditions in words --------------------------------------------------------------------------

_WORDS = {
    "FiniteDimensional": "{1} is finite-dimensional over {0}", "CompactSpace": "{0} is compact",
    "CompleteSpace": "{0} is complete", "T2Space": "{0} is Hausdorff", "ConnectedSpace": "{0} is connected",
    "IsTopologicalGroup": "{0} is a topological group", "IsTopologicalRing": "{0} is a topological ring",
    "IsDomain": "{0} is a domain", "Nontrivial": "{0} has at least two elements", "Finite": "{0} is finite",
    "Nonempty": "{0} is not empty", "CharP": "{0} has characteristic {1}", "CharZero": "{0} has characteristic zero",
    "BorelSpace": "the measurable sets of {0} are its Borel sets", "HasZeroObject": "{0} has a zero object",
    "IsProbabilityMeasure": "{0} is a probability measure", "IsFiniteMeasure": "{0} is a finite measure",
    "NeZero": "{0} is not zero", "Function.Injective": "{0} is injective", "Function.Surjective": "{0} is surjective",
    "Function.Bijective": "{0} is bijective", "Injective": "{0} is injective", "Surjective": "{0} is surjective",
    "Bijective": "{0} is bijective", "Continuous": "{0} is continuous", "Measurable": "{0} is measurable",
    "IsOpen": "{0} is open", "IsClosed": "{0} is closed", "IsCompact": "{0} is compact",
    "RingHomSurjective": "{0} is surjective", "IsAlgClosed": "{0} is algebraically closed",
    "IsOrderedMonoid": "the order of {0} is compatible with its multiplication",
    "ContinuousConstSMul": "multiplying {1} by a fixed element of {0} is continuous",
    "CommRing": "{0} is a commutative ring", "Ring": "{0} is a ring", "Field": "{0} is a field",
    "CommGroup": "{0} is a commutative group", "Group": "{0} is a group", "Preorder": "{0} is preordered",
    "PartialOrder": "{0} is partially ordered", "LinearOrder": "{0} is linearly ordered",
    "IsNoetherianRing": "{0} is Noetherian", "IsLocalRing": "{0} is a local ring",
    "Module.FaithfullyFlat": "{1} is faithfully flat over {0}", "Module.Flat": "{1} is flat over {0}",
    "Module.Free": "{1} is free over {0}", "Module.Finite": "{1} is a finitely generated module over {0}",
    "IsNoetherian": "{1} is Noetherian over {0}", "IsArtinianRing": "{0} is Artinian", "IsReduced": "{0} is reduced",
    "IsPrincipalIdealRing": "every ideal of {0} is principal", "IsIntegrallyClosed": "{0} is integrally closed",
    "IsDedekindDomain": "{0} is a Dedekind domain", "IsSimpleGroup": "{0} is a simple group",
    "UniqueFactorizationMonoid": "elements of {0} factor into primes, in essentially one way",
    "ExistsAddOfLE": "whenever $a \\le b$ in {0}, some $c$ has $b = a + c$",
    "IsKilling": "the Killing form of {1} over {0} is non-degenerate",
    "IsTriangularizable": "the action of {1} on {2} is triangularizable over {0}",
    "IsFiniteKernel": "the kernel {0} is finite", "IsMarkovKernel": "the kernel {0} is a Markov kernel",
    "SigmaFinite": "{0} is σ-finite", "StandardBorelSpace": "{0} is a standard Borel space",
    "OpensMeasurableSpace": "the open sets of {0} are measurable", "Countable": "{0} is countable", "Infinite": "{0} is infinite",
    "LocallyCompactSpace": "{0} is locally compact", "SecondCountableTopology": "the topology of {0} has a countable basis",
    "Preadditive": "{0} is preadditive", "Abelian": "{0} is abelian", "Linear": "{1} is linear over {0}",
    "HasPullbacks": "{0} has pullbacks", "HasPushouts": "{0} has pushouts", "HasFiniteLimits": "{0} has finite limits",
    "HasFiniteColimits": "{0} has finite colimits", "Epi": "{0} is an epimorphism", "Mono": "{0} is a monomorphism",
    "IsIso": "{0} is an isomorphism", "PreservesFiniteLimits": "{0} preserves finite limits",
    "PreservesFiniteColimits": "{0} preserves finite colimits",
}
_OF_FUNCTOR = {"Full": "full", "Faithful": "faithful", "EssSurj": "essentially surjective", "Additive": "additive"}


def _latex(name: str) -> str:
    if name in _SETS:
        return _SETS[name]
    primes = name[len(name.rstrip("'")):]
    m = re.fullmatch(r"([^\W\d_₀-₉]+)_?([₀-₉\d]*)", name.rstrip("'"))
    if not m or len(m[1]) > 1 and m[1].isascii():
        return ""
    return _LETTER.get(m[1], m[1]) + (f"_{{{m[2].translate(_LOW)}}}" if m[2] else "") + primes


def _term(lean: str) -> str:
    """A name, a value f x or a quotient of Lean's in LaTeX, "" for anything else."""
    lean = lean.strip()
    if lean.startswith("(") and _close(lean, 0, "(", ")") == len(lean) - 1:
        lean = lean[1:-1]
    lean = lean.lstrip("↑↥⇑")
    if re.fullmatch(_NAME, lean) or lean in _SETS:
        return _latex(lean)
    m = re.fullmatch(r"(" + _NAME + r") (⧸ )?(" + _NAME + r")", lean)
    if m and _latex(m[1]) and _latex(m[3]):
        return f"{_latex(m[1])} / {_latex(m[3])}" if m[2] else f"{_latex(m[1])}({_latex(m[3])})"
    return ""


_ARG = r"((?:" + _NAME + r"|[ℕℤℚℝℂ]|\((?:[^()]|\([^()]*\))*\)))"
# Conditions of a form of their own, with what is said of the terms in them.
_FORMS = [
    (r"\(Ideal\.map \(algebraMap " + _ARG + " " + _ARG + r"\) " + _ARG + r"\)\.FG",
     "the ideal of {1} generated by the image of {2} is finitely generated"),
    (_ARG + r"\.FG", "{0} is finitely generated"),
    (r"eval " + _ARG + r" \(derivative " + _ARG + r"\) = 0", "{0} is a root of the derivative of {1}"),
    (r"DifferentiableAt \S+ " + _ARG + " " + _ARG, "{0} is differentiable at {1}"),
    (r"HasDerivAt " + _ARG + " " + _ARG + " " + _ARG, "{0} has the derivative {1} at {2}"),
    (r"IntervalIntegrable \(deriv " + _ARG + r"\) volume " + _ARG + " " + _ARG, "the derivative of {0} is integrable between {1} and {2}"),
    (r"IntervalIntegrable " + _ARG + r" volume " + _ARG + " " + _ARG, "{0} is integrable between {1} and {2}"),
    (r"ContinuousOn " + _ARG + r" \[\[" + _ARG + ", " + _ARG + r"\]\]", "{0} is continuous between {1} and {2}, ends included"),
    (r"Measurable \(Function\.uncurry " + _ARG + r"\)", "{0} is measurable as a function of both variables together"),
    (_ARG[:-1] + r"(?: " + _NAME + r")?) ⟂ₘ " + _ARG[:-1] + r"(?: " + _NAME + r")?)", "{0} and {1} are mutually singular"),
    (r"∀ \(\w+ : ℤ\), \(shiftFunctor " + _ARG + r" \w+\)\.Additive", "the shifts of {0} are additive functors"),
    (_ARG + r"\.toGrothendieck\.Subcanonical", "the Grothendieck topology that {0} generates is subcanonical"),
    (r"(" + _NAME + r") (" + _NAME + r") (?:≤|<) 0", ""),
]


def in_words(condition: str) -> str:
    """A condition of Lean's in ordinary words, "" where this file has no words for it."""
    condition = re.sub(r"[⇑↑]?\(ConcreteCategory\.hom (" + _NAME + r")\)", r"\1", condition).replace("⇑", "")
    condition = re.sub(r"^(?:Limits|CategoryTheory)\.", "", condition)
    # For every x of an interval, or every i of a type: the same words of one x.
    each = re.fullmatch(r"∀ (" + _NAME + r") ∈ (?:Set\.)?(I[co][co]|uI[co][co]) (" + _NAME + r") (" + _NAME + r"), ([^∀∃→]+)", condition)
    if each:
        inner, x, a, b = in_words(each[5]), *map(_latex, (each[1], each[3], each[4]))
        if not inner or not (x and a and b):
            return ""
        if each[2].startswith("u"):  # between the two, whichever is the larger
            return f"{inner} for every ${x}$ between ${a}$ and ${b}$" + (", ends included" if each[2] == "uIcc" else "") \
                if each[2] in ("uIcc", "uIoo") else ""
        left, right = _INTERVAL[each[2]]
        return f"{inner} for every ${x} \\in {left}{a}, {b}{right}$"
    each = re.fullmatch(r"(?:∀ \((" + _NAME + r") : (" + _NAME + r")\),|\((" + _NAME + r") : (" + _NAME + r")\) →) ([^∀∃→]+)", condition)
    if each and "shiftFunctor" not in condition:
        inner, i, kind = in_words(each[5]), _latex(each[1] or each[3]), _latex(each[2] or each[4])
        return f"{inner} for every ${i} \\in {kind}$" if inner and i and kind else ""
    for form, words in _FORMS:
        m = re.fullmatch(form, condition)
        if m and words:
            said = [_term(x) for x in m.groups()]
            return words.format(*(f"${s}$" for s in said)) if all(said) else ""
        if m:
            f, x = _latex(m[1]), _latex(m[2])
            return f"${f}({x}) {'<' if '<' in condition else chr(92) + 'le'} 0$" if f and x else ""
    functor = re.fullmatch(r"(" + _NAME + r")\.(\w+)", condition)
    if functor and functor[2] in _OF_FUNCTOR and _latex(functor[1]):
        return f"the functor ${_latex(functor[1])}$ is {_OF_FUNCTOR[functor[2]]}"
    on = re.fullmatch(r"ContinuousOn (" + _NAME + r") (?:\((Icc|Ioo|Ico|Ioc) (" + _NAME + r") (" + _NAME + r")\)|(" + _NAME + r"))", condition)
    if on:
        ends = [_latex(x) for x in (on[1], on[3] or on[5], on[4] or on[5])]
        if all(ends):
            left, right = _INTERVAL[on[2]] if on[2] else ("", "")
            return f"${ends[0]}$ is continuous on $" + (f"{left}{ends[1]}, {ends[2]}{right}" if on[2] else ends[1]) + "$"
    head, _, rest = condition.partition(" ")
    names = re.findall(_ARG, rest) if re.fullmatch(_ARG + r"(?: " + _ARG + r")*", rest) else []
    said = [_term(n) for n in names]
    if head not in _WORDS or not all(said) or len(said) != len(set(re.findall(r"\{\d\}", _WORDS[head]))):
        return ""
    return _WORDS[head].format(*(f"${s}$" for s in said))
