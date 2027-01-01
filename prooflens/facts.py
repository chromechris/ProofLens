"""Things a sentence says that Lean's own lines rule out: a closed ray for an open one, a product
sign where there is no product, "for all" where Lean has "for almost every". Each check reads the
lines and says nothing where they leave it open."""
from __future__ import annotations

import re

from .matching import flat, form

_MATH = re.compile(r"\$[^$]*\$")
_END = r"(?:[^,$()\[\]]|\([^()$]*\)){1,60}?"
_UP = re.compile(r"([\[(\]])\s*(" + _END + r"),\s*\+?\s*\\infty\s*(?:\\right)?\s*[)\[\]]")
_DOWN = re.compile(r"[(\]\[]\s*-\s*\\infty\s*,\s*(" + _END + r")\s*(?:\\right)?\s*([\])\[])")
_RAYS = {"Ici": "closed at its end, [a, ∞)", "Ioi": "open at its end, (a, ∞)",
         "Iic": "closed at its end, (-∞, a]", "Iio": "open at its end, (-∞, a)"}


def _ray(text: str, lines: str) -> str:
    """[a, ∞) where Lean has `Ioi a`, which is (a, ∞); or a ray that goes the other way."""
    there = set(re.findall(r"\b(Ici|Ioi|Iic|Iio)\b", lines))
    if not there or re.search(r"[⊤∞]|\bI[co][co]\b", lines):
        return ""
    for formula in _MATH.findall(text):
        said = [(m[0], "Ici" if m[1] == "[" else "Ioi") for m in _UP.finditer(formula)]
        said += [(m[0], "Iic" if m[2] == "]" else "Iio") for m in _DOWN.finditer(formula)]
        for ray, kind in said:
            if kind not in there:
                right = "; ".join(f"`{k} a` is {_RAYS[k]}" for k in sorted(there))
                return f"The interval ${ray}$ is not the one of the lines: {right}. Write it that way."
    return ""


_BETWEEN = re.compile(r"([\[\]])([^\[\];]+;[^\[\];]+)([\[\]])")
_INTERVALS = {"[]": ("Icc", "[a, b]", "closed"), "][": ("Ioo", "(a, b)", "open"),
              "[[": ("Ico", "[a, b)", "half-open"), "]]": ("Ioc", "(a, b]", "half-open")}


def _interval(text: str, lines: str) -> str:
    """[a, b] where Lean has `Ico a b`, which is [a, b); or "the closed interval" for it."""
    if not re.search(r"\bI[co][co]\b", lines):
        return ""
    there: dict[str, set[str]] = {}  # what stands between the brackets: which brackets Lean's intervals have
    for code in re.findall(r"`([^`]+)`", lines):
        for m in _BETWEEN.finditer(flat(form(code, lean=True))):
            there.setdefault(m[2], set()).add(m[1] + m[3])
    kinds = {_INTERVALS[k] for ends in there.values() for k in ends if k in _INTERVALS}
    if not kinds:
        return ""
    right = "; ".join(f"`{name} a b` is ${written}$, {word}" for name, written, word in sorted(kinds))
    for formula in _MATH.findall(text):
        for m in _BETWEEN.finditer(flat(form(formula.strip("$")))):
            if m[2] in there and m[1] + m[3] not in there[m[2]]:
                return f"An interval in ${formula.strip('$')}$ has other ends than in the lines: {right}. Write it that way."
    said = re.search(r"(?<!half-)(?<!half )\b(closed|open) (?:unit )?interval", text)
    if said and said[1] not in {word for _, _, word in kinds} and not re.search(r"closed|open|Closed|Open|uIcc|segment|Ball", lines):
        return f"It speaks of {'an' if said[1] == 'open' else 'a'} {said[1]} interval. In the lines, {right}."
    return ""


def _product(text: str, lines: str) -> str:
    """A product sign where nothing is multiplied up: `Pi.single z 1 x` is not a product."""
    if not any(re.search(r"\\prod(?![A-Za-z])", f) for f in _MATH.findall(text)) \
            or re.search(r"[∏Π×!⨯]|[Pp]rod|\b[Pp]i\b(?!\.single)|∀[^`]*, (?:Type|[A-Z]\w* )|\) → ", lines):
        return ""
    single = " `Pi.single i a j` is $a$ if $j = i$ and $0$ otherwise." if ".single" in lines else ""
    return "It writes a product with \\prod. The lines have no product." + single


_COMPOSED = re.compile(r"[∘≫⋙◁▷⊚∙≪⥤]|\b[Cc]omp(?:osition|ose|osed)?\b|\.comp|[Tt]rans|\bmap")


def _scalar(text: str, lines: str) -> str:
    """r ∘ f where Lean has `r • f`, a multiple of f."""
    if "•" not in lines or _COMPOSED.search(lines) \
            or not any(re.search(r"(?<!\^)(?<!\^\{)\\circ(?![A-Za-z])", f) for f in _MATH.findall(text)):
        return ""
    return ("It writes a composition with \\circ. The lines have none: `r • f` is $r \\cdot f$, "
            "the multiple of $f$ by the scalar $r$.")


def _quotient(text: str, lines: str) -> str:
    """S ⊗ R/I where Lean has S ⊗ I."""
    if re.search(r"[/⧸⁻÷]|[Qq]uot|\bdiv|\bmod\b| % |\bcoker", lines):
        return ""
    for formula in _MATH.findall(text):
        plain = re.sub(r"\\(?:text|operatorname|mathrm)\s*\{[^{}]*\}", " ", formula)
        m = re.search(r"(?<![\w}/])([A-Z](?:_\w)?'*)\s*/\s*([A-Z](?:_\w)?'*)(?![\w/])", plain)
        if m:
            return f"It writes the quotient {m[1]}/{m[2]}. The lines have no quotient. Write what they have."
    return ""


def _almost(text: str, lines: str) -> str:
    """"For all x" where Lean says for almost every x."""
    points = set(re.findall(r"∀ᵐ \(?([^\W\d_][\w']*)", lines))
    if not points or re.search(r"almost|a\.\s?e\.|\bae\b|null set|measure zero|ᵐ", text):
        return ""
    point = "(?:" + "|".join(map(re.escape, points)) + r")(?![\w'])"
    if re.search(r"∀ \(?" + point, lines) or not re.search(
            r"(?:\b(?:for|at) (?:all |every |each |any )?\$\s*|\\forall\s*(?:\\[,;: ])?\s*)" + point, text):
        return ""
    return ("The lines say this only for almost every point (`∀ᵐ`: except on a set of measure zero). "
            "Say \"almost every\".")


def average(text: str, lines: str) -> str:
    """"The integral of f" where Lean has `⨍`, its average. `lines`: only what the sentence restates. Among the facts known
    there may well be one on the integral itself, which is not what the sentence speaks of."""
    said = " ".join(re.findall(r"`([^`]+)`", lines))
    if "⨍" not in said or "∫" in said or not re.search(r"\bintegral\b|\\int(?![A-Za-z])|∫", text, re.I) \
            or re.search(r"\baverage|\bmean\b|\bdivided\b|⨍", text, re.I):
        return ""
    return ("The lines have `⨍`, an average: the integral divided by the measure of the whole space, not the "
            "integral itself. Say \"the average\" for it, and keep the sign `⨍` in a formula.")


def _eventually(text: str, lines: str) -> str:
    """"For all n" where Lean says for all n from some point on, or near some point."""
    points = set(re.findall(r"∀ᶠ \(?([^\W\d_][\w']*)", lines))
    if not points or re.search(r"eventual|sufficient|enough|\blarge|\bsmall|\bnear|\bclose\b|neighbou?r|almost|from some|\\forall\s*\^|ᶠ|\blimit|tend", text):
        return ""
    point = "(?:" + "|".join(map(re.escape, points)) + r")(?![\w'])"
    if re.search(r"∀ \(?" + point, lines) or not re.search(
            r"(?:\b(?:for|at) (?:all |every |each |any )?\$\s*|\\forall\s*(?:\\[,;: ])?\s*)" + point, text):
        return ""
    return ("The lines say this only for `∀ᶠ`: for all points of some set of the filter (all large enough numbers, "
            "or all points near enough to one), not for every point. Say \"eventually\", or \"for all large enough\".")


# What a rewriting step turns into what, and the sign that comes or goes with it.
_TURNS_IT = r"(?:rewrit|convert|turn|chang|express|transform|replac|translat)\w*"
_TURNED = (r"\b(?:" + _TURNS_IT + r" (?:the |an? |each |every )?(?:[\w-]+ )?(?:{0})\b(?: [^.,;:]{{0,40}}?)?|"
           r"(?:{0}) (?:is|are|was|were|being|gets) (?:then |now )?" + _TURNS_IT + r")"
           r"\s(?:as|into|to|by|with) (?:the |an? )?(?:[\w-]+ )?(?:{1})\b")
_OF_NUMBERS = r"(?:natural[- ]number |scalar |natural[- ]scalar )(?:scalar )?multipli\w+"
_TURNS = [(re.compile(_TURNED.format(*sides), re.I), sign, grows, what, told) for sides, sign, grows, what, told in (
    ((r"(?:division|quotient|fraction)s?", r"(?:multiplication|product|multiplying)"), "/", False,
     "a multiplication by an inverse becomes a division", "a division becomes a multiplication"),
    ((r"(?:multiplication|product|inverse)s?", r"(?:division|quotient|fraction)"), "/", True,
     "a division becomes a multiplication by an inverse", "a multiplication becomes a division"),
    ((r"(?:subtraction|difference)s?", r"(?:addition|sum)"), " - ", False,
     "a sum with a negative becomes a difference", "a difference becomes a sum"),
    ((_OF_NUMBERS, r"multiplication"), " • ", False, "a product becomes a multiple `n • x`", "a multiple `n • x` becomes a product"))]


def _wrong_way(text: str, lines: str) -> str:
    """"Rewrites the division as a multiplication" of `rw [← div_eq_inv_mul]`, which does the opposite."""
    steps = re.findall(r"(?:[Rr]eplaces the claim|the known fact `[^`]*` from|the claim) `([^`]*)` (?:by|to) `([^`]*)`", lines)
    for said, sign, grows, what, told in _TURNS:
        if steps and said.search(text):
            more = [after.count(sign) - before.count(sign) for before, after in steps]
            if (min(more) < 0 <= -max(more)) if grows else (max(more) > 0 <= min(more)):
                return f"The step goes the other way. In the lines {what}; the sentence says that {told}. Say it as the lines have it."
    return ""


_KIND = r"(monoid|semigroup|group|semiring|ring|field)"
_STRUCTURE = re.compile(r"\b" + _KIND + r" \$\s*([A-Za-z](?:_\w)?'*)\s*\$")
_IS_A = re.compile(r"\$\s*([A-Za-z](?:_\w)?'*)\s*\$ (?:be|is) an? " + _KIND + r"\b(?! \w*morphism)")


def _bare_operation(text: str, record: str) -> str:
    """"A monoid G" where Lean gives G nothing but a multiplication."""
    for kind, name in _STRUCTURE.findall(text) + [(kind, name) for name, kind in _IS_A.findall(text)]:
        classes = set(re.findall(r" : ([A-Z]\w*) " + re.escape(name) + r"`", record))
        only = classes & {"Mul", "Add"}
        if only and not any(re.search(r"Monoid|Group|Ring|Field|Algebra|Lattice|One|Zero|Semi|Star", c) for c in classes):
            what = "multiplication" if only == {"Mul"} else "addition" if only == {"Add"} else "multiplication and an addition"
            return f"It calls ${name}$ a {kind}. The lines give ${name}$ only a {what}: say that and no more."
    return ""


def _embedding(text: str, lines: str) -> str:
    """"The set of parts is non-empty" where Lean says that some injective map into it exists."""
    maps = re.findall(r"Nonempty \([^()]*(?:\([^()]*\)[^()]*)*↪", lines)
    if not maps or len(maps) < len(re.findall(r"Nonempty|∅", lines)) \
            or not re.search(r"non-?empty|not empty", text) \
            or re.search(r"inject|embed|one-to-one|inclusion|↪|\\hookrightarrow|\\operatorname\{Hom|\bmaps?\b|\bmapping", text):
        return ""
    return ("It says that a set is non-empty. The lines say that an injective map exists "
            "(`Nonempty (A ↪ B)`: some injective map from A to B). Say that.")


def problem(text: str, lines: str, record: str) -> str:
    """`lines`: what the sentence restates, with what is known there; `record`: all of its part."""
    return (_ray(text, lines) or _interval(text, lines) or _eventually(text, lines) or _product(text, lines) or _scalar(text, lines) or _quotient(text, lines)
            or _almost(text, lines) or _wrong_way(text, lines) or _bare_operation(text, record) or _embedding(text, lines))
