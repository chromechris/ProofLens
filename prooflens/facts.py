"""Things a sentence says that Lean's own lines rule out: a closed ray for an open one, a product
sign where there is no product, "for all" where Lean has "for almost every". Each check reads the
lines and says nothing where they leave it open."""
from __future__ import annotations

import re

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
    return (_ray(text, lines) or _product(text, lines) or _scalar(text, lines) or _quotient(text, lines)
            or _almost(text, lines) or _bare_operation(text, record) or _embedding(text, lines))
