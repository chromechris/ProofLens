"""Slips that leave a sentence true but hard to read, put right from Lean's own lines: a double
inverse written as a tower of powers, Lean's bracket ⁅x, y⁆ or a pair written like an inner
product, Lean's predicates and projections shown to a reader who does not know Lean, a weaker
word than Lean's ("exact" for "short exact"). Only what the lines settle is changed; every other
sentence stays as the model wrote it."""

from __future__ import annotations

import re

from .names import given
from .signs import _MATH, _NAME, _NOT_FUNCTIONS, _bare, _close, _spelled

_CALL = r"\\(?:text|operatorname|mathrm)\{\s*"


def _in_maths(text: str, change) -> str:
    return _MATH.sub(lambda m: change(m[0]), text)


def _core(piece: str) -> str:
    """What is left of a term without casts, brackets, spaces and the proofs in `⟨x, hx⟩`."""
    piece = re.sub(r"\\langle|⟨", "⟨", re.sub(r"\\rangle|⟩", "⟩", piece))
    piece = re.sub(r"⟨([^⟨⟩,]+),\s*(?:\\text\{\s*)?h\w*'*(?:\s*\})?\s*⟩", r"\1", piece)
    return re.sub(r"[^\w'⟨⟩⁅⁆⟪⟫,]", "", _bare(re.sub(r"\\uparrow(?![A-Za-z])|[↑⇑↥]", "", piece)))


def _pairs(record: str, opening: str, closing: str) -> set[tuple[str, str]]:
    """The two sides of every bracket of one kind in Lean's lines."""
    found = set()
    for m in re.finditer(re.escape(opening), record):
        end = _close(record, m.start(), opening, closing)
        sides = _sides(record[m.start() + 1:end]) if end > 0 else None
        if sides:
            found.add((_core(sides[0]), _core(sides[1])))
    return found


def _sides(inner: str) -> tuple[str, str] | None:
    """The two sides of `a, b`, at the comma that is in no further bracket."""
    depth, commas = 0, []
    for i, c in enumerate(inner):
        depth += (c in "([{⟨⁅⟪") - (c in ")]}⟩⁆⟫")
        if c == "," and not depth and inner[i - 1:i] != "\\":
            commas.append(i)
    return (inner[:commas[0]], inner[commas[0] + 1:]) if len(commas) == 1 else None


def _brackets(text: str, record: str, lean_reader: bool) -> str:
    r"""`\langle x, n \rangle` reads as an inner product. Lean's ⁅x, n⁆ is written [x, n], and a
    pair (a point and a vector over it) in a part that also has inner products is written (x, v)."""
    lie, inner, pair = _pairs(record, "⁅", "⁆"), _pairs(record, "⟪", "⟫"), _pairs(record, "⟨", "⟩")
    lie, pair = lie - inner - pair, (pair - inner - lie if inner and not lean_reader else set())
    if not lie and not pair:
        return text

    def fix(maths: str) -> str:
        s = maths.replace("\\langle", "⟨").replace("\\rangle", "⟩")
        out, at = [], 0
        for m in re.finditer("⟨", s):
            end = _close(s, m.start(), "⟨", "⟩")
            sides = _sides(s[m.start() + 1:end]) if m.start() >= at and end > 0 else None
            if not sides:
                continue
            both = (_core(sides[0]), _core(sides[1]))
            if both not in lie and both not in pair:
                continue
            left, right = "[]" if both in lie else "()"
            within = s[m.start() + 1:end]
            if not lean_reader:  # ⟨x, hx⟩, an x of which hx says that it belongs there
                within = re.sub(r"⟨([^⟨⟩,]+),\s*(?:\\text\{\s*)?h\w*'*(?:\s*\})?\s*⟩", lambda n: n[1].strip(), within)
            out.append(s[at:m.start()] + left + within.strip() + right)
            at = end + 1
        s = "".join(out) + s[at:]
        return re.sub(r"⟩(?=[A-Za-z])", r"\\rangle ", re.sub(r"⟨(?=[A-Za-z])", r"\\langle ", s)) \
            .replace("⟨", "\\langle").replace("⟩", "\\rangle")
    return _in_maths(text, fix)


def _inverses(text: str, record: str) -> str:
    """Lean's a⁻¹⁻¹, the inverse of the inverse, as a^{-1^{-1}} or a^{-1 \\cdot -1}: other powers."""
    for name in set(re.findall(r"(?<![\w.])(" + _NAME + r")⁻¹⁻¹", record)):
        said = _spelled(name) + r"\s*\^\s*(?:\{-1\s*\^\s*\{-1\}\s*\}|\{-1\s*\\cdot\s*-1\}|\{-1\}\s*\^?\s*\{-1\}|\{-1\s*\{-1\}\})"
        text = _in_maths(text, lambda s: re.sub(said, lambda m: f"({m[0][:m[0].index('^')].strip()}^{{-1}})^{{-1}}", s))
    return text


def _code(text: str, record: str) -> str:
    """LaTeX in quoted code, which is shown letter for letter."""
    def fix(m: re.Match) -> str:
        said = m[0].replace("^{-1}", "⁻¹") if "⁻¹" in record else m[0]
        if "𝟙" in record:
            said = said.replace("\\mathbb{1}", "𝟙")

        def script(n: re.Match) -> str:
            found = [c for start in (0x1D49C, 0x1D4D0) if (c := chr(start + ord(n[1]) - 65)) in record]
            return found[0] if len(found) == 1 else n[0]
        return re.sub(r"\\mathcal\{([A-Z])\}", script, said)
    return re.sub(r"`[^`\n]+`", fix, text)


def _functions(text: str, record: str) -> str:
    """`(fun x => x + d) (a + c)` told as (x + d)(a + c), a product; `T% g` told as T mod g."""
    if "T% " in record:
        text = _in_maths(text, lambda s: re.sub(r"\bT\s*\\(?:bmod|mod)(?![A-Za-z])\s*", r"T\\% ", s))
    for x, body, value in set(re.findall(r"\(fun (" + _NAME + r") => ([^()=>]+)\) \(([^()]+)\)", record)):
        text = _in_maths(text, lambda s: re.sub(
            r"\(([^()]*)\)\s*\(([^()]*)\)",
            lambda m: f"({x} \\mapsto {m[1].strip()})({m[2].strip()})"
            if _bare(m[1]) == _bare(body) and _bare(m[2]) == _bare(value) else m[0], s) if x.isascii() else s)
    return text


_HAS_INFINITY = re.compile(r"ℝ≥0∞|ENNReal|EReal|ℕ∞|ENat|WithTop|WithBot|⊤ : ")  # Ioi 0 has ∞ in it there: it is (0, ∞]
_RAYS = {"Ioi": ("(", r", \infty)"), "Ici": ("[", r", \infty)"), "Iio": (r"(-\infty, ", ")"), "Iic": (r"(-\infty, ", "]")}


def _argument(s: str, at: int) -> tuple[str, int] | None:
    """The argument that starts here, a bracket or one letter, and where it ends."""
    gap = re.compile(r"(?:\s|\\[ ,:])*").match(s, at).end()
    if s[gap:gap + 1] == "(":
        end = _close(s, gap, "(", ")")
        return (s[gap + 1:end].strip(), end + 1) if end > 0 else None
    m = re.compile(r"(?:\\(?!text|operatorname|mathrm|to|in|and|land|lor|left|right|cdot)[A-Za-z]+|[A-Za-z])(?:_\{\w+\}|_\w)?'*(?![A-Za-z])").match(s, gap)
    return (m[0], m.end()) if m else None


def _rays(text: str, record: str, known: str = "") -> str:
    """Lean's names for the intervals without an end, for a reader who does not know them."""
    if _HAS_INFINITY.search(record + known):
        return text
    if not re.search(r"\bI(?:oi|ci|io|ic)\b", record) or re.search(r"[∑∏][^,`]*∈ (?:Finset\.)?I(?:oi|ci|io|ic)", record):
        return text

    def fix(s: str) -> str:
        while m := re.search(_CALL + r"(?:Set\.)?(Ioi|Ici|Iio|Iic)(?:\s*\}|\s+(\w)\s*\})", s):
            value = (m[2], m.end()) if m[2] else _argument(s, m.end())
            if not value or "," in value[0]:
                return s
            left, right = _RAYS[m[1]]
            s = s[:m.start()] + left + value[0] + right + s[value[1]:]
        return s
    return _in_maths(text, fix)


# Lean's predicates on one thing, and how one says it.
_PREDICATES = {"IsIso": "an isomorphism", "IsUnit": "a unit", "IsNilpotent": "nilpotent", "IsOpen": "open",
               "IsClosed": "closed", "IsCompact": "compact", "IsMaximal": "maximal", "Continuous": "continuous",
               "Injective": "injective", "Surjective": "surjective", "Bijective": "bijective", "Measurable": "measurable",
               "Monotone": "monotone", "Antitone": "antitone", "StrictMono": "strictly increasing"}


def _predicates(text: str, record: str) -> str:
    r"""`\operatorname{IsUnit}(P)` for the reader who does not know Lean: "P is a unit"."""
    def fix(s: str) -> str:
        at = 0
        while m := re.compile(_CALL + r"(?:Function\.)?(" + "|".join(_PREDICATES) + r")\s*\}").search(s, at):
            at = m.end()
            value = _argument(s, m.end())
            before = s[:m.start()].rstrip()
            if m[1] not in record or not value or before.endswith(("\\neg", "\\lnot", "¬")):
                continue
            rest = s[value[1]:].lstrip()
            if re.match(r"[\w({]|\\(?:text|operatorname|mathrm)\{(?!\s*(?:and|or|if|for|then|holds))", rest):
                continue  # a further argument
            thing, one = value[0], re.fullmatch(r"\s*([A-Za-z]) ([A-Za-z])\s*", value[0])
            if one and re.search(rf"\b{m[1]} \({one[1]} {one[2]}\)", record):
                thing = f"{one[1]}({one[2]})"  # set as `f i` it would look like a product
            told = f"{thing} \\text{{ is {_PREDICATES[m[1]]}}}"
            s, at = s[:m.start()] + told + s[value[1]:], m.start() + len(told)
        return s
    # "that $f$ is an isomorphism holds" has one verb too many.
    return re.sub(r"(\\text\{ is [a-z ]+\}\$) (?:holds|is true)(?=[ ,.;])", r"\1", _in_maths(text, fix))


_SAME_TWICE = re.compile(r"\$([^$]+)\$(?: \w+){0,3} (?:to|by|with|as|into) \$\1\$")


def _projections(text: str, record: str) -> str:
    """`f (m, s).1` is f(m): the first of the two that were just put into a pair. Only where a
    function is applied to it; `(i, k).2 = (j, k').2` by itself is what a step then simplifies."""
    was, alone = text, r"(?:(?<=[(`¬])|(?<=[=≠*+•∈∧∨↔→] ))"  # the name starts the term, and has one argument
    for f, a, b in set(re.findall(alone + "(" + _NAME + r") [↑⇑]?\((" + _NAME + r"), (" + _NAME + r")\)\.[12](?! ?[(\w↑⇑])", record)):
        if f in _NOT_FUNCTIONS:
            continue
        of = "(" + _spelled(f) + r")(\^\{\s*\\uparrow\s*\}|\\uparrow)?\s*"
        one, two = _spelled(a), _spelled(b)
        pair = r"\(\s*(" + one + r")\s*,\s*(" + two + r")\s*\)\s*(?:\.|_)\s*\{?([12])\}?(?!\d)"
        text = _in_maths(text, lambda s: re.sub(of + r"(?:\(\s*" + pair + r"\s*\)|" + pair + ")", lambda m: (
            f"{m[1]}({m[int(m[5]) + 2]})" if m[5] else f"{m[1]}({m[int(m[8]) + 5]})"), s))
        text = _in_maths(text, lambda s: re.sub("(" + _spelled(f) + r")\^\{\s*\\uparrow\s*\}\s*(?:\((" + two + r")\)|(" + two + r"))",
                                                lambda m: f"{m[1]}({m[2] or m[3]})", s))
    return was if _SAME_TWICE.search(text) and not _SAME_TWICE.search(was) else text


def _words(text: str, quoted: str) -> str:
    """A weaker or a different word than Lean's."""
    exact = re.findall(r"\b(\w*)Exact\b", quoted)
    if exact and set(exact) == {"Short"} and "short exact" not in text.lower():
        text = re.sub(r"\b(is|are|be)( also)? exact\b(?! sequence)", r"\1\2 short exact", text)
    once = {n for n in re.findall(r"\bContM?Diff(?:At|On|WithinAt)? [^`]*? 1 \(?(?:T% )?(" + _NAME + r")\)?(?: " + _NAME + r")*`", quoted)}
    for f in once - set(re.findall(r"\bContM?Diff\w* [^`]*? (?:∞|⊤|ω|[2-9n]) \(?(?:T% )?(" + _NAME + r")\b", quoted)):
        text = re.sub(r"\bsmooth(?= (?:map|function|section)? ?\$" + _spelled(f) + r"\s*\$)", "continuously differentiable", text)
        text = re.sub(r"(\$" + _spelled(f) + r"\s*\$ is (?:a )?)smooth\b", r"\1continuously differentiable", text)
    if re.search(r"Quotient \((?:right|left)Rel ", quoted):
        text = re.sub(r"\bquotient group of (left|right) cosets", r"set of \1 cosets", text)
    if "∂" in quoted and "rnDeriv" in quoted and "artialDeriv" not in quoted and "fderiv" not in quoted:
        text = re.sub(r"\bpartial derivatives?\b", "Radon–Nikodym derivative", text)
    return text


def _generated(text: str, quoted: str) -> str:
    """`Ideal.map f I` is the ideal that the image of I generates, not the image."""
    for ideal in set(re.findall(r"Ideal\.map (?:" + _NAME + r"|\([^()]*\)) (" + _NAME + r")(?![\w.])", quoted)):
        if re.search(r"'' ↑?\(?" + re.escape(ideal) + r"\b", quoted) or re.search(r"(?<!Ideal)\.map \S+ " + re.escape(ideal) + r"\b", quoted):
            continue
        text = re.sub(r"(?<!by )(?<!span of )(?<!generated from )\b(the|The) image of (?=(?:the ideal )?\$" + _spelled(ideal) + r"\s*\$)",
                      lambda m: m[1] + " ideal generated by the image of ", text)
    return text


def _twins(text: str, lines: list[str]) -> str:
    """Lean lists two sets of the same variables, X' and Y' from around the theorem and X and Y
    of the theorem itself, and the sentence speaks of the first, which have no part in the goal."""
    for line in lines:
        if "To prove:" not in line:
            continue
        things = [(n, says) for names, says in given(line) for n in names.split()]
        kinds, used = dict(things), {line.rpartition("To prove:")[2]}
        word = r"(?<![\w.'])[^\W\d][\w₀-₉]*'*"
        twins = {n for n in kinds if n.endswith("'") and n[:-1] in kinds}
        while True:  # a twin that the goal, or a fact or an object besides the twins, speaks of has a part
            speaks = " ".join([*used, *(says for n, says in things if n not in twins and not n.startswith("inst"))])
            idle = twins - set(re.findall(word, speaks))
            if idle == twins:
                break
            twins = idle

        def plain(says: str) -> str:
            return re.sub(r"(?<![\w.])[^\W\d][\w₀-₉]*'+", lambda m: m[0][:-1] if m[0] in twins else m[0], says)

        def about(n: str) -> set[str]:
            return {plain(says) for name, says in things if name.startswith("inst")
                    and re.search(r"(?<![\w.'])" + re.escape(n) + r"(?![\w'])", says)}
        twins = {n for n in twins if plain(kinds[n]) == kinds[n[:-1]] and about(n) == about(n[:-1])}
        said = [n for n in twins if any(re.search(_spelled(n), f) for f in _MATH.findall(text))]
        if not said:
            continue
        # Where the sentence brings in both, it tells them apart itself.
        aside = re.sub(r"\$[^$]*\$(?=-)|_\{?\w\}?", "", text)
        if any(re.search(_spelled(n[:-1]), f) for n in said for f in _MATH.findall(aside)):
            continue
        for n in said:
            text = _in_maths(text, lambda s: re.sub(_spelled(n), lambda m: m[0][:-1] if m[0].endswith("'") else m[0], s))
    return text


def put_right(text: str, lines: list[str], record: str, lean_reader: bool) -> str:
    """Every repair of this file. `lines`: Lean's lines the sentence restates; `record`: those and
    everything known there. Doing it twice changes nothing."""
    quoted = " ".join(lines)
    text = re.sub(r"(?<=[.$])\"\]\s*$", "", text)
    text = _in_maths(text, lambda s: re.sub(r"\\\\ in(?![A-Za-z])\s*(?:\\\\ )?", r"\\in ", s))
    if "'' ↑" in record:  # an earlier version took the arrow of a cast for the set
        text = _in_maths(text, lambda s: re.sub(r"\(\\uparrow\)\s*(\\text\{[^{}]*\})", r"(\\uparrow \1)", s))
    if "⊗ₜ" in record:
        text = _in_maths(text, lambda s: re.sub(r"(\\otimes_(?:\w|\{\w\}))\^(?:t\b|\{t\})", r"\1", s))
    text = _functions(_inverses(_code(text, record), quoted), quoted)
    text = _twins(_generated(_words(text, quoted), quoted), lines)
    text = _brackets(text, quoted, lean_reader)
    if not lean_reader:
        text = _projections(_predicates(_rays(text, quoted, record), quoted), quoted)
    return text
