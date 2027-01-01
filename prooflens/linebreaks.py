"""Where a long formula may go on in the next line.

TeX, and KaTeX like it, breaks a line after a relation or an operator and nowhere else. The goals of a long proof
hold chains of functions applied to functions that have neither, and those ran off the page. Such a chain, and no
other formula, gets further places to break: after a comma, before words set in the formula, and where that is not
enough after the bracket that opens the arguments of a function."""
from __future__ import annotations

import re
from functools import lru_cache

LONGEST = 30  # letters and signs that may stand together with no place to break

_PIECE = re.compile(r"\\(?:operatorname|text|math[a-z]+)\*?\s*\{[^{}]*\}|\\[a-zA-Z]+|\\[^a-zA-Z]|\s+|[^\\\s]")
_BREAKS_AFTER = re.compile(  # relations and operators: a line may end after them as it is
    r"[=<>+*:-]|\\(?:leq?|geq?|neq?|in|ni|notin|subseteq|subset|supseteq|supset|cup|cap|sqcup|sqcap|setminus|cdot|circ|times|to|mapsto"
    r"|(?:long)?(?:left|right|leftright)arrow|(?:Left|Right|Leftright)arrow|iff|implies|land|lor|wedge|vee|n?mid|equiv|sim|simeq"
    r"|approx|cong|oplus|otimes|bmod|div|pm|ll|gg|prec|preceq|perp|parallel|propto|star|bullet|triangle)")
_INSIDE, _OUTSIDE = {"{", r"\left", r"\begin"}, {"}", r"\right", r"\end"}
_NO_WIDTH = {"{", "}", "^", "_", "&"}


def _width(piece: str) -> int:
    if piece in _NO_WIDTH or piece.isspace():
        return 0
    return len(piece[piece.index("{") + 1:-1]) if piece[-1] == "}" and len(piece) > 2 else 1


def width(text: str) -> int:
    """How many letters and signs a reader sees of a text with formulas between dollar signs."""
    return sum(sum(map(_width, _PIECE.findall(part))) if i % 2 else len(part) for i, part in enumerate(text.split("$")))


@lru_cache(maxsize=20000)
def breakable(math: str, mark: str = r"\allowbreak ", longest: int = LONGEST) -> str:
    """The formula with `mark` at the places where a line may end that otherwise could not. Most formulas come back
    as they are."""
    if len(math) <= longest:
        return math
    pieces = _PIECE.findall(math)
    if "".join(pieces) != math:  # nothing is changed in what is not understood
        return math
    ends: set[int] = set()  # a line may end after these pieces
    depth = width = 0
    comma = bracket = None  # the last such place since a line could end, with the width up to it
    for i, piece in enumerate(pieces):
        words = piece.startswith(r"\text{ ")
        if words and not depth and i and width:
            comma = (i - 1, width)
        width += _width(piece)
        depth += (piece in _INSIDE) - (piece in _OUTSIDE)
        if depth:
            continue
        if _BREAKS_AFTER.fullmatch(piece):
            width, comma, bracket = 0, None, None
            continue
        if piece == ",":
            j = i
            while j + 1 < len(pieces) and (pieces[j + 1].isspace() or pieces[j + 1] in (r"\ ", r"\,")):
                j += 1
            comma = (j, width)
        elif piece == "(" and i + 1 < len(pieces) and re.match(r"\\operatorname|\\mathit", pieces[i + 1]):
            bracket = (i, width)
        place = comma or bracket
        if width > longest and place:
            ends.add(place[0])
            width -= place[1]
            comma = (comma[0], comma[1] - place[1]) if comma and comma[0] > place[0] else None
            bracket = (bracket[0], bracket[1] - place[1]) if bracket and bracket[0] > place[0] else None
    return "".join(p + mark if i in ends else p for i, p in enumerate(pieces)) if ends else math


_FORMULA = re.compile(r"`[^`]*`|\$([^$]+)\$")  # a dollar sign in Lean code between backticks is one of Lean's


def formulas(value) -> set[str]:
    """Every formula between dollar signs in the texts of `value` (texts, lists and dictionaries of them)."""
    if isinstance(value, str):
        return {m[1] for m in _FORMULA.finditer(value) if m[1]} if "$" in value else set()
    parts = value.values() if isinstance(value, dict) else value if isinstance(value, (list, tuple)) else ()
    return set().union(*map(formulas, parts)) if parts else set()


def changed(value) -> dict[str, str]:
    """The formulas in `value` that need more places to break, each with its broken form."""
    return {f: b for f in formulas(value) if (b := breakable(f)) != f}


def in_text(text: str) -> str:
    """The text with its long formulas as KaTeX can break them."""
    return _FORMULA.sub(lambda m: "$" + breakable(m[1]) + "$" if m[1] else m[0], text) if "$" in text else text
