"""The order of a composition, checked against Lean's own text and put right by code.

Lean's `f ≫ g` is "first f, then g"; the ordinary $f \\circ g$ is "first g, then f". A model
that turns one sign into the other and keeps the order says something false, and it does so
nearly every time. Which order a formula of a sentence has can be read off by comparing the
things composed with those of the line, so no model is needed: a formula in the wrong order
is turned round (or, for the reader learning Lean, given Lean's own sign), and one whose
order cannot be made out is reported, so that Lean's line is shown instead."""
from __future__ import annotations

import re
from collections import Counter
from functools import lru_cache

THEN = "then"    # the first one written comes first: ≫, ⋙, .trans
AFTER = "after"  # the last one written comes first: ∘

_SIGN = {"≫": THEN, "⋙": THEN, "≪≫": THEN, "\\gg": THEN, "\\ggg": THEN, "∘": AFTER, "∘ₗ": AFTER, "\\circ": AFTER}
_OPEN = {"(": ")", "[": "]", "{": "}", "⟨": "⟩", "⦃": "⦄", "\\langle": "\\rangle", "\\{": "\\}"}
_CLOSE = set(_OPEN.values())
_BREAKS = set("=≠<>≤≥,:;∧∨¬↔→⟶⟵↦⇒≅≃≡∈∉⊆⊂∣•+-*·&|∀∃") | {"\\" + c for c in (
    "le leq ge geq ne neq lt gt land wedge lor vee neg lnot to iff leftrightarrow Leftrightarrow implies "
    "Rightarrow rightarrow longrightarrow Longrightarrow mapsto in notin subseteq subset equiv simeq cong cdot "
    "bullet times ast mid quad qquad forall exists colon hookrightarrow dots approx").split()}
_WORDS = re.compile(r"\s*(?:if and only if|iff|and|or|if|then|where|when|for all|for some|for|with|such that|"
                    r"implies|holds|is|are|to|in)\b.*", re.I)
_UPRIGHT = r"\\(?:text|textbf|textit|mathrm|mathbf|mathsf|mathit|mathcal|mathbb|mathfrak|operatorname)"
_TOKEN = re.compile(_UPRIGHT + r"\s*\{[^{}]*\}|\\[A-Za-z]+|\\.|≪≫|∘ₗ|.", re.S)
_GREEK = dict(zip("alpha beta gamma delta epsilon varepsilon zeta eta theta iota kappa lambda mu nu xi pi rho sigma "
                  "tau phi varphi chi psi omega Gamma Delta Theta Lambda Pi Sigma Phi Psi Omega".split(),
                  "αβγδεεζηθικλμνξπρστφφχψωΓΔΘΛΠΣΦΨΩ"))


class _Chain:
    """Things composed, one after another, at one level of brackets."""

    def __init__(self, kind: str, operands: list[str], signs: list[int], tokens: tuple[int, int], broken: bool):
        self.kind, self.operands, self.signs, self.tokens, self.broken = kind, operands, signs, tokens, broken


def _is_break(token: str) -> bool:
    words = re.fullmatch(_UPRIGHT + r"\s*\{([^{}]*)\}", token)  # not `\mathcal C`, which has no brackets
    return token in _BREAKS or bool(words and _WORDS.fullmatch(words[1]))


def _tokens(text: str) -> list[str]:
    return _TOKEN.findall(text)


def _chains(tokens: list[str]) -> list[_Chain]:
    """Every chain of compositions, at every level of brackets. [] where the brackets do not match."""
    found: list[_Chain] = []
    stack: list[tuple[str, int]] = []        # the bracket that will close each open level, and where it began
    levels: list[list] = [[0, []]]           # for each level: where the present stretch began, its signs

    def end(at: int) -> None:
        start, signs = levels[-1]
        if signs:
            kinds = {_SIGN[tokens[i]] for i in signs}
            cuts = [start - 1, *signs, at]
            parts = ["".join(tokens[a + 1:b]) for a, b in zip(cuts, cuts[1:])]
            # `f \circ_L g`: the letter under the sign belongs to the sign.
            parts = [re.sub(r"^\s*_(?:\{[^{}]*\}|\\[A-Za-z]+|\w)", "", p) if i else p for i, p in enumerate(parts)]
            if all(p.strip() for p in parts):
                found.append(_Chain(kinds.pop() if len(kinds) == 1 else "", parts, signs, (start, at),
                                    any(re.search(r"\\(?:forall|exists)|[∀∃]|\\\\", p) for p in parts)))

    for i, token in enumerate(tokens):
        if token in _OPEN:
            stack.append((_OPEN[token], i))
            levels.append([i + 1, []])
        elif token in _CLOSE:
            if not stack or stack.pop()[0] != token:
                return []
            end(i)
            levels.pop()
        elif _is_break(token):
            end(i)
            levels[-1] = [i + 1, []]
        elif token in _SIGN:
            levels[-1][1].append(i)
    if stack:
        return []
    end(len(tokens))
    return found


def _names(operand: str) -> Counter:
    """The names and numbers in one of the things composed, however it is set."""
    s = re.sub(_UPRIGHT + r"\s*\{([^{}]*)\}", r" \1 ", operand)
    s = re.sub(r"\\([A-Za-z]+)", lambda m: " " + _GREEK.get(m[1], "") + " ", s)
    s = re.sub(r"\^\{?-1\}?", " inv ", s.replace("⁻¹", " inv "))
    return Counter(t.lower() if len(t) > 1 else t for t in re.findall(r"[α-ωΑ-Ω]'*|[^\W\d_α-ωΑ-Ω]+'*|\d+", s))


def _flat(operands: list[str], kind: str) -> list[str]:
    """`(f ≫ g) ≫ h` as f, g, h: the brackets of a composition say nothing."""
    out = []
    for o in operands:
        bare = re.sub(r"\\(?:left|right|[Bb]igg?[lr]?)(?![A-Za-z])", "", o).strip()
        inner = _chains(_tokens(bare[1:-1])) if re.fullmatch(r"\(.*\)", bare, re.S) else []
        whole = [c for c in inner if c.tokens == (0, len(_tokens(bare[1:-1])))]
        out += _flat(whole[0].operands, kind) if whole and whole[0].kind == kind else [o]
    return out


@lru_cache(maxsize=4096)  # what is known in a part stands beside many of its lines
def _of_lean(code: str) -> tuple[tuple[str, list[Counter]], ...]:
    """The compositions in Lean's text: which order each is in, and the names in what is composed."""
    found = [(c.kind, [_names(o) for o in _flat(c.operands, c.kind)]) for c in _chains(_tokens(code)) if c.kind]
    for a, how, b in re.findall(r"([\w.'✝]+|\([^()]*\))\.(comp|trans) ([\w.'✝]+|\([^()]*\))", code):
        found.append((AFTER if how == "comp" else THEN, [_names(a), _names(b)]))
    return tuple(found)


def _alike(a: Counter, b: Counter) -> float:
    return 2 * sum((a & b).values()) / ((sum(a.values()) + sum(b.values())) or 1)


def _order(chain: _Chain, lean: tuple[tuple[str, list[Counter]], ...]) -> tuple[float, float]:
    """How well a chain of the sentence fits a composition of Lean's (as it should stand, the
    wrong way round), each from 0 to 1."""
    said = [_names(o) for o in _flat(chain.operands, chain.kind)]
    # `F.map a ≫ F.map b`: what all of them have in common does not tell one from another.
    shared = set.intersection(*(set(s) for s in said))
    if any(set(s) <= shared for s in said):
        shared = set()

    def telling(names: Counter) -> Counter:
        return Counter({t: n for t, n in names.items() if t not in shared}) or names

    said = [telling(s) for s in said]
    right = wrong = 0.0
    for kind, things in lean:
        for at in range(len(things) - len(said) + 1):
            window = [telling(t) for t in things[at:at + len(said)]]
            same = sum(map(_alike, said, window)) / len(said)
            turned = sum(map(_alike, said, reversed(window))) / len(said)
            if kind != chain.kind:
                same, turned = turned, same
            right, wrong = max(right, same), max(wrong, turned)
    return right, wrong


_CLEARLY = 0.25  # by this share of what is left open must one order fit better than the other
_KNOWN = 0.4     # and so well at least


def _verdict(chain: _Chain, near: tuple, far: tuple) -> str:
    """"right", "wrong" or "unclear"; "" where Lean's text has no composition to compare with."""
    if not near and not far:
        return ""
    for lean in (near, near + far):
        right, wrong = _order(chain, lean)
        if max(right, wrong) >= _KNOWN and abs(right - wrong) > _CLEARLY * (1 - max(right, wrong)) + 0.01:
            return "right" if right > wrong else "wrong"
        if min(right, wrong) >= 0.99:
            return "right"  # f and f, or a fact with both orders in it, such as f ≫ g = g ≫ f
    return "unclear"


@lru_cache(maxsize=64)  # every sentence of a part is compared with the same text
def _codes(text: str) -> tuple:
    return tuple(c for code in re.findall(r"`([^`]+)`", text) for c in _of_lean(code))


_FORMULA = re.compile(r"\$[^$]*\$|`[^`\n]+`")


def _each(text: str):
    """The formulas of a sentence that compose something, without their dollar signs."""
    for m in _FORMULA.finditer(text):
        if re.search(r"\\circ(?![A-Za-z])|\\ggg?(?![A-Za-z])|[∘≫⋙]", m[0]):
            yield m, m[0][1:-1]


def _turned(chain: _Chain, tokens: list[str]) -> str:
    """The chain written from its other end, and what is composed inside its brackets with it."""
    def turn(operand: str) -> str:
        m = re.fullmatch(r"(\s*(?:\\left\s*)?\()(.*)((?:\\right\s*)?\)\s*)", operand, re.S)
        if m:
            inner = _tokens(m[2])
            for c in _chains(inner):
                if c.tokens == (0, len(inner)) and c.kind == chain.kind:
                    return m[1] + _turned(c, inner) + m[3]
        return operand
    text = "".join(tokens[chain.tokens[0]:chain.tokens[1]])
    lead, tail = re.match(r"\s*", text)[0], re.search(r"\s*$", text)[0]
    sign = " " + tokens[chain.signs[0]] + " "
    return lead + sign.join(turn(o.strip()) for o in reversed(chain.operands)) + tail


def put_right(text: str, near: str, far: str, keep_lean_order: bool) -> str:
    """The sentence with each composition that is certainly the wrong way round put right.
    `near`: Lean's lines the sentence restates; `far`: the rest of the part. With
    `keep_lean_order` the sign is changed to Lean's, and otherwise the order."""
    if not re.search(r"\\circ(?![A-Za-z])|∘", text) or not re.search(r"[≫⋙∘]|\.comp |\.trans ", near + far):
        return text
    near_lean, far_lean = _codes(near), _codes(far)
    functors = "⋙" in near and "≫" not in near

    def fix(m: re.Match) -> str:
        code = m[0][0] == "`"
        tokens = _tokens(m[0][1:-1])
        for _ in range(12):  # one chain at a time: turning one round moves the others
            wrong = [c for c in _chains(tokens) if c.kind == AFTER and not c.broken
                     and _verdict(c, near_lean, far_lean) == "wrong"]
            if not wrong:
                break
            chain = max(wrong, key=lambda c: c.tokens[1] - c.tokens[0])  # the outermost: it turns what is inside it
            as_lean = THEN in {kind for kind, _ in near_lean + far_lean}
            if (keep_lean_order or code) and as_lean:
                for i in chain.signs:
                    tokens[i] = ("⋙" if code else "\\ggg") if functors else "≫" if code else "\\gg"
            else:
                tokens = tokens[:chain.tokens[0]] + _tokens(_turned(chain, tokens)) + tokens[chain.tokens[1]:]
        return m[0][0] + "".join(tokens) + m[0][-1]

    done, last = [], 0
    for m, _ in _each(text):
        done += [text[last:m.start()], fix(m)]
        last = m.end()
    return "".join(done) + text[last:]


def problem(text: str, near: str, far: str) -> str:
    """What is wrong with the order of a composition in the sentence, or ""."""
    near_lean, far_lean = _codes(near), _codes(far)
    for m, formula in _each(text):
        for chain in _chains(_tokens(formula)):
            verdict = _verdict(chain, near_lean, far_lean) if chain.kind else "unclear"
            if verdict == "wrong":
                return (f"The composition in {m[0]} is in the wrong order. Lean's `f ≫ g` means first f, then g: "
                        "in ordinary notation that is $g \\circ f$. Write the maps the other way round.")
            if verdict == "unclear":
                return (f"The order of the composition in {m[0]} does not follow from the lines. Lean's `f ≫ g` "
                        "means first f, then g, which is $g \\circ f$. Compose the very maps the line composes, "
                        "each written out as the line has it.")
    # "f followed by g": the words say which comes first.
    for a, b in re.findall(r"\$([^$]+)\$,? (?:is )?followed by (?:the \w+ )?\$([^$]+)\$", text):
        chain = _Chain(THEN, [a, b], [], (0, 0), False)
        if _verdict(chain, near_lean, far_lean) == "wrong":
            return (f"It says ${a}$ is followed by ${b}$. In the lines ${b}$ comes first: `f ≫ g` means first f, then g.")
    return ""


NOTE = ("`f ≫ g` (and `F ⋙ G` for functors): FIRST f, THEN g. The ordinary $\\circ$ runs the other way, so "
        "`f ≫ g` is $g \\circ f$; a sentence that writes $g \\circ f$ for `f ≫ g` is right.")
