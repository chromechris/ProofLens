"""Lean's formulas in ordinary notation, by fixed code: a small reader of what Lean prints.

It reads a formula with Lean's own rules for what binds what, and writes the same tree in
LaTeX, with a bracket wherever Lean's reading needs one. It knows a limited set of signs. A
formula with anything else in it is not guessed at: `Unread` is raised, and whoever asked
shows Lean's own text instead. No model is involved."""
from __future__ import annotations

import re
import unicodedata

from .compose import _GREEK

_LETTER = {letter: "\\" + name for name, letter in _GREEK.items() if not name.startswith("var")}
_LETTER.update({"ε": r"\varepsilon", "φ": r"\varphi", "ϕ": r"\phi", "ϖ": r"\varpi", "ℓ": r"\ell"})
_LETTER["ο"] = "o"
SETS = {"ℕ": r"\mathbb{N}", "ℤ": r"\mathbb{Z}", "ℚ": r"\mathbb{Q}", "ℝ": r"\mathbb{R}", "ℂ": r"\mathbb{C}",
        "Nat": r"\mathbb{N}", "Int": r"\mathbb{Z}", "Real": r"\mathbb{R}", "ℝ≥0": r"\mathbb{R}_{\ge 0}",
        "ℝ≥0∞": r"[0, \infty]", "ENNReal": r"[0, \infty]", "NNReal": r"\mathbb{R}_{\ge 0}", "ℕ∞": r"\mathbb{N} \cup \{\infty\}",
        "EReal": r"[-\infty, \infty]", "ℕ+": r"\mathbb{N}_{>0}"}
_LOW = str.maketrans("₀₁₂₃₄₅₆₇₈₉ᵢⱼₐₑₒₓₕₖₗₘₙₚₛₜᵣᵤᵥ", "0123456789ijaeoxhklmnpstruv")
_LOWS = "₀₁₂₃₄₅₆₇₈₉ᵢⱼₐₑₒₓₕₖₗₘₙₚₛₜᵣᵤᵥ"


class Unread(Exception):
    """A formula, or a piece of one, that this file has no reading for."""


# --- tokens ---------------------------------------------------------------------------------------

_FIRST = r"(?:[A-Za-z_\u0370-\u03A2\u03A4-\u03BA\u03BC-\u03FF\u2102\u210D\u2113\u2115\u2119\u211A\u211D\u2124]|[\U0001D400-\U0001D7CB]|[\u210B-\u2112\u211B-\u2131\u2133\u2134\u212C\u212D\u210C\u2128])"
_REST = r"(?:" + _FIRST + r"|[0-9'!?" + _LOWS + r"])"
_IDENT = re.compile(_FIRST + r"(?:" + _REST.replace("!?", "") + r")*(?:\.(?:" + _FIRST + r"(?:" + _REST.replace("!?", "") + r")*|\d+))*")
_NUMBER = re.compile(r"[0-9]+(?:\.[0-9]+)?")
_SIGNS = sorted("""
!= ( ) { } ⦃ ⦄ ⟨ ⟩ ⟪ ⟫ ⁅ ⁆ ‖ ⌊ ⌋ ⌈ ⌉ ⟦ ⟧ [ ] , : | // => ↦ := ∀ ∃ ∃! ∀ᵐ ∀ᶠ ∃ᶠ ∑ ∏ ⋃ ⋂ ⨆ ⨅ ∫ ∫⁻ ∂ ¬ √ # ↑ ⇑ ↥ ∅ ⊤ ⊥ ∞ ⋯
↔ → ∨ ∧ × ⊕ ≃ ≃* ≃+ ≃+* ≃ₜ ≃ₗ ≃ₐ ≃o ≃ᵢ ↪ ↪o ↪g →* →+ →+* →ₗ →L →ₐ →ₚ →o →₀ →*₀ ≃*₀ ⊣ ⟶ ⥤ ≅
= ≠ < ≤ > ≥ ∈ ∉ ⊆ ⊂ ∣ ≪ ≈ ≡ =ᶠ =ᵐ ≤ᶠ ≤ᵐ ∪ ∩ \\ + - * / % • ^ ∘ ∘ₗ ∘L ⊔ ⊓ ⊗ ⊗ₜ ×ˢ '' ⁻¹' ≫ ≪≫ +ᵥ -ᵥ ⋙ ⧸ ∆ ⬝ᵥ *ᵥ ᵥ* ∙ :: ⁻¹ ᶜ ˣ ᵒᵖ ᵐᵒᵖ ᵀ ᴴ ᗮ ! ₊ ₑ ^[ 𝟙 𝟭 .
""".split(), key=len, reverse=True)
_WORDS = {"fun", "if", "then", "else", "in", "with"}
_REFUSED = {"on", "match", "let", "have", "do", "show", "by", "from", "λ", "Π", "Σ", "end", "suffices", "return"}


def _tokens(text: str) -> list[tuple[str, str, bool]]:
    """(kind, text, whether a space stands before it)."""
    text = re.sub(r"(?<=[\w'])\.\{[^{}]*\}", "", text)  # Category.{v, u}: the universes, which say nothing here
    out, at, space = [], 0, False
    while at < len(text):
        if text[at] == " ":
            at, space = at + 1, True
            continue
        special = next((s for s in ("ℝ≥0∞", "ℝ≥0", "ℕ∞", "ℕ+") if text.startswith(s, at)
                        and not re.match(r"[\w']", text[at + len(s):at + len(s) + 1])), "")
        if special == "ℕ+" and re.match(r"\s*[\w(]", text[at + 2:]):
            special = ""
        special = special or (text[at] if text[at] in "∠∡" else "")  # ∠ a p b: the angle, a function of three points
        if special:
            out.append(("name", special, space))
            at, space = at + len(special), False
            continue
        if text[at] not in "𝟙𝟭" and (m := _IDENT.match(text, at)):
            word = m[0]
            if word in _REFUSED:
                raise Unread(word)
            out.append(("word" if word in _WORDS else "name", word, space))
        elif m := _NUMBER.match(text, at):
            out.append(("number", m[0], space))
        else:
            sign = next((s for s in _SIGNS if text.startswith(s, at)), "")
            if not sign:
                raise Unread(text[at])
            out.append(("sign", sign, space))
            at, space = at + len(sign), False
            continue
        at, space = m.end(), False
    return out


# --- the tree -------------------------------------------------------------------------------------
# ("name", n) ("number", n) ("dots",) ("app", f, [args]) ("dot", x, field) ("in", op, param, a, b)
# ("not", a) ("neg", a) ("cast", a) ("lambda", binders, body) ("all"/"some"/"only", binders, body)
# ("big", sign, binders, condition, body) ("int", ...) ("tuple", [..]) ("angle", [..]) ("round", x)
# ("pi", [binder], what depends on it) ("list", [..]) ("such", binder, body) ("norm"...) ("post", sign, x) ("if", c, a, b) ...
# A binder is (names, how, set) with how ":" or a relation sign, set None where Lean gives no type.

# As declared in Lean 4.37 (Init) and Mathlib. sign: (what it binds like, what its left side must bind like, its right side)
_L, _R, _N = (lambda p: (p, p, p + 1)), (lambda p: (p, p + 1, p)), (lambda p: (p, p + 1, p + 1))
INFIX = {
    "↔": _N(20), "→": _R(25), "∨": _R(30), "∧": _R(35), "×": _R(35), "⊕": _R(30),
    **{s: _N(25) for s in ("≃", "≃*", "≃+", "≃+*", "≃ₜ", "≃ₗ", "≃ₐ", "≃o", "≃ᵢ", "↪", "↪o", "↪g")},
    **{s: _R(25) for s in ("→*", "→+", "→+*", "→ₗ", "→L", "→ₐ", "→ₚ", "→o", "→₀", "→*₀")},
    "≃*₀": _N(25), "⊣": _N(15), "⟶": _R(10), "⥤": _R(26), "≅": _N(10),
    **{s: _N(50) for s in ("=", "≠", "<", "≤", ">", "≥", "∈", "∉", "⊆", "⊂", "∣", "≪", "≈", "≡", "=ᶠ", "=ᵐ", "≤ᶠ", "≤ᵐ")},
    "∪": _L(65), "+": _L(65), "-": _L(65), "⊔": _L(68), "⊓": _L(69), "∩": _L(70), "\\": _N(70),
    "*": _L(70), "/": _L(70), "%": _L(70), "•": _R(73), "^": _R(80), "∘": _R(90), "∘ₗ": _R(80), "∘L": _R(80),
    "≫": _R(80), "≪≫": _R(80), "⋙": _R(80), "+ᵥ": _R(65), "-ᵥ": _L(65), "''": _R(80), "⁻¹'": _R(80), "×ˢ": _R(82), "⊗": _L(100), "⊗ₜ": _L(100),
    "⧸": (35, 35, 34), "∆": _L(100), "⬝ᵥ": _L(72), "*ᵥ": _R(73), "ᵥ*": _L(73), "::": _R(67), "∙": (70, 70, 70),
}
RELATIONS = {s for s, p in INFIX.items() if p[0] == 50}
_PARAMETER = {"⊗", "⊗ₜ", "→ₗ", "→L", "→ₐ", "→ₚ", "≃ₗ", "≃ₐ", "=ᶠ", "=ᵐ", "≤ᶠ", "≤ᵐ"}
_BIG = {"∑": 67, "∏": 67, "⋃": 60, "⋂": 60, "⨆": 60, "⨅": 60}
_POSTFIX = {"⁻¹", "ᶜ", "ˣ", "ᵒᵖ", "ᵐᵒᵖ", "ᵀ", "ᴴ", "ᗮ", "!"}
_ATOM, _TOP = 1024, 2000


class _Reader:
    def __init__(self, text: str):
        self.tokens, self.at = _tokens(text), 0

    def peek(self, ahead: int = 0) -> str:
        i = self.at + ahead
        return self.tokens[i][1] if i < len(self.tokens) and self.tokens[i][0] != "name" else ""

    def kind(self, ahead: int = 0) -> str:
        i = self.at + ahead
        return self.tokens[i][0] if i < len(self.tokens) else ""

    def spaced(self) -> bool:
        return self.at < len(self.tokens) and self.tokens[self.at][2]

    def next(self) -> str:
        self.at += 1
        return self.tokens[self.at - 1][1]

    def take(self, sign: str) -> None:
        if self.peek() != sign:
            raise Unread(f"no {sign}")
        self.at += 1

    def has(self, sign: str) -> bool:
        if self.peek() == sign:
            self.at += 1
            return True
        return False

    # --- operators

    def formula(self, least: int = 0) -> tuple:
        left, binds = self.prefixed()
        while True:
            sign = self.peek()
            if sign not in INFIX:
                return left
            own, on_left, on_right = INFIX[sign]
            if own < least:
                return left
            if binds < on_left:
                raise Unread(f"{sign} after something that binds less")
            # Lean prints a space on both sides of these. Without one the sign is the beginning of
            # another notation, of which Mathlib has hundreds: `T% s`, `f ∣_ U`, `M →A[R] N`.
            if not self.spaced():
                raise Unread(f"{sign} without a space")
            self.at += 1
            if not self.spaced() and not (sign in _PARAMETER and self.peek() == "["):
                raise Unread(f"{sign} without a space")
            parameter = None
            if sign in _PARAMETER:
                if self.peek() == "[":
                    self.take("[")
                    parameter = self.formula()
                    self.take("]")
                elif sign != "⊗":
                    raise Unread(sign)
            right = self.formula(on_right)
            if sign == "≡":
                self.take("[")
                if self.kind() != "name" or self.next() not in ("MOD", "ZMOD"):
                    raise Unread("≡")
                parameter = self.formula()
                self.take("]")
            left, binds = ("in", sign, parameter, left, right), own

    def family(self) -> tuple | None:
        """`(i : ι) → M i`, what depends on an element: read as such, or None."""
        start, closing = self.at, {"(": ")", "{": "}", "⦃": "⦄"}.get(self.peek())
        if closing and self.kind(1) == "name":
            self.at += 1
            names = []
            while self.kind() == "name":
                names.append(self.next())
            if self.has(":"):
                kind = self.formula()
                if self.has(closing) and self.has("→"):
                    if any("." in n for n in names):
                        raise Unread("binder")
                    return ("pi", [(names, ":", kind)], self.formula())
        self.at = start
        return None

    def prefixed(self) -> tuple[tuple, int]:
        if found := self.family():
            return found, 25
        sign = self.peek()
        if sign in ("∀", "∃", "∃!", "∀ᵐ", "∀ᶠ", "∃ᶠ"):
            self.at += 1
            binders = self.binders()
            over = None
            if sign == "∀ᵐ":
                self.take("∂")
                over = self.formula(70)
                if self.has("∂"):
                    raise Unread("∂")
            elif sign in ("∀ᶠ", "∃ᶠ"):
                self.take("in")
                over = self.formula(51)
            self.take(",")
            return ("all" if sign == "∀" else "some" if sign == "∃" else "only" if sign == "∃!" else sign,
                    binders, self.formula(), over), _TOP
        if sign == "fun":
            self.at += 1
            binders = self.binders(until=("=>", "↦"))
            if not (self.has("=>") or self.has("↦")):
                raise Unread("fun")
            return ("lambda", binders, self.formula()), _TOP
        if sign in _BIG:
            self.at += 1
            binders = self.binders()
            condition = self.formula() if self.has("with") else None
            self.take(",")
            return ("big", sign, binders, condition, self.formula(_BIG[sign])), _BIG[sign]
        if sign in ("∫", "∫⁻"):
            return self.integral(), 60
        if sign == "if":
            self.at += 1
            condition = self.formula()
            self.take("then")
            first = self.formula()
            self.take("else")
            return ("if", condition, first, self.formula()), _TOP
        if sign == "¬":
            self.at += 1
            return ("not", self.formula(40)), 1024
        if sign == "-":
            self.at += 1
            return ("neg", self.formula(75)), 75
        if sign == "√":
            self.at += 1
            return ("root", self.atom()), _ATOM
        return self.applied()

    def integral(self) -> tuple:
        lower = self.next() == "∫⁻"
        binders = self.binders()
        place = None
        if self.has("in"):
            first = self.formula(51)
            if self.has("."):
                self.take(".")
                place = ("from", first, self.formula(51))
            else:
                place = ("over", first)
        self.take(",")
        body = self.formula(60)
        measure = self.formula(70) if self.has("∂") else None
        return ("int", lower, binders, place, body, measure)

    def binders(self, until: tuple = (",", "∂", "in", "with")) -> list[tuple]:
        """The variables after ∀, ∃, fun, ∑: (names, ":" or a relation, set or None)."""
        found: list[tuple] = []
        loose: list[str] = []
        while True:
            sign = self.peek()
            if sign in ("(", "{", "⦃"):
                if loose:
                    found.append((loose, "", None))
                    loose = []
                self.at += 1
                names = self.names()
                self.take(":")
                kind = self.formula()
                self.take({"(": ")", "{": "}", "⦃": "⦄"}[sign])
                found.append((names, ":", kind))
                continue
            if self.kind() == "name":
                loose.append(self.simple())
                continue
            if sign == ":" and loose:
                self.at += 1
                found.append((loose, ":", self.formula()))
                loose = []
            elif sign in RELATIONS and len(loose) == 1:
                self.at += 1
                found.append((loose, sign, self.formula(51)))
                loose = []
            break
        if loose:
            found.append((loose, "", None))
        if not found or self.peek() not in until:
            raise Unread("binder")
        return found

    def simple(self) -> str:
        name = self.next()
        if "." in name:
            raise Unread(name)
        return name

    def names(self) -> list[str]:
        names = []
        while self.kind() == "name":
            names.append(self.simple())
        if not names:
            raise Unread("no name")
        return names

    # --- applications and atoms

    _STARTS = {"(", "{", "⟨", "⟪", "⁅", "‖", "⌊", "⌈", "⟦", "↑", "⇑", "↥", "∅", "⊤", "⊥", "∞", "⋯", "#", "𝟙", "𝟭"}

    def applied(self) -> tuple[tuple, int]:
        head = self.atom()
        args = []
        while True:
            sign = self.peek()
            if sign == "‖" and self._closes_norm and not self.spaced():
                break  # ‖f x‖ ends here; in ‖f ‖x‖‖ the second sign has a space before it
            if self.kind() in ("name", "number") or sign in self._STARTS:
                if not self.spaced():
                    raise Unread("two things without a space")
                args.append(self.atom())
                if args[-1][0] == "series" and args[-1][2] != ("name", "X"):
                    raise Unread("a shift after an application")  # f a⟦n⟧ is (f a)⟦n⟧, but R in f R⟦X⟧ stands alone
            elif sign == "fun":
                args.append(self.prefixed()[0])
                return ("app", head, args), _TOP
            else:
                break
        if not args:
            return head, _ATOM
        if head[0] == "name" and head[1][0] in "ΠΣ":
            raise Unread(head[1])  # `Π₀ (i : ι), M i` binds i; nothing here is applied to anything
        if head[0] in ("dots", "tuple", "angle", "list", "such") or head[0] == "number" and head[1] not in "01":
            raise Unread("applied")
        return ("app", head, args), 1023

    _closes_norm = False

    def atom(self) -> tuple:
        x = self.bare()
        while True:
            sign = self.peek()
            if sign in _POSTFIX and (not self.spaced() or sign == "!"):
                self.at += 1
                x = ("post", sign, x)
            elif sign == "^[":
                self.at += 1
                times = self.formula()
                self.take("]")
                x = ("times", x, times)
            elif sign == "[" and not self.spaced() and x[0] == "name" and len(x[1].rstrip("'" + _LOWS)) == 1:
                self.at += 1
                side = self.peek()
                if x[1] == "𝓝" and side in ("<", ">", "≤", "≥", "≠") and self.peek(1) == "]":
                    self.at += 2  # 𝓝[>] a: the neighbourhoods of a, looked at only to its right
                    x = ("side", side)
                    continue
                inside = self.formula()
                self.take("]")
                x = ("index", x, inside)
            elif sign == "(" and not self.spaced() and x == ("name", "C"):
                self.at += 1  # C(X, Y), the continuous maps from X to Y
                source = self.formula()
                self.take(",")
                x = ("maps", source, self.formula())
                self.take(")")
            elif sign == "⟦" and not self.spaced():
                self.at += 1
                inside = self.formula()
                self.take("⟧")
                x = ("series", x, inside)
            elif sign == "." and not self.spaced() and self.peek(1) != ".":
                self.at += 1
                if self.kind() == "number":
                    x = ("dot", x, self.next())
                elif self.kind() == "name":
                    for part in self.next().split("."):
                        x = ("dot", x, part)
                else:
                    raise Unread(".")
            else:
                return x

    def bare(self) -> tuple:
        kind, sign = self.kind(), self.peek()
        if kind == "number":
            return ("number", self.next())
        if kind == "name":
            return ("name", self.next())
        if not kind:
            raise Unread("the end")
        self.at += 1
        if sign in ("↑", "⇑", "↥"):
            if self.spaced():
                raise Unread(sign)
            return ("cast", sign, self.atom())
        if sign in ("∅", "⊤", "⊥", "∞"):
            return ("sign", sign)
        if sign == "⋯":
            return ("dots",)
        if sign in ("𝟙", "𝟭"):
            return ("sign", sign)
        if sign == "#":
            return ("size", self.atom())
        if sign == "(":
            outer, self._closes_norm = self._closes_norm, False
            inside = [self.formula()]
            if self.has(":"):
                self.formula()
                self.take(")")
                self._closes_norm = outer
                if inside[0][0] == "name" and self.peek() == "×":
                    raise Unread("a pair whose second part depends on its first")  # (i : ι) × M i
                return ("round", inside[0])
            while self.has(","):
                inside.append(self.formula())
            self.take(")")
            self._closes_norm = outer
            return ("tuple", inside) if len(inside) > 1 else ("round", inside[0])
        if sign in ("⟨", "⟪", "⁅"):
            closing = {"⟨": "⟩", "⟪": "⟫", "⁅": "⁆"}[sign]
            inside = [self.formula()]
            while self.has(","):
                inside.append(self.formula())
            self.take(closing)
            if sign == "⟪" and self.kind() == "name" and not self.spaced() and self.tokens[self.at][1].startswith("_"):
                self.at += 1  # ⟪x, y⟫_𝕜: the field, which the spaces settle
            return ({"⟨": "angle", "⟪": "inner", "⁅": "bracket"}[sign], inside)
        if sign == "‖":
            outer, self._closes_norm = self._closes_norm, True
            inside = self.formula()
            self.take("‖")
            self._closes_norm = outer
            return ("norm", inside, self.next() if self.peek() in ("₊", "ₑ") and not self.spaced() else "")
        if sign == "|":
            inside = self.formula()
            self.take("|")
            return ("abs", inside)
        if sign in ("⌊", "⌈"):
            inside = self.formula()
            self.take("⌋" if sign == "⌊" else "⌉")
            return ("floor" if sign == "⌊" else "ceil", inside, self.next() if self.peek() == "₊" else "")
        if sign == "⟦":
            inside = self.formula()
            self.take("⟧")
            return ("class", inside)
        if sign == "{":
            return self.braces()
        raise Unread(sign)

    def braces(self) -> tuple:
        start = self.at
        try:  # {x | p}, {x : T | p}, {x ∈ s | p}, {x : T // p}
            binders = self.binders(until=("|", "//"))
            kind = self.next()
            body = self.formula()
            self.take("}")
            if len(binders) != 1:
                raise Unread("{")
            return ("such", binders[0], body)
        except Unread:
            if any(t[1] == "//" for t in self.tokens[start:]):
                raise
            self.at = start
        inside = [self.formula()]
        if self.has("|"):  # {f x | (x : T)}: shown with the variables Lean binds
            raise Unread("{ | }")
        while self.has(","):
            inside.append(self.formula())
        self.take("}")
        return ("list", inside)


def read(text: str) -> tuple:
    """The tree of a formula of Lean's. Raises Unread where any of it is not understood."""
    reader = _Reader(text)
    tree = reader.formula()
    if reader.at != len(reader.tokens):
        raise Unread("something is left over: " + reader.tokens[reader.at][1])
    # `↑(n - 1)` and `↑n - 1` can be two numbers, and look the same once the arrows are gone.
    signs = _signs(tree, False, set())
    if any((sign, True) in signs and (sign, False) in signs for sign in "-/%"):
        raise Unread("a sign inside a cast and outside one")
    return tree


# --- names ----------------------------------------------------------------------------------------

def _symbol(name: str) -> str:
    """One variable in LaTeX."""
    if m := re.fullmatch(r"([A-Za-z]'+)_(\d+)", name):  # c'_1, Lean's second c'
        return f"{m[1]}_{{{m[2]}}}"
    primes = name[len(name.rstrip("'")):]
    bare = name.rstrip("'")
    m = re.fullmatch(r"(.+?)_?([" + _LOWS + r"]+|(?<=_)\d+|(?<=^.)\d+)?", bare)
    stem, low = m[1], (m[2] or "").translate(_LOW)
    if len(stem) == 1:
        if stem in _LETTER:
            said = _LETTER[stem]
        elif stem in SETS:
            said = SETS[stem]
        elif stem.isascii():
            said = r"\_" if stem == "_" else stem
        else:
            known, plain = unicodedata.name(stem, ""), unicodedata.normalize("NFKC", stem)
            if len(plain) != 1 or not plain.isascii():
                raise Unread(stem)
            if "SCRIPT" in known and plain.isupper():
                said = rf"\mathcal{{{plain}}}"
            elif "DOUBLE-STRUCK" in known and (plain.isupper() or plain == "k"):
                said = r"\Bbbk" if plain == "k" else rf"\mathbb{{{plain}}}"
            elif "FRAKTUR" in known:
                said = rf"\mathfrak{{{plain}}}"
            else:
                raise Unread(stem)
        return said + (f"_{{{low}}}" if low else "") + primes
    if not re.fullmatch(r"[A-Za-z0-9_]+", stem):
        raise Unread(stem)
    return r"\mathit{" + stem.replace("_", r"\_") + "}" + (f"_{{{low}}}" if low else "") + primes


def _constant(name: str) -> str:
    """A name from a library, as the name of a function."""
    bare = "".join(_LETTER[c] + " " if c in _LETTER else c for c in name.translate(_LOW))
    if not re.fullmatch(r"(?:[A-Za-z0-9_.']|\\[A-Za-z]+ )+", bare):
        raise Unread(name)
    return r"\operatorname{" + bare.replace("_", r"\_") + "}"


_AS_SIGN = {"True": r"\text{true}", "False": r"\text{false}", "Real.pi": r"\pi", "Set.univ": "", "id": r"\mathrm{id}"}
_FUNCTIONS = {f: "\\" + f.split(".")[-1] for f in ("Real.sin", "Real.cos", "Real.tan", "Real.log", "Real.exp", "Real.sinh",
              "Real.cosh", "Complex.sin", "Complex.cos", "Complex.exp", "Complex.log")}
_FUNCTIONS["Complex.log"] = r"\operatorname{Log}"
_HALF_LINES = {"Ioi": r"({0}, \infty)", "Ici": r"[{0}, \infty)", "Iio": r"(-\infty, {0})", "Iic": r"(-\infty, {0}]"}
_ENDS = {"Icc": (r"\le", r"\le"), "Ico": (r"\le", "<"), "Ioc": ("<", r"\le"), "Ioo": ("<", "<")}
_CLOSED = {"Icc": "[]", "Ico": "[)", "Ioc": "(]"}

_LATEX = {
    "↔": r"\leftrightarrow", "→": r"\to", "∨": r"\lor", "∧": r"\land", "×": r"\times", "⊕": r"\oplus", "≃": r"\simeq",
    "↪": r"\hookrightarrow", "⟶": r"\longrightarrow", "⥤": r"\longrightarrow", "≅": r"\cong", "=": "=", "≠": r"\ne", "<": "<",
    "≤": r"\le", ">": ">", "≥": r"\ge", "∈": r"\in", "∉": r"\notin", "⊆": r"\subseteq", "⊂": r"\subsetneq", "∣": r"\mid",
    "≪": r"\ll", "≈": r"\approx", "∪": r"\cup", "∩": r"\cap", "\\": r"\setminus", "+": "+", "-": "-", "*": r"\cdot",
    "%": r"\bmod", "•": r"\cdot", "∘": r"\circ", "∘ₗ": r"\circ", "∘L": r"\circ", "⊔": r"\sqcup", "⊓": r"\sqcap",
    "×ˢ": r"\times", "⧸": "/", "∆": r"\mathbin{\triangle}", "⬝ᵥ": r"\cdot", "*ᵥ": r"\cdot", "ᵥ*": r"\cdot",
    "::": r"\mathbin{::}", "⊣": r"\dashv", "+ᵥ": "+", "-ᵥ": "-",
}
# Arrows and equivalences that respect a structure: what stands over the sign.
_KINDS = {"→*": (r"\to", r"\text{mult.}"), "→+": (r"\to", r"\text{add.}"), "→+*": (r"\to", r"\text{ring}"),
          "→ₗ": (r"\to", "{0}\\text{{-lin.}}"), "→L": (r"\to", "{0}\\text{{-lin., cont.}}"),
          "→ₐ": (r"\to", "{0}\\text{{-alg.}}"), "→ₚ": (r"\to", "{0}\\text{{-lin., pos.}}"), "→o": (r"\to", r"\text{order}"),
          "→₀": (r"\to", r"\text{fin. supp.}"), "→*₀": (r"\to", r"\text{mult., } 0 \mapsto 0"), "≃*₀": (r"\simeq", r"\text{mult., } 0 \mapsto 0"),
          "≃*": (r"\simeq", r"\text{mult.}"), "≃+": (r"\simeq", r"\text{add.}"), "≃+*": (r"\simeq", r"\text{ring}"),
          "≃ₜ": (r"\simeq", r"\text{top.}"), "≃ₗ": (r"\simeq", "{0}\\text{{-lin.}}"), "≃ₐ": (r"\simeq", "{0}\\text{{-alg.}}"),
          "≃o": (r"\simeq", r"\text{order}"), "≃ᵢ": (r"\simeq", r"\text{isom.}"), "↪o": (r"\hookrightarrow", r"\text{order}"),
          "↪g": (r"\hookrightarrow", r"\text{graph}")}
_EVERY = 0  # what a place asks for that takes anything
_ONE = 1024  # what a place asks for that takes only one closed thing


class Writer:
    """Writes trees in LaTeX. `local`: the names of the variables and facts around the formula;
    any other name is one of a library. No two names may come out alike. `facts`: those of the
    names that stand for a proof of a fact. A reader is not told these names, and a formula has them
    only where Lean wants a proof: they are written as Lean writes a proof it leaves out, ⋯."""

    def __init__(self, local: set[str], facts: set[str] = frozenset()):
        self.local, self.facts, self.bound, self.said = set(local), facts, [], {}

    # --- names

    def symbol(self, name: str) -> str:
        said = _symbol(name)
        if self.said.setdefault(said, name) != name:
            raise Unread(f"{name} and {self.said[said]} look alike")
        return said

    def known(self, name: str) -> bool:
        return name in self.local or any(name in names for names in self.bound)

    def split(self, name: str) -> tuple[str, list[str]]:
        """A dotted name: the variable it begins with, if it does, and the rest."""
        first, *rest = name.split(".")
        return (first, rest) if rest and self.known(first) else ("", [name])

    def name(self, name: str) -> str:
        first, rest = self.split(name)
        if first:
            said, tree = "", ("name", first)
            for field in rest:
                tree = ("dot", tree, field)
            return self.write(tree)
        if name in self.facts and not any(name in names for names in self.bound):
            return r"\cdots"
        if self.known(name):
            return self.symbol(name)
        if name in SETS:
            return SETS[name]
        if name in _AS_SIGN and _AS_SIGN[name]:
            return _AS_SIGN[name]
        if name in ("π", "∠", "∡"):
            return {"π": r"\pi", "∠": r"\angle", "∡": r"\measuredangle"}[name]
        if name in ("Prop", "Type", "Sort"):
            raise Unread(name)
        if name.startswith("_"):
            raise Unread(name)
        if "." not in name and len(name.rstrip("'" + _LOWS)) == 1:
            return self.symbol(name)
        return _constant(name)

    # --- the whole

    def write(self, tree: tuple, needs: int = _EVERY) -> str:
        """`needs`: how closely the place binds that this is written in."""
        said, binds = getattr(self, "_" + tree[0])(*tree[1:])
        return said if binds >= needs else rf"({said})"

    def _name(self, name):
        said = self.name(name)
        return said, 1023 if "." in name and self.split(name)[0] else 90 if r" \cup " in said else _ONE

    def _number(self, n):
        return n, _ONE

    def _dots(self):
        return r"\cdots", _ONE

    def _round(self, x):
        # Lean's own bracket: `write` puts it back wherever the place needs it.
        said, binds = getattr(self, "_" + x[0])(*x[1:])
        return said, binds

    def _cast(self, sign, x):
        return getattr(self, "_" + x[0])(*x[1:])

    def _sign(self, sign):
        return {"∅": r"\emptyset", "⊤": r"\top", "⊥": r"\bot", "∞": r"\infty", "𝟙": r"\mathrm{id}", "𝟭": r"\mathrm{id}"}[sign], _ONE

    def _bare(self, x):
        while x[0] in ("round", "cast"):
            x = x[-1]
        return x

    def _app(self, f, args):
        head = self._bare(f)
        if head[0] == "name" and not self.known(head[1]):
            short = head[1].split(".")[-1]
            space = head[1].rpartition(".")[0] in ("", "Set", "Finset")
            if space and short in _HALF_LINES and len(args) == 1:
                return _HALF_LINES[short].format(self.write(args[0])), _ONE
            if space and short in _CLOSED and len(args) == 2:
                left, right = _CLOSED[short]
                return f"{left}{self.write(args[0])}, {self.write(args[1])}{right}", _ONE
            if space and short == "Ioo" and len(args) == 2:
                return rf"\{{t \mid {self.write(args[0], 51)} < t < {self.write(args[1], 51)}\}}" \
                    if not self.known("t") else self._plain(head, args), _ONE
            if head[1] == "Fin" and len(args) == 1:
                return self._first(args[0]), _ONE
            if head[1] in ("Fintype.card", "Nat.card") and len(args) == 1:
                return f"|{self.write(args[0])}|", _ONE
            if head[1] in _FUNCTIONS and len(args) == 1:
                return f"{_FUNCTIONS[head[1]]}({self.write(args[0])})", 1023
            if head[1] == "Real.sqrt" and len(args) == 1:
                return rf"\sqrt{{{self.write(args[0])}}}", _ONE
        if head == ("sign", "𝟙") and len(args) == 1 or head == ("sign", "𝟭") and len(args) == 1:
            return rf"\mathrm{{id}}_{{{self.write(args[0])}}}", _ONE
        if head[0] == "name" and self.split(head[1])[0] and not head[1].split(".")[-1].isdigit():
            # `s.f a b`, f of s, a and b: Lean writes the first of what f is applied to in front.
            first, rest = self.split(head[1])
            inner = ("name", first)
            for field in rest[:-1]:
                inner = ("dot", inner, field)
            return f"{_constant(rest[-1])}({', '.join(self.write(x) for x in [inner, *args])})", 1023
        if head[0] == "dot" and not head[2].isdigit():
            return f"{_constant(head[2])}({', '.join(self.write(x) for x in [head[1], *args])})", 1023
        return self._plain(f, args), 1023

    def _plain(self, f, args):
        return f"{self.write(f, 1023)}({', '.join(self.write(x) for x in args)})"

    def _first(self, n):
        n = self._bare(n)
        if n[0] == "number":
            count = int(n[1])
            if not 1 <= count <= 4:
                return rf"\{{0, \ldots, {count - 1}\}}" if count else r"\operatorname{Fin}(0)"
            return r"\{" + ", ".join(map(str, range(count))) + r"\}"
        if n[0] == "name":
            return rf"\{{0, \ldots, {self.write(n)} - 1\}}"
        if n[:3] == ("in", "+", None) and n[4] == ("number", "1"):
            return rf"\{{0, \ldots, {self.write(n[3], 65)}\}}"
        return rf"\operatorname{{Fin}}({self.write(n)})"

    def _dot(self, x, field):
        if field.isdigit():
            return f"{self.write(x, 1023)}.{field}", 1023
        if self.known(field):
            raise Unread("a part with the name of a variable")  # (sq i i).p beside a morphism p
        return f"{_constant(field)}({self.write(x)})", 1023

    # --- signs between two things

    def _in(self, sign, parameter, a, b):
        own, left, right = INFIX[sign]
        # What follows an open end, `(∑ x, f x) + 1` or `(∀ x, p) → q`, keeps its bracket: their
        # reach is what Lean's rules decide and a reader cannot see.
        if sign in ("≫", "≪≫", "⋙"):  # first a, then b: written b ∘ a, with a bracket where Lean has one
            return rf"{self.write(b, right)} \circ {self.write(a, _ONE if self._open(a, own) else left)}", own
        one = self.write(a, _ONE if self._open(a, own) else left)
        two = self.write(b, right)
        if one == two and a != b and (sign in RELATIONS or sign in ("↔", "→")):
            raise Unread("two sides that look alike")  # `↑(a + b) = ↑a + ↑b`
        other = self._bare(b)
        if other[0] == "in" and other[1] != sign and INFIX[other[1]][0] == own and not two.startswith("("):
            two = f"({two})"  # R → (G →₀ A): Lean's rule for two different arrows is not one a reader has
        if self._bare(b)[0] == "neg" and own >= 65:
            two = f"({self.write(b)})"
        if sign == "^":
            return f"{self.write(a, _ONE if self._bare(a)[0] != 'app' else 1023)}^{{{self.write(b)}}}", 80
        if sign == "/":
            return rf"\frac{{{self.write(a)}}}{{{self.write(b)}}}", 74
        if sign == "''":
            return f"{self.write(a, _ONE)}({self.write(b)})", 1023
        if sign == "⁻¹'":
            return f"{self.write(a, _ONE)}^{{-1}}({self.write(b)})", 1023
        if sign in ("•", "*ᵥ") and self._bare(b)[:2] in (("in", "•"), ("in", "*ᵥ"), ("in", "*")):
            two = f"({self.write(b)})"  # a • (b • c), which is not the product a b applied to c by its look
        if sign in ("*", "•", "/") and self._bare(a)[0] == "neg":
            one = self.write(a)
        if sign == "%":
            return rf"{self.write(a, 71)} \bmod {two}", 60
        if sign == "≡":
            return rf"{one} \equiv {two} \pmod{{{self.write(parameter)}}}", own
        if sign == "∙":
            return rf"\operatorname{{span}}_{{{one}}}(\{{{self.write(b)}\}})", _ONE
        if sign in ("∈", "∉") and (place := self._between(b)):
            two = place
        if sign in ("⊗", "⊗ₜ"):
            return rf"{one} \otimes" + (f"_{{{self.write(parameter)}}}" if parameter else "") + f" {two}", own
        if sign in ("=ᶠ", "=ᵐ", "≤ᶠ", "≤ᵐ"):
            words = r"\text{ almost everywhere for }" if sign[1] == "ᵐ" else r"\text{ eventually along }"
            return rf"{one} {'=' if sign[0] == '=' else chr(92) + 'le'} {two}{words}{self.write(parameter, 1023)}", 45
        if sign in _KINDS:
            arrow, over = _KINDS[sign]
            over = over.format(self.write(parameter)) if parameter else over
            return rf"{one} \overset{{{over}}}{{{arrow}}} {two}", own
        return f"{one} {_LATEX[sign]} {two}", own

    def _between(self, b):
        b = self._bare(b)
        if b[0] == "app" and b[1][0] == "name" and b[1][1] in ("Ioo", "Set.Ioo", "Finset.Ioo") and len(b[2]) == 2 \
                and not self.known(b[1][1]):
            return f"({self.write(b[2][0])}, {self.write(b[2][1])})"
        return ""

    def _open(self, x, before: int):
        """Whether it has an open end, `∀ x, p` or a sum that ends in one, which a sign that binds
        like `before` would be read into. (Not `=` after `∑ x, f x`: no one reads that so.)"""
        x = self._bare(x)
        if x[0] in ("big", "int"):
            return before >= 60
        if x[0] in ("lambda", "all", "some", "only", "∀ᵐ", "∀ᶠ", "∃ᶠ", "if", "pi"):
            return True
        if x[0] == "in" and x[1] not in ("/", "^", "''", "⁻¹'"):
            return self._open(x[4], before)
        return x[0] in ("not", "neg") and self._open(x[1], before)

    def _not(self, x):
        inner = self._bare(x)
        if inner[0] == "in" and inner[1] in ("=", "∈"):
            return self._in("≠" if inner[1] == "=" else "∉", None, inner[3], inner[4])
        return rf"\neg {self.write(x, 1023)}", 40

    def _neg(self, x):
        return f"-{self.write(x, 75)}", 75

    def _root(self, x):
        return rf"\sqrt{{{self.write(x)}}}", _ONE

    # --- things that bind variables

    def _enter(self, binders):
        names = [n for b in binders for n in b[0]]
        if len(set(names)) != len(names):
            raise Unread("one name for two variables")
        self.bound.append({n for n in names if n != "_"})

    def _leave(self):
        self.bound.pop()

    def member(self, names: list[str], how: str, kind: tuple | None) -> str:
        """`x y : T` or `x ∈ s` of a binder."""
        said = ", ".join(self.symbol(n) for n in names)
        if kind is None:
            return said
        bare = self._bare(kind)
        if how == ":":
            if self.states(bare):
                raise Unread("a fact as a variable")
            if bare[0] == "in":  # f : A → B
                return f"{said} : {self.write(kind)}"
            closed = bare[0] == "name" or bare[0] == "app" and bare[1] == ("name", "Fin")
            return f"{said} \\in {self.write(kind)}" if closed else f"{said} : {self.write(kind)}"
        if how in ("∈", "∉") and (place := self._between(kind)):
            return f"{said} {_LATEX[how]} {place}"
        return f"{said} {_LATEX[how]} {self.write(kind, 51)}"

    def states(self, tree) -> bool:
        """Whether this is, by its form, a statement and not a set of things."""
        tree = self._bare(tree)
        if tree[0] in ("all", "some", "only", "not", "∀ᵐ", "∀ᶠ", "∃ᶠ"):
            return True
        if tree[0] == "in":
            return tree[1] in RELATIONS or tree[1] in ("∧", "∨", "↔") or tree[1] == "→" and self.states(tree[4])
        return False

    def _quantified(self, sign, binders, body):
        said, assumed = [], []
        self._enter(binders)
        for names, how, kind in binders:
            if how == ":" and self.states(kind):
                # ∀ (h : a < b), p: a condition, as long as p does not speak of h itself.
                if any(_mentions(body, n) for n in names) or sign != r"\forall":
                    raise Unread("a fact that is spoken of")
                assumed.append(self.write(kind, 26))
                continue
            if assumed:
                raise Unread("a variable after a condition")
            said.append(self.member(names, how, kind))
        text = self.write(body, 25 if assumed else _EVERY)
        self._leave()
        text = r" \to ".join([*assumed, text])
        return (rf"{sign} {', '.join(said)},\ {text}" if said else text), 25 if assumed and not said else 1

    def _all(self, binders, body, over=None):
        return self._quantified(r"\forall", binders, body)

    def _some(self, binders, body, over=None):
        return self._quantified(r"\exists", binders, body)

    def _only(self, binders, body, over=None):
        return self._quantified(r"\exists!", binders, body)

    def _filtered(self, words, binders, body, over):
        self_over = self.write(over)
        self._enter(binders)
        said = ", ".join(self.member(*b) for b in binders)
        text = self.write(body)
        self._leave()
        return rf"\text{{{words[0]} }}{said}\text{{ {words[1]} }}{self_over},\ {text}", 1

    def _lambda(self, binders, body):
        self._enter(binders)
        # What Lean calls `fun x y => e` takes x and y one after the other.
        said = [self.symbol(n) if n != "_" else r"\_" for b in binders for n in b[0]]
        text = self.write(body)
        self._leave()
        return (f"{said[0]}" if len(said) == 1 else f"({', '.join(said)})") + rf" \mapsto {text}", 1

    def _big(self, sign, binders, condition, body):
        self._enter(binders)
        under = []
        for names, how, kind in binders:
            bare = self._bare(kind) if kind else None
            if how == "∈" and bare[0] == "app" and bare[1][0] == "name" and not self.known(bare[1][1]):
                short = bare[1][1].split(".")[-1]
                x = self.symbol(names[0])
                if short in _ENDS and len(bare[2]) == 2:
                    left, right = _ENDS[short]
                    under.append(f"{self.write(bare[2][0], 51)} {left} {x} {right} {self.write(bare[2][1], 51)}")
                    continue
                if bare[1][1] in ("range", "Finset.range") and len(bare[2]) == 1:
                    under.append(f"{x} < {self.write(bare[2][0], 51)}")
                    continue
            under.append(self.member(names, how, kind))
        if condition is not None:
            under.append(self.write(condition))
        inner = self.write(body, 70)
        self._leave()
        said = {"∑": r"\sum", "∏": r"\prod", "⋃": r"\bigcup", "⋂": r"\bigcap", "⨆": r"\sup", "⨅": r"\inf"}[sign]
        return said + "_{" + r",\ ".join(under) + "} " + inner, _BIG[sign]

    def _pi(self, binders, body):
        if self.states(binders[0][2]) or self.states(body):
            raise Unread("a family over the proofs of a fact")
        self._enter(binders)
        text = rf"\prod_{{{self.member(*binders[0])}}} {self.write(body, 70)}"
        self._leave()
        return text, 67

    def _int(self, lower, binders, place, body, measure):
        around = ""
        if place and place[0] == "from":
            around = f"_{{{self.write(place[1])}}}^{{{self.write(place[2])}}}"
        elif place:
            around = f"_{{{self.write(place[1])}}}"
        over = self.write(measure, 1023) if measure else ""
        if len(binders) != 1 or len(binders[0][0]) != 1:
            raise Unread("∫")
        names, how, kind = binders[0]
        if kind is not None and not around and how == ":":
            around = f"_{{{self.write(kind)}}}"
        elif kind is not None and how != ":":
            raise Unread("∫")
        self._enter(binders)
        x, inner = self.symbol(names[0]), self.write(body, 70)
        self._leave()
        return rf"\int{around} {inner} \, " + (rf"d{over}({x})" if over else f"d{x}"), 60

    def _such(self, binder, body):
        names, how, kind = binder
        if len(names) != 1:
            raise Unread("{")
        self._enter([binder])
        said = rf"\{{{self.member(names, how, kind)} \mid {self.write(body)}\}}"
        self._leave()
        return said, _ONE

    # --- brackets

    def _several(self, inside):
        return ", ".join(self.write(x) for x in inside)

    def _tuple(self, inside):
        return f"({self._several(inside)})", _ONE

    def _list(self, inside):
        return rf"\{{{self._several(inside)}\}}", _ONE

    def _angle(self, inside):
        return rf"\langle {self._several(inside)} \rangle", _ONE

    _inner = _angle

    def _bracket(self, inside):
        return f"[{self._several(inside)}]", _ONE

    def _class(self, x):
        return f"[{self.write(x)}]", _ONE

    def _norm(self, x, low):
        return rf"\|{self.write(x)}\|", _ONE

    def _abs(self, x):
        return f"|{self.write(x)}|", _ONE

    def _size(self, x):
        return f"|{self.write(x)}|", _ONE

    def _floor(self, x, low):
        return rf"\lfloor {self.write(x)} \rfloor", _ONE

    def _ceil(self, x, low):
        return rf"\lceil {self.write(x)} \rceil", _ONE

    def _post(self, sign, x):
        up = {"⁻¹": "-1", "ᶜ": "c", "ˣ": r"\times", "ᵒᵖ": r"\mathrm{op}", "ᵐᵒᵖ": r"\mathrm{op}", "ᵀ": r"\top", "ᴴ": "*", "ᗮ": r"\perp"}
        if sign == "!":
            return f"{self.write(x, _ONE)}!", 1023
        return f"{self.write(x, _ONE)}^{{{up[sign]}}}", 1023

    def _times(self, f, n):
        return rf"{self.write(f, _ONE)}^{{\circ {self.write(n, 80)}}}", 1023

    def _index(self, x, inside):
        if x == ("name", "𝓝") and not self.known("𝓝"):  # the neighbourhoods within a set
            return rf"\mathcal{{N}}_{{{self.write(inside)}}}", _ONE
        if inside == ("name", "X") and self.known("X"):
            raise Unread("R[X] beside an X of the proof's own")  # Lean means polynomials, whatever X is
        return f"{self.write(x)}[{self.write(inside)}]", _ONE

    def _side(self, sign):
        return rf"\mathcal{{N}}_{{{_LATEX[sign]}}}", _ONE

    def _maps(self, source, target):
        return f"C({self.write(source)}, {self.write(target)})", _ONE

    def _series(self, x, inside):
        if inside == ("name", "X") and self.known("X"):
            raise Unread("R[[X]] beside an X of the proof's own")
        return f"{self.write(x, _ONE)}[[{self.write(inside)}]]", _ONE

    def _if(self, condition, first, second):
        return rf"\begin{{cases}} {self.write(first)} & \text{{if }} {self.write(condition)} \\ {self.write(second)} & \text{{otherwise}} \end{{cases}}", _ONE


for _sign, _said in (("∀ᵐ", ("for almost every", "with respect to")), ("∀ᶠ", ("eventually for", "along")),
                     ("∃ᶠ", ("frequently for", "along"))):
    setattr(Writer, "_" + _sign, lambda self, binders, body, over, said=_said: self._filtered(said, binders, body, over))


def _signs(tree, carried: bool, found: set) -> set:
    """Each "-", "/" and "%" of a formula, with whether it stands under an arrow ↑: there it may
    round, or stop at 0, where outside it does not."""
    if isinstance(tree, tuple) and tree[:1] == ("cast",):
        carried = carried or tree[1] == "↑"
    elif isinstance(tree, tuple) and tree[:1] == ("in",) and tree[1] in ("-", "/", "%"):
        found.add((tree[1], carried))
    if isinstance(tree, (tuple, list)):
        for part in tree:
            _signs(part, carried, found)
    return found


def _mentions(tree, name: str) -> bool:
    if isinstance(tree, tuple) and tree[:1] == ("name",):
        return tree[1].split(".")[0] == name
    return isinstance(tree, (tuple, list)) and any(_mentions(t, name) for t in tree)
