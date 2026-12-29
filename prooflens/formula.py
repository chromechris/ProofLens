"""Lean's formulas in ordinary notation, by fixed code: a small reader of what Lean prints.

It reads a formula with Lean's own rules for what binds what, and writes the same tree in
LaTeX, with a bracket wherever Lean's reading needs one. It knows a limited set of signs. A
formula with anything else in it is not guessed at: `Unread` is raised, and whoever asked
shows Lean's own text instead. No model is involved."""
from __future__ import annotations

import re
import unicodedata

from . import words
from .compose import _GREEK

_LETTER = {letter: "\\" + name for name, letter in _GREEK.items() if not name.startswith("var")}
_LETTER.update({"ε": r"\varepsilon", "φ": r"\varphi", "ϕ": r"\phi", "ϖ": r"\varpi", "ℓ": r"\ell"})
_LETTER["ο"] = "o"
SETS = {"ℕ": r"\mathbb{N}", "ℤ": r"\mathbb{Z}", "ℚ": r"\mathbb{Q}", "ℝ": r"\mathbb{R}", "ℂ": r"\mathbb{C}",
        "Nat": r"\mathbb{N}", "Int": r"\mathbb{Z}", "Real": r"\mathbb{R}", "ℝ≥0": r"\mathbb{R}_{\ge 0}",
        "ℝ≥0∞": r"[0, \infty]", "ENNReal": r"[0, \infty]", "NNReal": r"\mathbb{R}_{\ge 0}", "ℕ∞": r"\mathbb{N} \cup \{\infty\}",
        "EReal": r"[-\infty, \infty]", "ℕ+": r"\mathbb{N}_{>0}", "ℚ≥0": r"\mathbb{Q}_{\ge 0}", "NNRat": r"\mathbb{Q}_{\ge 0}",
        "ℵ₀": r"\aleph_0"}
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
![ !![ ; ∑' ∏' ⋃₀ ⋂₀ ⅟ ⁺ ⁻ ᵒᵈ ⟮ ⟯ 𝟙_ →ₛₗ →SL ≃L ≃SL ≃ₗᵢ →ₗᵢ ≃ₛₗ →ᵃ ≃ᵃ →A →ᴬ →ₗ⁅ →ᵇ →g ≃g ≃ᵐ ≃*o →*o →+*o →ₙ* →ₙ+* →ₙₐ →⋆ₐ
≃⋆ₐ ≌ ⋖ ~ =O =o =Θ ++ ▷ ◁ ⊗ₘ ⊗ₖ ∘ₘ ∘ₖ ∘ₛₗ ∘SL ≪≫ₗ /ₘ %ₘ ⟂ₘ ⊞ ⇨ ⁻¹ᵁ
""".split(), key=len, reverse=True)
_WORDS = {"fun", "if", "then", "else", "in", "with", "on"}
_REFUSED = {"match", "let", "have", "do", "show", "by", "from", "λ", "Π", "Σ", "end", "suffices", "return"}


def _tokens(text: str) -> list[tuple[str, str, bool]]:
    """(kind, text, whether a space stands before it)."""
    text = re.sub(r"(?<=[\w'])\.\{[^{}]*\}", "", text)  # Category.{v, u}: the universes, which say nothing here
    out, at, space = [], 0, False
    while at < len(text):
        if text[at] == " ":
            at, space = at + 1, True
            continue
        special = next((s for s in ("ℝ≥0∞", "ℝ≥0", "ℚ≥0", "ℕ∞", "ℕ+", "ℵ₀", "λ_") if text.startswith(s, at)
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
    **{s: _N(25) for s in ("≃", "≃*", "≃+", "≃+*", "≃ₜ", "≃o", "≃ᵢ", "↪", "↪o")},
    **{s: _R(25) for s in ("→*", "→+", "→+*", "→ₗ", "→L", "→ₐ", "→ₚ", "→o", "→₀", "→*₀")},
    "≃*₀": _N(25), "⊣": _N(15), "⟶": _R(10), "⥤": _R(26), "≅": _N(10),
    **{s: _N(50) for s in ("=", "≠", "<", "≤", ">", "≥", "∈", "∉", "⊆", "⊂", "∣", "≪", "≈", "≡", "=ᶠ", "=ᵐ", "≤ᶠ", "≤ᵐ")},
    "∪": _L(65), "+": _L(65), "-": _L(65), "⊔": _L(68), "⊓": _L(69), "∩": _L(70), "\\": _N(70),
    "*": _L(70), "/": _L(70), "%": _L(70), "•": _R(73), "^": _R(80), "∘": _R(90), "∘ₗ": _R(80), "∘L": _R(80),
    "≫": _R(80), "≪≫": _R(80), "⋙": _R(80), "+ᵥ": _R(65), "-ᵥ": _L(65), "''": _R(80), "⁻¹'": _R(80), "×ˢ": _R(82), "⊗": _L(100), "⊗ₜ": _L(100),
    # Shown with no word on what may stand left and right of them.
    **{s: (50, 51, 0) for s in ("≃ₗ", "≃ₐ", "≃L", "≃SL", "≃ₛₗ")}, "↪g": _L(50), "→g": _L(50), "≃g": _L(50),
    **{s: _R(25) for s in ("→ₛₗ", "→SL", "→ₗᵢ", "→ᵃ", "→A", "→ᴬ", "→ₗ⁅", "→ᵇ", "→*o", "→ₙ*", "→ₙ+*", "→ₙₐ", "→⋆ₐ")},
    **{s: _N(25) for s in ("≃ₗᵢ", "≃ᵃ", "≃ᵐ", "≃*o", "≃⋆ₐ", "→+*o")},
    "≌": _N(10), "⋖": _N(50), "~": _N(50), "=O": (100, 100, 100), "=o": (100, 100, 100), "=Θ": (100, 100, 100), "++": _L(65),
    # ⊗ₘ binds like 70 between morphisms and like 100 between measures: read only where both say the same.
    "▷": _L(81), "◁": _R(81), "⊗ₘ": (70, 101, 101), "⊗ₖ": _L(100), "∘ₘ": (100, 101, 100), "∘ₖ": _L(100), "∘ₛₗ": _R(90), "∘SL": _R(90),
    "≪≫ₗ": _L(80), "/ₘ": _L(70), "%ₘ": _L(70), "⟂ₘ": _L(60), "⊞": (20, 21, 21), "⇨": _R(60), "⁻¹ᵁ": (90, 91, 90), "on": _L(2),
    "⧸": (35, 35, 34), "∆": _L(100), "⬝ᵥ": _L(72), "*ᵥ": _R(73), "ᵥ*": _L(73), "::": _R(67), "∙": (70, 70, 70),
}
_PRODUCTS = {"*", "•", "*ᵥ", "ᵥ*", "⬝ᵥ"}
_TIGHT = {"⊗", "⊗ₜ", "⊗ₘ", "⊗ₖ", "∘", "∘ₗ", "∘L", "∘ₘ", "∘ₖ", "∘ₛₗ", "∘SL", "∆", "×ˢ"}
RELATIONS = {s for s, p in INFIX.items() if p == _N(50)}
_PARAMETER = {"⊗", "⊗ₜ", "→ₗ", "→L", "→ₐ", "→ₚ", "≃ₗ", "≃ₐ", "=ᶠ", "=ᵐ", "≤ᶠ", "≤ᵐ", "→ₛₗ", "→SL", "≃L", "≃SL", "≃ₗᵢ", "→ₗᵢ", "≃ₛₗ", "→ᵃ",
              "≃ᵃ", "→A", "→ᴬ", "→ₙₐ", "→⋆ₐ", "≃⋆ₐ", "=O", "=o", "=Θ", "~"}
_OF_CATEGORIES = {"≫", "≪≫", "⋙", "⟶", "≅", "▷", "◁", "𝟙_", "𝟙", "α_", "β_", "λ_", "ρ_"}
_STATES = RELATIONS | {"=O", "=o", "=Θ", "⟂ₘ"}  # signs that make a statement of two things
_BIG = {"∑": 67, "∏": 67, "∑'": 67, "∏'": 67, "⋃": 60, "⋂": 60, "⨆": 60, "⨅": 60}
_POSTFIX = {"⁻¹", "ᶜ", "ˣ", "ᵒᵖ", "ᵐᵒᵖ", "ᵀ", "ᴴ", "ᗮ", "!", "⁺", "⁻", "ᵒᵈ"}
_GLUED = {"C", "𝓢", "SL", "GL", "PSL", "PGL", "s", "Gal"}  # written with their bracket: SL(2, ℤ)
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
            own, on_left, on_right = self.level(sign)
            if own < least:
                return left
            if binds < on_left:
                raise Unread(f"{sign} after something that binds less")
            # Lean prints a space on both sides of these. Without one the sign is the beginning of
            # another notation, of which Mathlib has hundreds: `T% s`, `f ∣_ U`, `M →A[R] N`.
            if not self.spaced():
                raise Unread(f"{sign} without a space")
            self.at += 1
            if not self.spaced() and not (sign in _PARAMETER and self.peek() == "[") and sign != "→ₗ⁅":
                raise Unread(f"{sign} without a space")
            parameter = None
            if sign in _PARAMETER:
                if self.peek() == "[":
                    self.take("[")
                    parameter = self.formula()
                    self.take("]")
                elif sign not in ("⊗", "~"):
                    raise Unread(sign)
            elif sign == "→ₗ⁅":  # L →ₗ⁅R⁆ L', and M →ₗ⁅R,L⁆ N
                parameter = self.formula()
                if self.has(","):
                    parameter = ("tuple", [parameter, self.formula()])
                self.take("⁆")
            right = self.formula(on_right)
            if (own, on_right) == (70, 101) and self.peek() == sign and self.peek(1) != "[":
                rest = [right]  # X ⊗ Y ⊗ Z, written as Lean has it and without a bracket
                while self.peek() == sign and self.peek(1) != "[" and self.spaced():
                    self.at += 1
                    if not self.spaced():
                        raise Unread(f"{sign} without a space")
                    rest.append(self.formula(on_right))
                right = rest.pop()
                while rest:
                    right = ("in", sign, None, rest.pop(), right)
            if sign == "≡":
                self.take("[")
                if self.kind() != "name" or self.next() not in ("MOD", "ZMOD"):
                    raise Unread("≡")
                parameter = self.formula()
                self.take("]")
            left, binds = ("in", sign, parameter, left, right), own

    def level(self, sign: str) -> tuple:
        """How a sign binds. ⊗ and ⊗ₘ between things of a category bind like 70 and to the right, between
        modules and measures like 100: where nothing tells which, only what both rules read alike is read."""
        if sign not in ("⊗", "⊗ₘ") or self.peek(1) == "[":
            return INFIX[sign]
        return (70, 71, 70) if any(t[1] in _OF_CATEGORIES for t in self.tokens) else (70, 101, 101)

    def family(self) -> tuple | None:
        """`(i : ι) → M i`, what depends on an element: read as such, or None."""
        start, closing = self.at, {"(": ")", "{": "}", "⦃": "⦄", "[": "]"}.get(self.peek())
        if closing == "]" and self.peek(1) != "]":
            found = self.assumed()
            if self.has("→"):
                return ("pi", [found], self.formula())
        elif closing and self.kind(1) == "name":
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

    def assumed(self) -> tuple:
        """`[Fintype α]`, `[inst : Fintype α]`: a structure or a condition that is assumed, as a binder."""
        self.take("[")
        names = []
        if self.kind() == "name" and self.peek(1) == ":":
            names = [self.next()]
            self.take(":")
        kind = self.formula()
        self.take("]")
        return (names, "[]", kind)

    def pairs(self) -> tuple | None:
        """`(i : ι) × M i`, an element with something that depends on it."""
        start = self.at
        if self.peek() == "(" and self.kind(1) == "name" and self.peek(2) == ":":
            self.at += 1
            names = [self.simple()]
            self.take(":")
            kind = self.formula()
            if self.has(")") and self.spaced() and self.has("×") and self.spaced():
                return ("sigma", [(names, ":", kind)], self.formula(35))
        self.at = start
        return None

    def prefixed(self) -> tuple[tuple, int]:
        if found := self.family():
            return found, 25
        if found := self.pairs():
            return found, 35
        sign = self.peek()
        if sign in ("∀", "∃", "∃!", "∀ᵐ", "∀ᶠ", "∃ᶠ"):
            self.at += 1
            binders = self.binders()
            over = None
            if sign == "∀ᵐ" and self.peek() == "∂":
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
            name = ""
            if self.kind() == "name" and self.peek(1) == ":":  # if h : a < b then ... : h is the proof
                name = self.simple()
                self.take(":")
            condition = self.formula()
            self.take("then")
            first = self.formula()
            self.take("else")
            return ("if", condition, first, self.formula(), name), _TOP
        if sign == "¬":
            self.at += 1
            return ("not", self.formula(40)), 1024
        if sign == "-":
            self.at += 1
            return ("neg", self.formula(75)), 75
        if sign == "√":
            self.at += 1
            return ("root", self.atom()), _ATOM
        if sign in ("⋃₀", "⋂₀"):
            self.at += 1
            return ("all of", sign, self.formula(110)), 110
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
            if sign == "[":
                if loose:
                    found.append((loose, "", None))
                    loose = []
                found.append(self.assumed())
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

    _STARTS = {"(", "{", "⟨", "⟪", "⁅", "‖", "⌊", "⌈", "⟦", "↑", "⇑", "↥", "∅", "⊤", "⊥", "∞", "⋯", "#", "𝟙", "𝟭", "𝟙_", "![", "!![", "⅟"}

    def opens(self) -> bool:
        """Whether the `|` here opens |x|: Lean prints a space before that one and none after it."""
        return self.peek() == "|" and self.spaced() and self.at + 1 < len(self.tokens) and not self.tokens[self.at + 1][2]

    def applied(self) -> tuple[tuple, int]:
        head = self.atom()
        args = []
        while True:
            sign = self.peek()
            if sign == "‖" and self._closes_norm and not self.spaced():
                break  # ‖f x‖ ends here; in ‖f ‖x‖‖ the second sign has a space before it
            if self.kind() in ("name", "number") or sign in self._STARTS or self.opens() or sign == "[" and self.peek(1) == "]":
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
        if head[0] in ("dots", "tuple", "angle", "list", "such", "abs") or head[0] == "number" and head[1] not in "01":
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
            elif sign == "(" and not self.spaced() and x[0] == "name" and x[1] in _GLUED:
                self.at += 1  # C(X, Y), the continuous maps from X to Y; SL(2, ℤ); Gal(L/K)
                between = "/" if x[1] == "Gal" else ","
                source = self.formula(71 if between == "/" else 0)
                self.take(between)
                x = ("maps", x[1], source, self.formula())
                self.take(")")
            elif sign == "⟮" and not self.spaced():
                self.at += 1  # K⟮a, b⟯, the field that a and b generate over K
                inside = [self.formula()]
                while self.has(","):
                    inside.append(self.formula())
                self.take("⟯")
                x = ("adjoined", x, inside)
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
        if sign in ("𝟙", "𝟭", "𝟙_"):
            return ("sign", sign)
        if sign == "⅟":
            return ("post", "⁻¹", self.atom())
        if sign in ("![", "!!["):
            rows = [[self.formula()]]
            while self.peek() in (",", ";") if sign == "!![" else self.peek() == ",":
                if self.next() == ";":
                    rows.append([])
                rows[-1].append(self.formula())
            self.take("]")
            if len({len(row) for row in rows}) > 1:
                raise Unread("rows of different lengths")
            return ("matrix", rows) if sign == "!![" else ("row", rows[0])
        if sign == "#":
            if self.peek() == "[":
                raise Unread("#[ ]")  # an array, not a size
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
                field = self.next()[1:]  # ⟪x, y⟫_𝕜: over ℝ and over ℂ it is not the same number
                return ("inner", inside, ("name", field) if field else None)
            return ("inner", inside, None) if sign == "⟪" else ({"⟨": "angle", "⁅": "bracket"}[sign], inside)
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
        if sign == "[" and self.has("]"):
            return ("empty list",)
        raise Unread(sign)

    def braces(self) -> tuple:
        start = self.at
        if fields := self.fields():
            return fields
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


    def fields(self) -> tuple | None:
        """`{ toFun := f, map_one' := ⋯ }`, a structure given by its parts."""
        start, found = self.at, []
        while self.kind() == "name":
            name = self.next()
            if not self.has(":="):
                break
            found.append((name, self.formula()))
            if self.has("}"):
                return ("struct", found)
            if not self.has(","):
                break
        if found:
            raise Unread("{ := }")
        self.at = start
        return None


def read(text: str) -> tuple:
    """The tree of a formula of Lean's. Raises Unread where any of it is not understood."""
    reader = _Reader(text)
    tree = reader.formula()
    if reader.at != len(reader.tokens):
        raise Unread("something is left over: " + reader.tokens[reader.at][1])
    if "{ " in text and "⋯" in text and _depth(tree) > 30:
        raise Unread("a formula so deep that ⋯ can stand for something other than a proof")
    # `↑(n - 1)` and `↑n - 1` can be two numbers, and look the same once the arrows are gone.
    signs = _signs(tree, False, set())
    if any((sign, True) in signs and (sign, False) in signs for sign in "-/%"):
        raise Unread("a sign inside a cast and outside one")
    if "∫⁻" in text and re.search(r"∫(?!⁻)", text):
        raise Unread("two kinds of integral")  # (∫ x, f x ∂μ) = (∫⁻ x, f x ∂μ).toReal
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
    stem = name.rstrip(_LOWS)
    if stem and stem != name and stem[-1] not in "._":  # mapₐ is map with an a below it, not "mapa"
        return f"{_constant(stem)}_{{{name[len(stem):].translate(_LOW)}}}"
    bare = "".join(_LETTER[c] + " " if c in _LETTER else c for c in name.translate(_LOW))
    if not re.fullmatch(r"(?:[A-Za-z0-9_.']|\\[A-Za-z]+ )+", bare):
        raise Unread(name)
    return r"\operatorname{" + bare.replace("_", r"\_") + "}"


_AS_SIGN = {"True": r"\text{true}", "False": r"\text{false}", "Real.pi": r"\pi", "Set.univ": "", "id": r"\mathrm{id}"}
_FUNCTIONS = {f: "\\" + f.split(".")[-1] for f in ("Real.sin", "Real.cos", "Real.tan", "Real.log", "Real.exp", "Real.sinh",
              "Real.cosh", "Complex.sin", "Complex.cos", "Complex.exp", "Complex.log")}
_FUNCTIONS.update({"rexp": r"\exp", "cexp": r"\exp"})
_FUNCTIONS["Complex.log"] = r"\operatorname{Log}"
_FUNCTIONS.update({"Int.fract": r"\operatorname{frac}", "RCLike.re": r"\operatorname{Re}", "RCLike.im": r"\operatorname{Im}",
                   "Nat.gcd": r"\gcd", "Int.gcd": r"\gcd"})
_BEYOND = {"Ioi": ">", "Ici": r"\ge", "Iio": "<", "Iic": r"\le"}
_HALF_LINES = {"Ioi": r"({0}, \infty)", "Ici": r"[{0}, \infty)", "Iio": r"(-\infty, {0})", "Iic": r"(-\infty, {0}]"}
_ENDS = {"Icc": (r"\le", r"\le"), "Ico": (r"\le", "<"), "Ioc": ("<", r"\le"), "Ioo": ("<", "<")}
_CLOSED = {"Icc": "[]", "Ico": "[)", "Ioc": "(]"}

_LATEX = {
    "↔": r"\leftrightarrow", "→": r"\to", "∨": r"\lor", "∧": r"\land", "×": r"\times", "⊕": r"\amalg",
    "↪": r"\hookrightarrow", "⟶": r"\longrightarrow", "≅": r"\cong", "=": "=", "≠": r"\ne", "<": "<",
    "≤": r"\le", ">": ">", "≥": r"\ge", "∈": r"\in", "∉": r"\notin", "⊆": r"\subseteq", "⊂": r"\subsetneq", "∣": r"\mid",
    "≪": r"\ll", "≈": r"\approx", "∪": r"\cup", "∩": r"\cap", "\\": r"\setminus", "+": "+", "-": "-", "*": r"\cdot",
    "%": r"\bmod", "•": r"\cdot", "∘": r"\circ", "∘ₗ": r"\circ", "∘L": r"\circ", "⊔": r"\sqcup", "⊓": r"\sqcap",
    "×ˢ": r"\times", "⧸": "/", "∆": r"\mathbin{\triangle}", "⬝ᵥ": r"\cdot", "*ᵥ": r"\cdot", "ᵥ*": r"\cdot",
    "::": r"\mathbin{::}", "⊣": r"\dashv", "+ᵥ": "+", "-ᵥ": "-",
    "≌": r"\simeq", "⋖": r"\lessdot", "++": r"\mathbin{+\!\!+}", "▷": r"\triangleright", "◁": r"\triangleleft", "⊗ₘ": r"\otimes",
    "⊗ₖ": r"\otimes", "∘ₘ": r"\circ", "∘ₖ": r"\circ", "∘ₛₗ": r"\circ", "∘SL": r"\circ", "%ₘ": r"\bmod", "⟂ₘ": r"\perp", "⊞": r"\oplus", "on": r"\mathbin{\text{on}}",
}
# Arrows and equivalences that respect a structure: what stands over the sign.
_KINDS = {"≃": (r"\simeq", r"\text{bij.}"), "⥤": (r"\longrightarrow", r"\text{functor}"), "→*": (r"\to", r"\text{mult.}"), "→+": (r"\to", r"\text{add.}"), "→+*": (r"\to", r"\text{ring}"),
          "→ₗ": (r"\to", "{0}\\text{{-lin.}}"), "→L": (r"\to", "{0}\\text{{-lin., cont.}}"),
          "→ₐ": (r"\to", "{0}\\text{{-alg.}}"), "→ₚ": (r"\to", "{0}\\text{{-lin., pos.}}"), "→o": (r"\to", r"\text{order}"),
          "→₀": (r"\to", r"\text{fin. supp.}"), "→*₀": (r"\to", r"\text{mult., } 0 \mapsto 0"), "≃*₀": (r"\simeq", r"\text{mult., } 0 \mapsto 0"),
          "≃*": (r"\simeq", r"\text{mult.}"), "≃+": (r"\simeq", r"\text{add.}"), "≃+*": (r"\simeq", r"\text{ring}"),
          "≃ₜ": (r"\simeq", r"\text{top.}"), "≃ₗ": (r"\simeq", "{0}\\text{{-lin.}}"), "≃ₐ": (r"\simeq", "{0}\\text{{-alg.}}"),
          "≃o": (r"\simeq", r"\text{order}"), "≃ᵢ": (r"\simeq", r"\text{isom.}"), "↪o": (r"\hookrightarrow", r"\text{order}"),
          "↪g": (r"\hookrightarrow", r"\text{graph}"), "→g": (r"\to", r"\text{graph}"), "≃g": (r"\simeq", r"\text{graph}"),
          "→ₛₗ": (r"\to", "{0}\\text{{-semilin.}}"), "≃ₛₗ": (r"\simeq", "{0}\\text{{-semilin.}}"),
          "→SL": (r"\to", "{0}\\text{{-semilin., cont.}}"), "≃SL": (r"\simeq", "{0}\\text{{-semilin., top.}}"),
          "≃L": (r"\simeq", "{0}\\text{{-lin., top.}}"), "≃ₗᵢ": (r"\simeq", "{0}\\text{{-lin., isom.}}"),
          "→ₗᵢ": (r"\to", "{0}\\text{{-lin., isom.}}"), "→ᵃ": (r"\to", "{0}\\text{{-affine}}"), "≃ᵃ": (r"\simeq", "{0}\\text{{-affine}}"),
          "→A": (r"\to", "{0}\\text{{-alg., cont.}}"), "→ᴬ": (r"\to", "{0}\\text{{-affine, cont.}}"),
          "→ₗ⁅": (r"\to", "{0}\\text{{-lin., Lie}}"), "→ₙₐ": (r"\to", "{0}\\text{{-alg., non-unital}}"),
          "→⋆ₐ": (r"\to", "{0}\\text{{-alg., star}}"), "≃⋆ₐ": (r"\simeq", "{0}\\text{{-alg., star}}"),
          "→ᵇ": (r"\to", r"\text{cont., bounded}"), "≃ᵐ": (r"\simeq", r"\text{meas.}"), "≃*o": (r"\simeq", r"\text{mult., order}"),
          "→*o": (r"\to", r"\text{mult., order}"), "→+*o": (r"\to", r"\text{ring, order}"), "→ₙ*": (r"\to", r"\text{mult., non-unital}"),
          "→ₙ+*": (r"\to", r"\text{ring, non-unital}")}
_ARROWS = {*_KINDS, "→", "↪", "⟶", "≅", "≌"}
# Signs between which there is no agreed order: s ∪ t ∩ u. Where two of them meet, there is a bracket.
_OF_SETS = {"∪", "∩", "\\", "∆", "×ˢ", "×", "⊕", "⊔", "⊓"}
_ISOMORPHISMS = {"α_": r"\alpha", "β_": r"\beta", "λ_": r"\lambda", "ρ_": r"\rho"}  # of a monoidal category, with their objects
_OF_A_PROOF = {"1", "2", "mp", "mpr"}  # what is a proof again behind the name of a proof
_EVERY = 0  # what a place asks for that takes anything
_ONE = 1024  # what a place asks for that takes only one closed thing


def _is_function(kind: str) -> bool:
    """A type A → B or A →* B as a whole, whose ⁻¹ is taken at each point. (That of A ≃ B is the inverse.)"""
    depth = 0
    for at, ch in enumerate(kind):
        depth += (ch in "([{⟨") - (ch in ")]}⟩")
        if depth == 0 and ch == "→":
            return "≃" not in kind and not re.match(r"→[ₗA]", kind[at:])
    return False


class Writer:
    """Writes trees in LaTeX. `local`: the names of the variables and facts around the formula;
    any other name is one of a library. No two names may come out alike. `facts`: those of the
    names that stand for a proof of a fact. A reader is not told these names, and a formula has them
    only where Lean wants a proof: they are written as Lean writes a proof it leaves out, ⋯."""

    def __init__(self, local: set[str], facts: set[str] = frozenset()):
        self.local, self.facts, self.bound, self.said = set(local), facts, [], {}
        self.types: dict[str, str] = {}  # what Lean says the variables are, "ℝ", "α → ℕ"
        self.lossy = False  # whether two whole numbers can become equal when they are carried over, as in ZMod n
        self.among: set[str] = set()  # the kind of number whose membership is told: x in x ∈ Ioi 0
        self.convolves = False  # whether `*` may be the convolution of arithmetic functions
        self.properties: dict[str, int] = {}  # variables like `p : α → Prop`: of how many things they say something

    # --- names

    def symbol(self, name: str) -> str:
        said = _symbol(name)
        look = re.sub(r"('+)(_\{[^{}]*\})$", r"\2\1", said)  # c'_1 and c₁' are the same to the eye
        if self.said.setdefault(look, name) != name:
            raise Unread(f"{name} and {self.said[look]} look alike")
        return said

    def proves(self, name: str) -> bool:
        """Whether the name stands for a proof where it is written."""
        for names in reversed(self.bound):
            if name in names:
                return names[name][0]
        return name in self.facts

    def known(self, name: str) -> bool:
        return name in self.local or any(name in names for names in self.bound)

    def sorts(self, x) -> set[str]:
        """The kinds of number an expression is made of, "?" for what is not known; none for `0`."""
        x = self._bare(x) if x[0] == "round" else x
        if x[0] == "number":
            return set()
        if x[0] == "name":
            for names in reversed(self.bound):
                if x[1] in names:
                    return {names[x[1]][1] or "?"}
            return {"ℝ"} if x[1] in ("π", "Real.pi") else {self.types.get(x[1], "?").rpartition("→ ")[2]}
        if x[0] == "app":
            return {"ℝ"} if x[1][0] == "name" and x[1][1].startswith("Real.") else self.sorts(x[1]) if x[1][0] == "name" else {"?"}
        if x[0] in ("neg", "root"):
            return self.sorts(x[1])
        if x[0] == "in" and x[1] in ("+", "-", "*", "/", "^"):
            return self.sorts(x[3]) | (self.sorts(x[4]) if x[1] != "^" else set())
        return {"?"}

    def only_carried(self, x) -> bool:
        """Whether nothing but whole numbers carried over into another kind stands here, `↑p + 1`."""
        x = self._bare(x) if x[0] == "round" else x
        if x[0] == "cast":
            return self.sorts(x[2]) <= {"ℕ", "ℤ", "Nat", "Int"}
        return x[0] == "number" or x[0] == "neg" and self.only_carried(x[1]) or \
            x[0] == "in" and x[1] in ("+", "-", "*", "/", "^") and self.only_carried(x[3]) and (x[1] == "^" or self.only_carried(x[4]))

    def loses(self, things) -> bool:
        """Whether a formula on these would say more without the arrows than with them: `(p : R) = 0`."""
        return self.lossy and all(map(self.only_carried, things)) and any(_has_cast(x) for x in things)

    def convolved(self, x) -> bool:
        """Whether this is an arithmetic function, as far as its name and Lean's list tell."""
        x = self._bare(x)
        if x[0] == "name":
            return "ArithmeticFunction" in (self.types.get(x[1], "") or "") or not self.known(x[1]) and (
                x[1].split(".")[0] in ("ζ", "μ", "σ", "Λ", "ω", "Ω", "ArithmeticFunction"))
        return x[0] == "in" and x[1] in ("*", "+", "-", "•") and (self.convolved(x[3]) or self.convolved(x[4]))

    def fresh(self, *trees) -> str:
        """A letter for a variable that this file brings in."""
        for letter in "tuxyzvwr":
            if not self.known(letter) and not any(mentions(tree, letter) for tree in trees):
                return letter
        raise Unread("no letter left")

    def split(self, name: str) -> tuple[str, list[str]]:
        """A dotted name: the variable it begins with, if it does, and the rest."""
        first, *rest = name.split(".")
        return (first, rest) if rest and self.known(first) else ("", [name])

    def name(self, name: str) -> str:
        first, rest = self.split(name)
        if self.proves(first or name) and set(rest if first else []) <= _OF_A_PROOF:
            return r"\cdots"
        if first:
            said, tree = "", ("name", first)
            for field in rest:
                tree = ("dot", tree, field)
            return self.write(tree)
        if self.known(name):
            return self.symbol(name)
        if name in SETS:
            return SETS[name]
        if name in _AS_SIGN and _AS_SIGN[name]:
            return _AS_SIGN[name]
        if name in ("π", "∠", "∡"):
            return {"π": r"\pi", "∠": r"\angle", "∡": r"\measuredangle"}[name]
        if name == "𝓟":
            return r"\operatorname{principal}"  # the filter of the sets around s; 𝒫 s is the power set
        if name in ("Prop", "Type", "Sort"):
            raise Unread(name)
        if name.startswith("_"):
            raise Unread(name)
        if "." not in name and len(name.rstrip("'" + _LOWS)) == 1:
            return self.symbol(name)
        return _constant(name)

    def proof(self, tree) -> bool:
        """Whether this is, by its form, a proof: a fact by its name, one of its parts, or one used on something."""
        tree = self._bare(tree)
        if tree[0] == "app":
            return self.proof(tree[1])
        if tree[0] != "name":
            return tree[0] == "dots" or tree[0] == "dot" and tree[2] in _OF_A_PROOF and self.proof(tree[1])
        first, rest = self.split(tree[1])
        return self.proves(first or tree[1]) and set(rest if first else []) <= _OF_A_PROOF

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
        return {"∅": r"\emptyset", "⊤": r"\top", "⊥": r"\bot", "∞": r"\infty", "𝟙": r"\mathrm{id}", "𝟭": r"\mathrm{id}", "𝟙_": r"\mathbf{1}"}[sign], _ONE

    def _bare(self, x):
        while x[0] in ("round", "cast"):
            x = x[-1]
        return x

    def _app(self, f, args):
        head = self._bare(f)
        if self.proof(head):
            return r"\cdots", _ONE  # a proof used on something is a proof
        if head[0] == "struct":  # { toFun := f, … } x is f x
            name, part = self._shown_part(head[1])
            if name not in ("toFun", "measureOf"):
                raise Unread("applied")
            return self._app(part, args)
        if head == ("number", "1"):
            raise Unread("1 as a function")  # the unit of a convolution, the identity, or 1 everywhere
        if head[0] == "post" and head[1] == "⁻¹" or head[:2] == ("in", "^"):
            of = head[2] if head[0] == "post" else head[3]
            kind = self.types.get(of[1], "") if of[0] == "name" else ""
            if not re.search(r"Perm|≃|Aut|End|→[ₗL]", kind):
                raise Unread("the inverse or a power of a function, or of its values")
        if head[0] == "name" and not self.known(head[1]) and head[1].split(".")[-1][:1].isupper() and self.loses(args):
            raise Unread("a condition on a number carried over")
        if head == ("sign", "𝟙_") and len(args) == 1:
            return rf"\mathbf{{1}}_{{{self.write(args[0])}}}", _ONE
        if head[0] == "name" and not self.known(head[1]):
            short = head[1].split(".")[-1]
            space = head[1].rpartition(".")[0] in ("", "Set", "Finset")
            if space and short in _HALF_LINES and len(args) == 1:
                kinds = self.sorts(args[0]) | self.among
                if kinds and kinds <= {"ℝ", "ℚ"}:
                    return _HALF_LINES[short].format(self.write(args[0])), _ONE
                t = self.fresh(args[0])  # in ℝ≥0∞, what is beyond a has ∞ in it; in ℕ there is no -∞
                return rf"\{{{t} \mid {t} {_BEYOND[short]} {self.write(args[0], 51)}\}}", _ONE
            if space and short in _CLOSED and len(args) == 2:
                if head[1].startswith("Finset.") or self.whole_numbers(args):
                    t = self.fresh(*args)
                    left, right = _ENDS[short]
                    return rf"\{{{t} \mid {self.write(args[0], 51)} {left} {t} {right} {self.write(args[1], 51)}\}}", _ONE
                left, right = _CLOSED[short]
                return f"{left}{self.write(args[0])}, {self.write(args[1])}{right}", _ONE
            if space and short == "Ioo" and len(args) == 2:
                t = self.fresh(*args)
                return rf"\{{{t} \mid {self.write(args[0], 51)} < {t} < {self.write(args[1], 51)}\}}", _ONE
            if head[1] == "Fin" and len(args) == 1:
                return self._first(args[0]), _ONE
            if head[1] in ("Fintype.card", "Nat.card") and len(args) == 1:
                return f"|{self.write(args[0])}|", _ONE
            if head[1] in _FUNCTIONS and len(args) == 1:
                return f"{_FUNCTIONS[head[1]]}({self.write(args[0])})", 1023
            if head[1] in _ISOMORPHISMS:
                return rf"{_ISOMORPHISMS[head[1]]}_{{{', '.join(self.write(x) for x in args)}}}", _ONE
            if head[1] == "Nat.succ" and len(args) == 1:
                return f"{self.write(args[0], 65)} + 1", 65
            if head[1] == "Nat.choose" and len(args) == 2:
                return rf"\binom{{{self.write(args[0])}}}{{{self.write(args[1])}}}", _ONE
            if head[1] in ("Function.support", "Function.mulSupport", "tsupport") and len(args) == 1:
                # Not "supp": on paper that is often the closure of this set, which Mathlib calls tsupport.
                f, value = self._bare(args[0]), int(head[1] == "Function.mulSupport")
                if f[0] == "lambda" and len(f[1]) == 1 and len(f[1][0][0]) == 1 and f[1][0][0] != ["_"]:
                    where = self._such((f[1][0][0], "", None), ("in", "≠", None, f[2], ("number", str(value))))[0]
                    return rf"\overline{{{where}}}" if head[1] == "tsupport" else where, _ONE
                where = rf"\{{{self.write(args[0], 51)} \ne {value}\}}"
                return rf"\overline{{{where}}}" if head[1] == "tsupport" else where, _ONE
            if head[1] == "deriv" and len(args) in (1, 2) and self._bare(args[0])[0] == "name":
                of = self._bare(args[0])[1]
                if "." not in of and self.known(of) and not self.known(of + "'") and not of.endswith("'"):
                    return self.symbol(of + "'") + (f"({self.write(args[1])})" if len(args) == 2 else ""), 1023 if len(args) == 2 else _ONE
            if head[1] == "Real.sqrt" and len(args) == 1:
                return rf"\sqrt{{{self.write(args[0])}}}", _ONE
        if head in (("sign", "𝟙"), ("sign", "𝟭")):
            rest = f"({', '.join(self.write(x) for x in args[1:])})" if args[1:] else ""
            return rf"\mathrm{{id}}_{{{self.write(args[0])}}}{rest}", 1023 if rest else _ONE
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

    def whole_numbers(self, args) -> bool:
        return any(self.sorts(x) & {"ℕ", "ℤ", "Nat", "Int", "ℕ+"} for x in args)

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
            if self._bare(x)[0] == "tuple" and len(self._bare(x)[1]) > 2:
                raise Unread("a part of a longer list")  # (a, b, c).2 is (b, c)
            return f"{self.write(x, 1023)}.{field}", 1023
        if self.known(field):
            raise Unread("a part with the name of a variable")  # (sq i i).p beside a morphism p
        return f"{_constant(field)}({self.write(x)})", 1023

    # --- signs between two things

    def _in(self, sign, parameter, a, b):
        own, left, right = INFIX[sign]
        if sign in ("⊗", "⊗ₘ") and not parameter:
            own, left, right = 70, 101, 70 if b[:3] == ("in", sign, None) else 101
        # What follows an open end, `(∑ x, f x) + 1` or `(∀ x, p) → q`, keeps its bracket: their
        # reach is what Lean's rules decide and a reader cannot see.
        if sign in ("≫", "≪≫", "⋙", "≪≫ₗ"):  # first a, then b: written b ∘ a, with a bracket where Lean has one
            whiskered = [82 if self._bare(x)[:2] in (("in", "▷"), ("in", "◁")) else 0 for x in (a, b)]
            return rf"{self.write(b, max(right, whiskered[1]))} \circ {self.write(a, _ONE if self._open(a, own) else max(left, whiskered[0]))}", own
        one = self.write(a, _ONE if self._open(a, own) else left)
        if sign == "▷" and self._bare(a)[:2] == ("in", "◁"):
            one = f"({self.write(a)})"  # (f ◁ η) ▷ h, which is not f ◁ (η ▷ h)
        two = self.write(b, right)
        if one == two and a != b and (sign in RELATIONS or sign in ("↔", "→")):
            raise Unread("two sides that look alike")  # `↑(a + b) = ↑a + ↑b`
        other = self._bare(b)
        if other[0] == "in" and other[1] != sign and (INFIX[other[1]][0] if other[2] or other[1] not in ("⊗", "⊗ₘ") else 70) == own and not two.startswith("("):
            two = f"({two})"  # R → (G →₀ A): Lean's rule for two different arrows is not one a reader has
        if self._bare(b)[0] == "neg" and own >= 65:
            two = f"({self.write(b)})"
        for x, first in ((self._bare(a), True), (self._bare(b), False)):
            inner = x[1] if x[0] == "in" else ""
            if inner and (sign in _ARROWS and inner in _ARROWS  # M ≃ (N → P)
                          or sign == "⧸" and inner not in ("^", "''")  # M ⧸ (I • ⊤)
                          or inner != sign and (sign in _OF_SETS and inner in _OF_SETS
                                                or sign in ("⊔", "⊓") and inner in ("+", "-", "*", "•")
                                                or inner in ("⊔", "⊓") and sign in ("+", "-", "*", "•"))
                          or {sign, inner} <= {"*", "•", "*ᵥ"} and inner != "*" and (sign, inner) != ("•", "*ᵥ")):  # x * (g • b)
                if first:
                    one = f"({self.write(a)})"
                else:
                    two = f"({self.write(b)})"
        if sign in ("=", "≠", "∣") and self.loses((a, b)):
            raise Unread("numbers that are equal only once they are carried over")  # ↑a = ↑b in ZMod n
        if self.convolves and (sign in ("*", "•") or sign in ("=", "≠")):
            both = self.convolved(a), self.convolved(b)
            if sign in ("*", "•") and all(both):
                return rf"{one} \ast {two}", own
            if any(both) and (sign in ("*", "•") or "number" in (self._bare(a)[0], self._bare(b)[0])):
                raise Unread("a convolution, or the unit of one")
        if sign == "^":
            base = self.write(a, _ONE if self._bare(a)[0] != "app" else 1023)
            return (f"({base})" if base.startswith(r"\begin{cases}") else base) + f"^{{{self.write(b)}}}", 80
        if sign == "/":
            return rf"\frac{{{self.write(a)}}}{{{self.write(b)}}}", 74
        if sign == "''" and self._bare(a)[0] != "name" or sign == "''" and "Set" in self.types.get(self._bare(a)[1], ""):
            f, place = self._bare(a), self.write(b, 51)  # {f(x) | x ∈ s}: f(s) would be the value at s
            if f[0] == "lambda" and len(f[1]) == 1 and len(f[1][0][0]) == 1:
                self._enter(f[1])
                x, value = self.symbol(f[1][0][0][0]), self.write(f[2])
            else:
                x = self.fresh(a, b)
                self._enter([([x], "", None)])
                value = self._app(a, [("name", x)])[0]
            self._leave()
            return rf"\{{{value} \mid {x} \in {place}\}}", _ONE
        if sign == "''":
            return f"{self.write(a, _ONE)}({self.write(b)})", 1023
        if sign in ("⁻¹'", "⁻¹ᵁ"):
            return f"{self.write(a, _ONE)}^{{-1}}({self.write(b)})", 1023
        if sign in _PRODUCTS:  # s • (t ⊗ f), a * (f ∘ g): Lean needs no bracket there, a reader does
            one, two = (f"({self.write(x)})" if self._bare(x)[0] == "in" and self._bare(x)[1] in _TIGHT else said
                        for x, said in ((a, one), (b, two)))
        if sign in ("•", "*ᵥ") and self._bare(b)[:2] in (("in", "•"), ("in", "*ᵥ"), ("in", "*")):
            two = f"({self.write(b)})"  # a • (b • c), which is not the product a b applied to c by its look
        if sign == "⇨":
            return rf"({one} \Rightarrow {two})", _ONE  # an element, not a statement: always in its own bracket
        if sign == "/ₘ":
            return rf"{self.write(a, 71)} \mathbin{{\text{{div}}}} {two}", 60
        if sign in ("*", "•", "/") and self._bare(a)[0] == "neg":
            one = self.write(a)
        if sign in ("%", "%ₘ"):
            return rf"{self.write(a, 71)} \bmod {two}", 60
        if sign in ("=O", "=o", "=Θ"):
            over = self.write(parameter)
            return rf"{one} = {chr(92) + 'Theta' if sign[1] == 'Θ' else sign[1]}({self.write(b)}) \text{{ along }} {over}", 45
        if sign == "~":
            return rf"{one} \sim" + (f"_{{{self.write(parameter)}}}" if parameter else "") + f" {two}", own
        if sign == "≡":
            return rf"{one} \equiv {two} \pmod{{{self.write(parameter)}}}", own
        if sign == "∙":
            return rf"\operatorname{{span}}_{{{one}}}(\{{{self.write(b)}\}})", _ONE
        if sign in ("∈", "∉"):
            two = self._between(b) or self.region(b, self.sorts(a), right)
        if sign in ("⊗", "⊗ₜ"):
            return rf"{one} \otimes" + (f"_{{{self.write(parameter)}}}" if parameter else "") + f" {two}", own
        if sign in ("=ᶠ", "=ᵐ", "≤ᶠ", "≤ᵐ"):
            words = r"\text{ almost everywhere for }" if sign[1] == "ᵐ" else r"\text{ eventually along }"
            return rf"{one} {'=' if sign[0] == '=' else chr(92) + 'le'} {two}{words}{self.write(parameter, 1023)}", 45
        if sign in _KINDS:
            arrow, over = _KINDS[sign]
            over = over.format(self._several(parameter[1]) if parameter[0] == "tuple" else self.write(parameter)) if parameter else over
            return rf"{one} \overset{{{over}}}{{{arrow}}} {two}", own
        return f"{one} {_LATEX[sign]} {two}", own

    def region(self, place, kinds: set[str], needs: int = _EVERY) -> str:
        """A set of numbers of a kind that is known from what stands beside it."""
        before, self.among = self.among, kinds
        try:
            return self.write(place, needs)
        finally:
            self.among = before

    def _between(self, b):
        b = self._bare(b)
        if b[0] == "app" and b[1][0] == "name" and b[1][1] in ("Ioo", "Set.Ioo", "Finset.Ioo") and len(b[2]) == 2 \
                and not self.known(b[1][1]) and not b[1][1].startswith("Finset.") and not self.whole_numbers(b[2]):
            return f"({self.write(b[2][0])}, {self.write(b[2][1])})"
        return ""

    def _open(self, x, before: int):
        """Whether it has an open end, `∀ x, p` or a sum that ends in one, which a sign that binds
        like `before` would be read into. (Not `=` after `∑ x, f x`: no one reads that so.)"""
        x = self._bare(x)
        if x[0] in ("big", "int"):
            return before >= 60
        if x[0] in ("lambda", "all", "some", "only", "∀ᵐ", "∀ᶠ", "∃ᶠ", "if", "pi", "sigma"):
            return True
        if x[0] == "in" and x[1] not in ("/", "^", "''", "⁻¹'", "⁻¹ᵁ", "=O", "=o", "=Θ"):
            return self._open(x[4], before)
        return x[0] in ("not", "neg") and self._open(x[1], before)

    def _not(self, x):
        inner = self._bare(x)
        if inner[0] == "in" and inner[1] in ("=", "∈"):
            return self._in("≠" if inner[1] == "=" else "∉", None, inner[3], inner[4])
        return rf"\neg {self.write(x, 1023)}", 40

    def _neg(self, x):
        inner = self.write(x, 75)
        return f"-({inner})" if inner.startswith("-") else f"-{inner}", 75

    def _root(self, x):
        return rf"\sqrt{{{self.write(x)}}}", _ONE

    # --- things that bind variables

    def _enter(self, binders):
        names = [n for b in binders for n in b[0]]
        if len(set(names)) != len(names):
            raise Unread("one name for two variables")
        self.enter(binders)

    def enter(self, binders, proofs: bool | None = None) -> None:
        """Brings names in, and of each whether it stands for a proof."""
        self.bound.append({n: (how in (":", "[]") and self.states(kind) if proofs is None else proofs,
                               kind[1] if how == ":" and kind[0] == "name" else "")
                           for ns, how, kind in binders for n in ns if n != "_"})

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
            if "_" in names:
                raise Unread("a variable without a name")
            if bare[0] == "app" and bare[1] in (("name", "Set"), ("name", "Finset")) and len(bare[2]) == 1 and not self.known(bare[1][1]) \
                    and self._bare(bare[2][0])[0] in ("name", "app", "dot"):  # s : Set α
                return rf"{said} \subseteq {self.write(bare[2][0], 51)}" + (r"\text{ finite}" if bare[1][1] == "Finset" else "")
            if bare[0] == "in":  # f : A → B
                return f"{said} : {self.write(kind)}"
            closed = bare[0] == "name" or bare[0] == "app" and bare[1] == ("name", "Fin")
            return f"{said} \\in {self.write(kind)}" if closed else f"{said} : {self.write(kind)}"
        if how == "∈" and bare[0] == "app" and len(bare[2]) == 1 and bare[1][0] == "name" and not self.known(bare[1][1]):
            space, _, short = bare[1][1].rpartition(".")
            if space in ("", "Set", "Finset") and short in _BEYOND:  # ∀ x ∈ Ioi 0
                return f"{said} {_BEYOND[short]} {self.write(bare[2][0], 51)}"
        if how in ("∈", "∉") and (place := self._between(kind)):
            return f"{said} {_LATEX[how]} {place}"
        return f"{said} {_LATEX[how]} {self.write(kind, 51)}"

    def states(self, tree) -> bool:
        """Whether this is, by its form, a statement and not a set of things."""
        tree = self._bare(tree)
        if tree[0] in ("all", "some", "only", "not", "∀ᵐ", "∀ᶠ", "∃ᶠ"):
            return True
        if tree[0] == "in":
            return tree[1] in _STATES or tree[1] in ("∧", "∨", "↔") or tree[1] == "→" and self.states(tree[4])
        # `IsOpen s`, `s.Nonempty`: the conditions Mathlib names so are statements, never sets.
        head, count = (tree[1], len(tree[2])) if tree[0] == "app" else (tree, 0)
        if head[0] == "name":
            first, rest = self.split(head[1])
            if first:
                return words.states(rest[-1], count + 1, is_behind=True) or rest[-1] == "arrows" and count == 1  # f is in a sieve
            if self.properties.get(head[1]) == count and not any(head[1] in names for names in self.bound):
                return True
            return not self.known(head[1]) and words.states(head[1], count)
        return head[0] == "dot" and (words.states(head[2], count + 1, is_behind=True) or head[2] == "arrows" and count == 1)

    def fact(self, binder) -> bool:
        """Whether what a binder brings in is a proof: `(h : a < b)`."""
        return binder[1] == ":" and self.states(binder[2])

    def _quantified(self, sign, binders, body):
        """∀ and ∃, with `∀ (h : a < b), p` as a < b → p, and `∃ (h : a < b), p` as a < b ∧ p."""
        names = [n for b in binders for n in b[0] if n != "_"]
        if len(set(names)) != len(names):
            raise Unread("one name for two variables")
        if any(how == "[]" for _, how, _ in binders):
            raise Unread("a structure as a variable")
        lead = next((i for i, b in enumerate(binders) if self.fact(b)), len(binders))
        # What comes behind a condition is written inside it, so that Lean's order stays.
        after = next((i for i, b in enumerate(binders[lead:], lead) if not self.fact(b)), len(binders))
        facts, rest = binders[lead:after], binders[after:]
        if facts and sign == r"\exists!":
            raise Unread("a fact that is spoken of")
        self._enter(binders[:lead])
        said = ", ".join(self.member(*b) for b in binders[:lead])
        self._enter(facts)
        binds = 25 if sign == r"\forall" else 35
        inner = self._quantified(sign, rest, body) if rest else ("", 0)
        text = (inner[0] if inner[1] >= (binds if facts else _EVERY) else f"({inner[0]})") if rest else self.write(body, binds if facts else _EVERY)
        if facts and binds == 25:  # several conditions, then the claim: p ∧ q → r, which is p → (q → r)
            if rest and inner[1] <= 25 or not rest and self._bare(body)[0] == "in" and self._bare(body)[1] == "→":
                text = f"({inner[0] if rest else self.write(body)})"
            text = r" \land ".join(self.write(kind, 36 if len(facts) > 1 else 26) for _, _, kind in facts) + r" \to " + text
        else:
            text = r" \land ".join([*(self.write(kind, binds + 1) for _, _, kind in facts), text])
        self._leave()
        self._leave()
        return (rf"{sign} {said},\ {text}", 1) if said else (text, binds)

    def _all(self, binders, body, over=None):
        return self._quantified(r"\forall", binders, body)

    def _some(self, binders, body, over=None):
        return self._quantified(r"\exists", binders, body)

    def _only(self, binders, body, over=None):
        return self._quantified(r"\exists!", binders, body)

    def _filtered(self, words, binders, body, over):
        self_over = rf"\text{{ {words[1]} }}{self.write(over)}" if over else ""
        self._enter(binders)
        said = ", ".join(self.member(*b) for b in binders)
        text = self.write(body)
        self._leave()
        return rf"\text{{{words[0]} }}{said}{self_over},\ {text}", 1

    def _lambda(self, binders, body):
        self._enter(binders)
        # What Lean calls `fun x y => e` takes x and y one after the other.
        said = [self.symbol(n) if n != "_" else r"\_" for b in binders for n in b[0]]
        text = self.write(body)
        self._leave()
        for x in reversed(said[1:]):
            text = rf"({x} \mapsto {text})"
        return rf"{said[0]} \mapsto {text}", 1

    def _big(self, sign, binders, condition, body):
        inner = self._bare(body)
        if sign in "⋃⋂" and condition is None and inner[:2] == ("big", sign) and inner[3] is None and all(map(self.fact, inner[2])) \
                and not {n for b in binders for n in b[0]} & {n for b in inner[2] for n in b[0]} - {"_"}:
            binders, body = [*binders, *inner[2]], inner[4]  # ⋃ i, ⋃ (_ : p i), s i
        facts = [self.fact(b) for b in binders]
        if any(facts) and (sign not in "⋃⋂⨆⨅" or sign in "⨆⨅" and not all(facts)):
            raise Unread("a fact as a variable")
        self._enter(binders)
        under = []
        for (names, how, kind), fact in zip(binders, facts):
            if fact:
                under.append(self.write(kind))
                continue
            bare = self._bare(kind) if kind else None
            if how == "∈" and bare[0] == "app" and bare[1][0] == "name" and not self.known(bare[1][1]):
                short = bare[1][1].split(".")[-1]
                x = self.symbol(names[0])
                if short in _ENDS and len(bare[2]) == 2:
                    left, right = _ENDS[short]
                    under.append(f"{self.write(bare[2][0], 51)} {left} {x} {right} {self.write(bare[2][1], 51)}")
                    continue
                if short in _BEYOND and len(bare[2]) == 1 and bare[1][1].rpartition(".")[0] in ("", "Set", "Finset"):
                    under.append(f"{x} {_BEYOND[short]} {self.write(bare[2][0], 51)}")
                    continue
                # Beside ⋃ and the like a mere `range f` is the set of the values of f.
                if (bare[1][1] == "Finset.range" or bare[1][1] == "range" and sign in ("∑", "∏")) and len(bare[2]) == 1:
                    under.append(f"{x} < {self.write(bare[2][0], 51)}")
                    continue
            if names == ["_"] and how == ":":  # nothing here tells whether this is a fact or an element
                under.append(rf"\_ : {self.write(kind)}")
                continue
            under.append(self.member(names, how, kind))
        if condition is not None:
            under.append(self.write(condition))
        inner = self.write(body, 70)
        if self._bare(body)[0] == "in" and self._bare(body)[1] in _OF_SETS:
            inner = f"({self.write(body)})"
        self._leave()
        said = {"∑": r"\sum", "∏": r"\prod", "∑'": r"\sum", "∏'": r"\prod", "⋃": r"\bigcup", "⋂": r"\bigcap", "⨆": r"\sup", "⨅": r"\inf"}[sign]
        return said + "_{" + r",\ ".join(under) + "} " + inner, _BIG[sign]

    def _pi(self, binders, body):
        if self.states(binders[0][2]) or self.states(body):
            raise Unread("a family over the proofs of a fact")
        self._enter(binders)
        text = rf"\prod_{{{self.member(*binders[0])}}} {self.write(body, 70)}"
        self._leave()
        return text, 67

    def _sigma(self, binders, body):
        if self.states(binders[0][2]) or self.states(body):
            raise Unread("a pair with the proof of a fact")
        self._enter(binders)
        text = rf"\coprod_{{{self.member(*binders[0])}}} {self.write(body, 70)}"
        self._leave()
        return text, 67

    def _int(self, lower, binders, place, body, measure):
        around = ""
        if place and place[0] == "from":
            around = f"_{{{self.write(place[1])}}}^{{{self.write(place[2])}}}"
        elif place:
            # Without a measure of its own the integral is over ℝ, or over [0, ∞), where (a, ∞) is right too.
            around = f"_{{{self.write(place[1]) if measure else self.region(place[1], {'ℝ'})}}}"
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
        which, body = self.member(names, how, kind), self.write(body)
        bar = r"\mid"
        if r"\mid" in body:  # {d : d ∣ n}: one bar with two meanings is one too many
            bar = ":"
            if ":" in which:
                raise Unread("two colons")
        said = rf"\{{{which} {bar} {body}\}}"
        self._leave()
        return said, _ONE

    # --- brackets

    def _several(self, inside):
        return ", ".join(self.write(x) for x in inside)

    def _tuple(self, inside):
        return f"({self._several(inside)})", _ONE

    def _list(self, inside):
        return rf"\{{{self._several(inside)}\}}", _ONE

    def _row(self, inside):
        if len(inside) == 1:
            raise Unread("a row of one")  # beside its one entry it would look the same
        return self._tuple(inside)

    def _matrix(self, rows):
        return r"\begin{pmatrix} " + r" \\ ".join(" & ".join(self.write(x) for x in row) for row in rows) + r" \end{pmatrix}", _ONE

    def _struct(self, fields):
        """A structure of which Lean shows one part, the others being proofs, is that part: the
        homomorphism with this function, the subgroup with these elements."""
        part = self._shown_part(fields)[1]
        return getattr(self, "_" + part[0])(*part[1:])

    def _shown_part(self, fields) -> tuple:
        parts = [(name, x) for name, x in fields if not self.proof(x)]
        if len(parts) != 1 or not re.fullmatch(r"as|down" if len(fields) == 1 else r"toFun|carrier|val|asIdeal|measureOf|to[A-Z]\w*",
                                               parts[0][0]):
            raise Unread("{ := }")
        return parts[0]

    def _angle(self, inside):
        """⟨x, ⋯⟩, an x with a proof, is x to a reader; ⟨a, b⟩ is a pair, and no inner product."""
        parts = [x for x in inside if not self.proof(x)]
        if len(parts) == 1:
            return getattr(self, "_" + parts[0][0])(*parts[0][1:])
        return (f"({self._several(parts)})" if parts else r"\cdots"), _ONE

    def _inner(self, inside, field):
        return rf"\langle {self._several(inside)} \rangle" + (f"_{{{self.write(field)}}}" if field else ""), _ONE

    def _bracket(self, inside):
        return f"[{self._several(inside)}]", _ONE

    def _class(self, x):
        return f"[{self.write(x)}]", _ONE

    def _norm(self, x, low):
        return rf"\|{self.write(x)}\|", _ONE

    def _abs(self, x):
        said = self.write(x)
        return (rf"\bigl| {said} \bigr|" if said.startswith("|") or said.endswith("|") else f"|{said}|"), _ONE  # not a norm

    _size = _abs

    def _floor(self, x, low):
        return rf"\lfloor {self.write(x)} \rfloor" + ("_{+}" if low else ""), _ONE

    def _ceil(self, x, low):
        return rf"\lceil {self.write(x)} \rceil" + ("_{+}" if low else ""), _ONE

    def _post(self, sign, x):
        up = {"⁻¹": "-1", "ᶜ": r"\complement", "ˣ": r"\times", "ᵒᵖ": r"\mathrm{op}", "ᵐᵒᵖ": r"\mathrm{op}", "ᵀ": r"\top", "ᴴ": "*", "ᗮ": r"\perp",
              "⁺": "+", "⁻": "-", "ᵒᵈ": r"\mathrm{od}"}
        if sign == "⁻" and self._bare(x) == ("name", "𝓕"):
            up = {"⁻": "-1"}  # the inverse of the Fourier transform, not a negative part
        if sign == "!":
            return f"{self.write(x, _ONE)}!", 1023
        # (fun x => e)⁻¹ is the function 1 / e, and f⁻¹ the function 1 / f; on paper it is the inverse function.
        if sign == "⁻¹" and (f := self._bare(x))[0] == "lambda":
            inside, around = f[2], []
            while self._bare(inside)[0] == "lambda":
                around.append(self._bare(inside)[1])
                inside = self._bare(inside)[2]
            inside = ("post", "⁻¹", inside)
            for bound in reversed(around):
                inside = ("lambda", bound, inside)
            return self._lambda(f[1], inside)
        if sign == "⁻¹" and f[0] == "name" and _is_function(self.types.get(f[1], "")):
            return rf"\frac{{1}}{{{self.write(x)}}}", 74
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

    def _maps(self, name, source, target):
        a, b = self.write(source), self.write(target)
        if name == "s":  # s(a, b), the two without an order
            return rf"\{{{a}, {b}\}}", _ONE
        name = {"C": "C", "𝓢": r"\mathcal{S}"}.get(name, rf"\operatorname{{{name}}}")
        return f"{name}({a}{'/' if 'Gal' in name else ', '}{b})", _ONE

    def _adjoined(self, field, things):
        return f"{self.write(field, _ONE)}({self._several(things)})", 1023

    def _series(self, x, inside):
        if inside == ("name", "X") and self.known("X"):
            raise Unread("R[[X]] beside an X of the proof's own")
        shift = self.sorts(inside)
        if inside[0] == "name" and inside[1] != "X" and self.types.get(inside[1], "").startswith("Type"):
            pass  # R⟦Γ⟧, the Hahn series
        elif inside != ("name", "X"):  # X⟦1⟧, the shift of a complex; R⟦X⟧ are the power series
            if not shift <= {"ℤ", "ℕ"}:
                raise Unread("⟦ ⟧")
            return f"{self.write(x, _ONE)}[{self.write(inside)}]", _ONE
        return f"{self.write(x, _ONE)}[[{self.write(inside)}]]", _ONE

    def _if(self, condition, first, second, name=""):
        when = self.write(condition)
        self.bound.append({name: (True, "")} if name else {})
        said = rf"\begin{{cases}} {self.write(first)} & \text{{if }} {when} \\ {self.write(second)} & \text{{otherwise}} \end{{cases}}"
        self._leave()
        return said, _ONE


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


setattr(Writer, "_empty list", lambda self: (r"[\,]", _ONE))
setattr(Writer, "_all of", lambda self, sign, x: (
    rf"{chr(92)}{'bigcup' if sign == '⋃₀' else 'bigcap'} {self.write(x, _ONE)}", 110))


def _has_cast(tree) -> bool:
    return isinstance(tree, (tuple, list)) and (tuple(tree[:2]) == ("cast", "↑") or any(map(_has_cast, tree)))


def _depth(tree) -> int:
    return 1 + max(map(_depth, tree), default=0) if isinstance(tree, (tuple, list)) else 0


def mentions(tree, name: str) -> bool:
    if isinstance(tree, tuple) and tree[:1] == ("name",):
        return tree[1].split(".")[0] == name
    return isinstance(tree, (tuple, list)) and any(mentions(t, name) for t in tree)
