"""What Lean's formulas say where a formula on paper would say nothing.

In Lean every function has a value everywhere. A derivative that does not exist is 0, and so is a sum
that does not converge, a quotient by 0, the square root of a negative number. Lean's theorems are true
with these values, but a formula such as f'(x) = 0 then says less than a reader takes it to say.

`notes` lists, for one proof, those of these values that its own formulas can meet. It is fixed code and
goes by the signs and names in Lean's text; no model is shown the notes or writes any of them. Each
statement made here is proved from Mathlib in `tests/Conventions.lean`.
"""

from __future__ import annotations

import re

from .formula import Unread, read

# (what in Lean's text calls for the note, what else must occur there or "", the note)
_FIELD = r"ℝ|ℂ|ℚ|\w*Field\b|DivisionRing|GroupWithZero|DivisionSemiring|RCLike"
_DIVIDED = r"⁻¹(?!')|(?<!/)/(?![/.])(?! ?[1-9])"  # by something that is not plainly another number than 0
_BY_ZERO = r"Dividing by $0$ gives a value: $x / 0 = 0$ and $0^{-1} = 0$ in every field, the real numbers among them."
_BY_ZERO_WITH_INFINITY = r"In $[0, \infty]$, $x / 0 = \infty$ for $x \ne 0$, while $0 / 0 = 0$ and $\infty / \infty = 0$."
_STOPS_AT_ZERO = (r"Among the numbers from $0$ on, with or without $\infty$ (Lean's `ℝ≥0` and `ℝ≥0∞`), a difference stops at $0$: "
                  r"$x - y = 0$ for $x \le y$, also for $x = y = \infty$.")
_INFINITIES = r"In $[-\infty, \infty]$, $\infty + (-\infty) = -\infty$, and so $\infty - \infty = -\infty$."
_NOT_INVERTIBLE = r"The inverse $A^{-1}$ of a square matrix is the zero matrix if $A$ is not invertible."
_CONVENTIONS = [
    (r"Tendsto (?:\((?:[^()]|\((?:[^()]|\([^()]*\))*\))*\)|[^\s()]+) \(𝓝 ", "",
     r"That $f$ tends to $b$ as its argument tends to $a$ allows the argument to be $a$ itself. So it also says that $f(a) = b$, "
     r"at least where every single point is a closed set, as in $\mathbb{R}$ and every metric space."),
    (r"(?<![\w.])(?:_root_\.)?(?:iterated|log)?f?[dD]eriv(?:Within)?(?![\w'])|(?<![\w.])iteratedFDeriv", "",
     r"A derivative, such as $f'(x)$, is $0$ at a point where the function is not differentiable. So $f'(x) = 0$ does not by "
     r"itself say that $f$ has a derivative at $x$."),
    (r"∑'", "", r"An infinite sum is $0$ if it does not converge. To converge means here: to the same value whatever the order of the terms, so for real "
                r"or complex numbers absolutely."),
    (r"∏'", "", r"An infinite product is $1$ if it does not converge. To converge means here: to the same value whatever the order of the factors; that value may be $0$."),
    (r"∑ᶠ", "", r"A sum over a set that need not be finite (Lean's `∑ᶠ`) is $0$ if infinitely many of its terms are not $0$."),
    (r"∏ᶠ", "", r"A product over a set that need not be finite (Lean's `∏ᶠ`) is $1$ if infinitely many of its factors are not $1$."),
    (r"[∫⨍](?!⁻)|∮|𝔼\[", "", r"An integral is $0$ if the function is not integrable. Integrable means here that the function is measurable, up "
                         r"to a set of measure $0$, and that the integral of its norm is finite; so an integral that converges only as an improper one is $0$ too."),
    (r"[^\W_]\[[^\[\]{}]*\|[^\[\]{}|]*\]", "MeasurableSpace", r"A conditional expectation is $0$ if the function is not integrable, if the "
     r"smaller σ-algebra is not contained in the given one, or if the measure is not σ-finite on it."),
    (r"\w⁻\[|condLExp", "", r"A conditional expectation of a function with values in $[0, \infty]$ is $0$ if the smaller σ-algebra is not contained in "
     r"the given one, or if the measure is not σ-finite on it."),
    (_DIVIDED, _FIELD, _BY_ZERO),
    (_DIVIDED, r"ℝ≥0∞|ENNReal", _BY_ZERO_WITH_INFINITY),
    (r" - ", r"ℝ≥0|E?NNReal", _STOPS_AT_ZERO),
    (r" [+-] ", r"(?<!\w)EReal", _INFINITIES),
    (r"[/%]ₘ", "", r"Dividing by a polynomial that is not monic with Lean's `/ₘ` and `%ₘ` gives the quotient $0$, and all of the dividend as the remainder."),
    (r"[⌋⌉]₊", "", r"$\lfloor x \rfloor_{+}$ and $\lceil x \rceil_{+}$ are $x$ rounded down and up to a natural number, and $0$ for $x < 0$."),
    (r"⟫_(?!ℝ)", "", r"The inner product $\langle x, y \rangle$ is linear in $y$; in $x$ it is conjugate-linear. Many texts have it the other way round."),
    (r"∠|InnerProductGeometry\.angle", "", r"An angle without orientation is, where one of its sides has length $0$, $\pi / 2$."),
    (r"⁻¹(?!')", r"(?<![\w.])Matrix(?![\w.])", _NOT_INVERTIBLE),
    (r"√|Real\.sqrt", "", r"The square root of a negative real number is $0$."),
    (r"(?<![\w.])(?:Real\.)?log(?![\w'])", "ℝ", r"The logarithm of real numbers has a value everywhere: $\log x = \log |x|$ for $x < 0$, and $\log 0 = 0$."),
    (r"Complex\.log(?![\w'])", "", r"$\operatorname{Log}(0) = 0$ for the logarithm of complex numbers."),
    (r"(?<![\w.])(?:Real\.)?arc(?:sin|cos)(?![\w'])", "", r"$\arcsin$ and $\arccos$ have a value outside $[-1, 1]$ too: the one at the nearer end of that interval."),
    (r"(?<![\w.])(?:Real\.)?tan(?![\w'])", "ℝ", r"$\tan x = 0$ where $\cos x = 0$."),
    (r"(?<![\w.])(?:Real\.|Complex\.)?Gamma(?![\w'])", "", r"$\Gamma$ is $0$ at $0, -1, -2, \ldots$"),
    (r"⨆|⨅|(?<![\w])(?:sSup|sInf|limsup|liminf)(?![\w'])", r"ℝ(?!≥)|ℕ(?!∞)",
     r"For real numbers and for natural numbers, a supremum or an infimum is $0$ if the set is empty or has no bound on that side; "
     r"an upper or lower limit is made of such."),
    (r"⨆|⨅|(?<![\w])(?:sSup|sInf|limsup|liminf)(?![\w'])", r"ConditionallyComplete\w*LinearOrder",
     r"In a conditionally complete linear order, the supremum or infimum of a set that has no bound on that side is taken to be that of the empty set."),
    (r"[⨆⨅] [^,()]*∈[^,()]*,|⨆ [^,]*, ⨆ \(?_|⨅ [^,]*, ⨅ \(?_", r"ℝ(?!≥)",
     r"For real numbers, $\sup_{x \in S} f(x)$ also takes the value $0$ into account as soon as some $x$ is not in $S$, and so does the infimum, "
     r"where Lean writes `⨆ x ∈ S`: it goes through all $x$, and gives $0$ for those outside $S$. Where it writes `⨆ x : S`, only the $x$ in $S$ count."),
    (r"Nat\.card", "", r"The number of elements $|A|$ of an infinite $A$ is $0$ where Lean writes `Nat.card`."),
    (r"\.ncard|Set\.ncard", "", r"The number of elements of an infinite set is $0$ where Lean writes `ncard`."),
    (r"finrank", "", r"The dimension, Lean's `finrank`, of a vector space that is not finite-dimensional is $0$."),
    (r"(?<![\w.])(?:add)?[oO]rderOf(?![\w'])", "", r"The order of an element that has infinite order is $0$."),
    (r"\.index(?![\w'])", r"Subgroup", r"The index of a subgroup is $0$ if the index is infinite."),
    (r"\.toReal(?![\w'])|\.real(?![\w'])", "", r"Made a real number, $\infty$ becomes $0$, and so does $-\infty$; the measure of a set of infinite measure becomes $0$ too."),
    (r"\.toNat(?![\w'])", "ℤ", r"A negative integer made a natural number, Lean's `toNat`, becomes $0$."),
    (r"[nN]atDegree", "", r"The degree of the zero polynomial is $0$ where Lean writes `natDegree`."),
    (r"(?<!\w)padicVal(?:Nat|Int|Rat)", "", r"The $p$-adic valuation of $0$ is $0$ where Lean writes `padicValNat` and the like."),
    (r"(?<!\w)minpoly(?!\w)", "", r"The minimal polynomial of an element that is not integral, or not algebraic over a field, is the zero polynomial."),
    (r"\.roots(?![\w'])", "", r"The zero polynomial has no roots in Lean's list of the roots of a polynomial."),
    (r"(?<!\w)diam(?![\w'])", "", r"The diameter of an unbounded set is $0$ where Lean writes `Metric.diam`."),
    (r"(?<!\w)infDist(?![\w'])", "", r"The distance of a point to the empty set is $0$ where Lean writes `Metric.infDist`."),
]
_CONVENTIONS = [(re.compile(sign), re.compile(needs) if needs else None, note) for sign, needs, note in _CONVENTIONS]
_FIN = r"In Lean's `Fin n`, the numbers $0, \ldots, n - 1$, the sum $i + j$ and the difference $i - j$ of two of them are taken modulo $n$."
_POWER = (r"A real power of a negative number has a value: $x^y = e^{y \log |x|} \cos(\pi y)$ for $x < 0$. Also $0^0 = 1$, and $0^y = 0$ "
          r"for every other $y$, the negative ones among them.")
_POWER_TO_INFINITY = r" So it is among the real numbers. In $[0, \infty]$, $0^y = \infty$ and $\infty^y = 0$ for $y < 0$."
_COMPLEX_POWER = (r"A power with a complex exponent is $x^y = e^{y \operatorname{Log} x}$ for $x \ne 0$, with the logarithm whose imaginary part lies in "
                  r"$(-\pi, \pi]$. Also $0^0 = 1$, and $0^y = 0$ for every other $y$.")
_QUOTIENT = r"The quotient of two polynomials, where it is itself a polynomial and not a rational function, is the quotient without the remainder."
_NOT_ASSOCIATIVE = r"The multiplication of `%s` need not be associative: $a b c$ without brackets means $(a b) c$."
_FINER = (r"Between topologies on the same set, $\le$ means finer: $s \le t$ says that every set that is open for $t$ is open for $s$.")
_COMPLEX = (r"Between complex numbers, $z \le w$ says that the imaginary parts are equal and the real part of $z$ is at most that of $w$; "
            r"$z < w$ likewise.")
_NAME = r"(?<![\w.'↑])%s(?![\w'✝])"  # ↑i is no longer in Fin n
_GROUP = r"\((?:[^()]|\((?:[^()]|\((?:[^()]|\([^()]*\))*\))*\))*\)"
_MULTIPLIES = re.compile(r"(?:(?:NonUnital)?NonAssoc(?:Comm)?(?:Semir|R)ing|NonUnitalNonAssocComm(?:Semir|R)ing|Mul(?:One|Zero|ZeroOne)Class|CommMagma|Mul) (\S+)")
_THREE_FACTORS = re.compile(rf" \*(?: (?:[^\s()*+=,:|∣≤<≥>≠∈∉⊆⊂∪∩⊔⊓→↔∧∨-]+|{_GROUP}))+ \* ")
_ASSOCIATIVE = re.compile(r"∀ \(?(\w+) (\w+) (\w+)(?: : [^,()]*)?\)?, \(?\1 \* \2\)? \* \3 = \1 \* \(\2 \* \3\)")  # as an assumption
_COMMENT = re.compile(r"/-.*?-/|--[^\n]*", re.S)
_NORMS = (r"Lean has three signs for a norm: `‖x‖` is a real number, `‖x‖₊` the same number among those from $0$ on, and `‖x‖ₑ` the same in "
          r"$[0, \infty]$. In ordinary notation all three are $\|x\|$.")
# What stands before the notes, wherever they are shown.
_NATURAL = r"The natural numbers $\mathbb{N}$ begin with $0$."
HEAD = "In Lean every formula has a value, also where a formula on paper has none. In this proof:"


def _powers(text: str, kinds: dict[str, str]) -> tuple[bool, bool]:
    """Whether there are powers with a real and with a complex exponent. Lean does not print the type of `1 / 2`; then
    the base tells it, and a number that is made a real or a complex one, `↑n`, is a complex one beside other such powers."""
    of_complex = [n for n, kind in kinds.items() if re.fullmatch(r"(?:.*→ )?ℂ", kind)]
    is_complex = any(re.search(r"\^ \(?-?" + _NAME % re.escape(n) + r"(?!\.)", text) for n in of_complex if kinds[n] == "ℂ") \
        or bool(re.search(r"\^ \([^()]*: ℂ\)", text))
    is_real = any(re.search(r"\^ \(?-?" + _NAME % re.escape(n), text) for n, kind in kinds.items() if kind == "ℝ") \
        or bool(re.search(r": ℝ\) \^ \(.*: ℝ\)", text))
    for power in re.finditer(rf"((?:[^\s()‖]+|{_GROUP}|‖[^‖]*‖)[²³]?) \^ \(-?1 / (?![^()]*: ℂ\))", text):
        base = re.sub(r"‖[^‖]*‖", "", power[1])
        if "ℂ" in text and re.search(r"↑π|cexp|ℝ ℂ\)|: ℂ\)", base) or any(re.search(_NAME % re.escape(n) + r"(?!\.)", base) for n in of_complex):
            is_complex = True
        elif not (is_complex and re.match(r"\(?↑", base)):
            is_real = True
    return is_real, is_complex


_SAME_KIND = {"+", "-", "*", "/", "⊔", "⊓"}  # both sides and the whole are of one kind
_COMPARED = {"=", "≠", "<", "≤", ">", "≥"}  # both sides are of one kind
_CALLED = {"NNReal": "ℝ≥0", "ENNReal": "ℝ≥0∞", "Real": "ℝ", "Complex": "ℂ", "Nat": "ℕ", "Int": "ℤ", "Rat": "ℚ"}
_GIVES = {"ENNReal.ofReal": "ℝ≥0∞", "edist": "ℝ≥0∞", "Real.toNNReal": "ℝ≥0", "nndist": "ℝ≥0", "dist": "ℝ", "norm": "ℝ", "rexp": "ℝ", "√": "ℝ",
          "Complex.re": "ℝ", "Complex.im": "ℝ", "Nat.card": "ℕ", "cexp": "ℂ", "toReal": "ℝ", "toNNReal": "ℝ≥0", "re": "ℝ", "im": "ℝ", "card": "ℕ",
          "ncard": "ℕ", "natDegree": "ℕ", "length": "ℕ", "succ": "ℕ", "real": "ℝ"}
_GIVES_A_MATRIX = re.compile(r"(?:.*\.)?(?:submatrix|(?:conjT|t)ranspose|adjugate|fromBlocks|toBlocks[₁₂]{2}|diagonal)")  # `A.submatrix f g`
_MATRIX = "Matrix ⋯"
_NO_FIELD = {"ℝ≥0∞", "ℕ", "ℤ", "EReal", "Fin"}


def _kind(what: str) -> str:
    """The kind of number that a type is, `Fin` for every `Fin n`."""
    what = what.strip()
    return "Fin" if re.fullmatch(r"Fin \S.*", what) and "→" not in what else _CALLED.get(what, what)


def _worked_on(texts, kinds: dict[str, str]) -> dict[str, set[str]]:
    """For `+`, `-`, `/` and `⁻¹`: the kinds of thing they work on in these formulas, as far as the types
    of the variables tell; "?" where they do not. What stands on both sides of `=` or `+` is of one kind."""
    found: dict[str, set[str]] = {"+": set(), "-": set(), "/": set(), "⁻¹": set()}

    def closed(x, env) -> None:
        kind, signs = visit(x, env)
        for sign in signs:
            found[sign] |= kind or {"?"}

    def within(binders, env):
        new = dict(env)
        for names, how, of in binders:
            if of is not None:
                closed(of, env)
            new.update(dict.fromkeys(names, "" if how != ":" else of[1] if of[0] == "name" else "Fin n" if of[:2] == ("app", ("name", "Fin")) else ""))
        return new

    def result(kind: str, given: int) -> set[str]:
        """What `f x y` is, for f of this type."""
        if given and re.match(r"(?:\w+\.)*(?:Outer)?Measure ", kind) and "→" not in kind:
            return {"ℝ≥0∞"}
        parts, depth, last = [], 0, 0
        for m in re.finditer(r"[(\[{]|[)\]}]|→(?![^\s])", kind):
            depth += (m[0] in "([{") - (m[0] in ")]}")
            if m[0] == "→" and not depth:
                parts.append(kind[last:m.start()])
                last = m.end()
        parts.append(kind[last:])
        return {_kind(" → ".join(q.strip() for q in parts[given:]))} if given < len(parts) and kind else set()

    def visit(x, env) -> tuple[set[str], list[str]]:
        """What kind of thing it is, if known, and the signs in it that work on things of that same kind."""
        head = x[0]
        if head == "round":
            return visit(x[1], env)
        if head == "name":
            if x[1] in ("π", "Real.pi"):
                return {"ℝ"}, []
            return result(env.get(x[1], ""), 0), []
        if head == "number":
            return set(), []
        if head == "in" and x[1] in _SAME_KIND:
            (a, one), (b, two) = visit(x[3], env), visit(x[4], env)
            return a | b, one + two + ([x[1]] if x[1] in found else [])
        if head == "in" and x[1] in _COMPARED:
            (a, one), (b, two) = visit(x[3], env), visit(x[4], env)
            for sign in one + two:
                found[sign] |= a | b or {"?"}
            return {"Prop"}, []
        if head == "in" and x[1] in ("^", "•"):
            closed(x[4] if x[1] == "^" else x[3], env)
            return visit(x[3] if x[1] == "^" else x[4], env)
        if head == "neg" or head == "abs":
            return visit(x[1], env)
        if head == "post" and x[1] == "⁻¹":
            kind, signs = visit(x[2], env)
            return kind, [*signs, "⁻¹"]
        if head == "post" and x[1] in ("ᵀ", "ᴴ"):  # `Aᵀ`, the matrix the other way round
            kind, signs = visit(x[2], env)
            return kind or {_MATRIX}, signs
        if head == "app":
            for y in x[2]:
                closed(y, env)
            f = x[1]
            while f[0] in ("round", "cast"):
                f = f[-1]
            if f[0] == "name":
                return ({_GIVES[f[1]]} if f[1] in _GIVES else {_MATRIX} if _GIVES_A_MATRIX.fullmatch(f[1]) else
                        result(env.get(f[1], ""), len(x[2]))), []
            closed(f, env)
            return {_MATRIX} if f[0] == "dot" and _GIVES_A_MATRIX.fullmatch(f[2]) else set(), []
        if head == "dot":
            closed(x[1], env)
            return {_GIVES[x[2]]} if x[2] in _GIVES else set(), []
        if head == "norm":
            closed(x[1], env)
            return {{"ₑ": "ℝ≥0∞", "₊": "ℝ≥0"}.get(x[2] if len(x) > 2 else "", "ℝ")}, []
        if head in ("floor", "ceil", "size"):
            closed(x[1], env)
            return {"ℕ" if head == "size" or "₊" in x[2:] else "ℤ"}, []
        if head == "root":
            closed(x[1], env)
            return {"ℝ"}, []
        if head == "big" and x[1][0] in "∑∏":
            inner = within(x[2], env)
            if x[3] is not None:
                closed(x[3], inner)
            return visit(x[4], inner)
        if head in ("lambda", "all", "some", "only", "∀ᵐ", "∀ᶠ", "∃ᶠ") and isinstance(x[1], list):
            inner = within(x[1], env)
            for y in x[2:]:
                if isinstance(y, tuple) and y and isinstance(y[0], str):
                    closed(y, inner)
            return set(), []
        if head == "such":
            closed(x[2], within([x[1]], env))
            return set(), []
        pieces(x[1:], env)
        return set(), []

    def pieces(x, env) -> None:
        """Everything in a part of a formula that has no rule of its own."""
        if isinstance(x, tuple) and x and isinstance(x[0], str) and len(x) > 1 and not isinstance(x[1], int):
            try:
                return closed(x, env)
            except (IndexError, TypeError, AttributeError):
                pass
        if isinstance(x, (tuple, list)):
            for y in x:
                pieces(y, env)

    signs = re.compile(r" [+-] |(?<!/)/(?![/.])|⁻¹(?!')")
    every: dict[str, set[str]] = {sign: set() for sign in found}
    for text in texts:
        text = re.sub(r"\bGal\((?:[^()]|\([^()]*\))*\)", "Gal", " ".join(text.split()))  # `Gal(L/K)` divides nothing
        met = {m.strip() for m in signs.findall(text)}
        if not met:
            continue
        for of in found.values():
            of.clear()
        try:
            closed(read(text), kinds)
        except (Unread, IndexError, TypeError, AttributeError, RecursionError):
            pass
        for sign in met:  # a sign that this did not get to works on something not known
            every[sign] |= found[sign] or {"?"}
    return every


def notes(theorem) -> list[str]:
    """The conventions a reader of this proof has to know, in a fixed order."""
    if theorem.root is None:
        return []
    stated = _COMMENT.sub(" ", theorem.statement)
    texts, kinds, several = {stated}, {}, {}
    for node in theorem.root.walk():
        for goal in node.goals_before + node.goals_after:
            texts.add(goal["target"])
            for h in goal["hyps"]:
                texts.add(h["type"])
                if h.get("value"):
                    texts.add(h["value"])
                if not h.get("isProp"):
                    if kinds.setdefault(h["name"], h["type"]) != h["type"]:  # one name for two things, `x✝` above all
                        several.setdefault(h["name"], {_kind(kinds[h["name"]])}).add(_kind(h["type"]))
                    kinds[h["name"]] = h["type"]
    everything = "\n".join(sorted(texts))
    found = [_NATURAL] if re.search(r"ℕ(?!∞)", everything) else []
    found += [note for sign, needs, note in _CONVENTIONS if sign.search(everything) and (needs is None or needs.search(everything))]
    in_fin = re.search(r"(?m)^\(?Fin \S", "\n".join(kinds.values())) and re.search(r" [+-] ", everything)
    if in_fin or {_BY_ZERO, _BY_ZERO_WITH_INFINITY, _STOPS_AT_ZERO, _INFINITIES, _NOT_INVERTIBLE} & set(found):
        # Which of these is met depends on the kind of number that is divided or subtracted.
        # (The statement itself stands among the goals too, in Lean's words, unless the proof is in pieces.)
        on = _worked_on(texts if theorem.pieces else texts - {stated}, {n: kind for n, kind in kinds.items() if len(several.get(n, "1")) == 1})

        def field(kind: str) -> bool:
            if kind in _NO_FIELD or re.search(r"^Matrix |\[X\]$|ˣ$|[≃→]", kind):
                return False
            return not kinds.get(kind, "").startswith(("Type", "Sort")) or bool(
                re.search(rf"(?:{_FIELD}) {re.escape(kind)}(?![\w'✝])", everything))

        about = {_BY_ZERO: ("/⁻¹", field), _BY_ZERO_WITH_INFINITY: ("/⁻¹", "ℝ≥0∞".__eq__), _INFINITIES: ("+-", "EReal".__eq__),
                 _STOPS_AT_ZERO: ("-", {"ℝ≥0", "ℝ≥0∞"}.__contains__), _NOT_INVERTIBLE: ("⁻¹", lambda kind: kind.startswith("Matrix "))}
        found = [note for note in found if note not in about or any(
            kind == "?" or about[note][1](kind) for sign, met in on.items() if sign in about[note][0] for kind in met)]
        in_fin = "Fin" in on["+"] | on["-"]
    real, complex_ = _powers(everything, {n: kind for n, kind in kinds.items() if n not in several})
    if real:
        found.append(_POWER + (_POWER_TO_INFINITY if re.search(r"ℝ≥0∞|ENNReal", everything) else ""))
    if complex_:
        found.append(_COMPLEX_POWER)
    polynomials = [re.escape(n) for n, kind in kinds.items() if re.fullmatch(r"(?:[^→]*\S)?\[X\]|Polynomial \S[^→]*", kind)]
    if any(re.search(rf"(?:^|[(,=+*∣-] ?){p} / | / {p}(?=\s*(?:$|[),=+*∣%-]))", everything, re.M) for p in polynomials):
        found.append(_QUOTIENT)
    if _THREE_FACTORS.search(everything) and not _ASSOCIATIVE.search(everything):
        found += [_NOT_ASSOCIATIVE % m[1] for m in map(_MULTIPLIES.fullmatch, sorted(set(kinds.values()))) if m]
    if in_fin:
        found.append(_FIN)
    below, extended = everything.count("‖₊"), everything.count("‖ₑ")
    if [everything.count("‖") > 2 * (below + extended), below > 0, extended > 0].count(True) > 1:
        found.append(_NORMS)
    ends = r"(?=\s*(?:$|[),→↔∧∨=]))"
    topologies = [re.escape(n) for n, kind in kinds.items() if kind.startswith("TopologicalSpace ")]
    if re.search(r"[tT]opologicalSpace ≤ |≤ [^\n,→∧]*\.toTopologicalSpace" + ends, everything, re.M) or any(
            re.search(rf"(?:^|[(,→↔∧∨] ?){n} [≤<] |[≤<] {n}{ends}", everything, re.M) for n in topologies):
        found.append(_FINER)
    if any(re.search(rf"(?:^|[(,→↔∧∨] ?){n} [≤<] |[≤<] {n}{ends}", everything, re.M) for n in
           [re.escape(n) + (r" [^\s()]+" if "→" in kind else "") for n, kind in kinds.items() if re.fullmatch(r"(?:.*→ )?ℂ", kind)]):
        found.append(_COMPLEX)
    return found
