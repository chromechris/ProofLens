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

# (what in Lean's text calls for the note, what else must occur there or "", the note)
_FIELD = r"ℝ|ℂ|ℚ|\w*Field\b|DivisionRing|GroupWithZero|DivisionSemiring|RCLike"
_DIVIDED = r"⁻¹(?!')|(?<!/)/(?![/.])(?! ?[1-9])"  # by something that is not plainly another number than 0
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
    (r"∫(?!⁻)|∮|𝔼\[", "", r"An integral is $0$ if the function is not integrable. Integrable means here that the function is measurable, up "
                         r"to a set of measure $0$, and that the integral of its norm is finite; so an integral that converges only as an improper one is $0$ too."),
    (r"[^\W_]\[[^\[\]{}]*\|[^\[\]{}|]*\]", "MeasurableSpace", r"A conditional expectation is $0$ if the function is not integrable, if the "
     r"smaller σ-algebra is not contained in the given one, or if the measure is not σ-finite on it."),
    (r"\w⁻\[|condLExp", "", r"A conditional expectation of a function with values in $[0, \infty]$ is $0$ if the smaller σ-algebra is not contained in "
     r"the given one, or if the measure is not σ-finite on it."),
    (_DIVIDED, _FIELD, r"Dividing by $0$ gives a value: $x / 0 = 0$ and $0^{-1} = 0$ in every field, the real numbers among them."),
    (_DIVIDED, r"ℝ≥0∞|ENNReal", r"In $[0, \infty]$, $x / 0 = \infty$ for $x \ne 0$, while $0 / 0 = 0$ and $\infty / \infty = 0$."),
    (r" - ", r"ℝ≥0|E?NNReal", r"Among the numbers from $0$ on, with or without $\infty$ (Lean's `ℝ≥0` and `ℝ≥0∞`), a difference stops at $0$: "
                             r"$x - y = 0$ for $x \le y$, also for $x = y = \infty$."),
    (r" [+-] ", r"(?<!\w)EReal", r"In $[-\infty, \infty]$, $\infty + (-\infty) = -\infty$, and so $\infty - \infty = -\infty$."),
    (r"(?<!/)/(?!/)", r"\w\[X\]|Polynomial", r"The quotient of two polynomials, where it is itself a polynomial and not a rational function, is the quotient without the remainder."),
    (r"[/%]ₘ", "", r"Dividing by a polynomial that is not monic with Lean's `/ₘ` and `%ₘ` gives the quotient $0$, and all of the dividend as the remainder."),
    (r"[⌋⌉]₊", "", r"$\lfloor x \rfloor_{+}$ and $\lceil x \rceil_{+}$ are $x$ rounded down and up to a natural number, and $0$ for $x < 0$."),
    (r"⟫_(?!ℝ)", "", r"The inner product $\langle x, y \rangle$ is linear in $y$; in $x$ it is conjugate-linear. Many texts have it the other way round."),
    (r"∠|InnerProductGeometry\.angle", "", r"An angle without orientation is, where one of its sides has length $0$, $\pi / 2$."),
    (r"⁻¹(?!')", r"(?<![\w.])Matrix(?![\w.])", r"The inverse $A^{-1}$ of a square matrix is the zero matrix if $A$ is not invertible."),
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
_FIN = r"Going past the end starts again at 0 in Lean's `Fin n`, the numbers $0, \ldots, n - 1$: sums there are taken modulo $n$."
_POWER = (r"A real power of a negative number has a value: $x^y = e^{y \log |x|} \cos(\pi y)$ for $x < 0$. Also $0^0 = 1$, and $0^y = 0$ "
          r"for every other $y$, the negative ones among them.")
_FINER = (r"Between topologies on the same set, $\le$ means finer: $s \le t$ says that every set that is open for $t$ is open for $s$.")
_COMPLEX = (r"Between complex numbers, $z \le w$ says that the imaginary parts are equal and the real part of $z$ is at most that of $w$; "
            r"$z < w$ likewise.")
_NAME = r"(?<![\w.'↑])%s(?![\w'])"  # ↑i is no longer in Fin n
_COMMENT = re.compile(r"/-.*?-/|--[^\n]*", re.S)
# What stands before the notes, wherever they are shown.
_NATURAL = r"The natural numbers $\mathbb{N}$ begin with $0$."
HEAD = "In Lean every formula has a value, also where a formula on paper has none. In this proof:"


def notes(theorem) -> list[str]:
    """The conventions a reader of this proof has to know, in a fixed order."""
    if theorem.root is None:
        return []
    texts, kinds = {_COMMENT.sub(" ", theorem.statement)}, {}
    for node in theorem.root.walk():
        for goal in node.goals_before + node.goals_after:
            texts.add(goal["target"])
            for h in goal["hyps"]:
                texts.add(h["type"])
                if h.get("value"):
                    texts.add(h["value"])
                if not h.get("isProp"):
                    kinds[h["name"]] = h["type"]
    everything = "\n".join(sorted(texts))
    found = [_NATURAL] if re.search(r"ℕ(?!∞)", everything) else []
    found += [note for sign, needs, note in _CONVENTIONS if sign.search(everything) and (needs is None or needs.search(everything))]
    reals = [n for n, kind in kinds.items() if kind == "ℝ"]
    if any(re.search(r"\^ \(?-?" + _NAME % re.escape(n), everything) for n in reals) or re.search(r"\^ \(-?1 / |: ℝ\) \^ \(.*: ℝ\)", everything):
        found.append(_POWER)
    if any(re.search(_NAME % re.escape(n) + r" [+-] |[+-] " + _NAME % re.escape(n), everything)
           for n, kind in kinds.items() if re.fullmatch(r"Fin \S.*", kind) and "→" not in kind):
        found.append(_FIN)
    ends = r"(?=\s*(?:$|[),→↔∧∨=]))"
    topologies = [re.escape(n) for n, kind in kinds.items() if kind.startswith("TopologicalSpace ")]
    if re.search(r"[tT]opologicalSpace ≤ |≤ [^\n,→∧]*\.toTopologicalSpace" + ends, everything, re.M) or any(
            re.search(rf"(?:^|[(,→↔∧∨] ?){n} [≤<] |[≤<] {n}{ends}", everything, re.M) for n in topologies):
        found.append(_FINER)
    if any(re.search(rf"(?:^|[(,→↔∧∨] ?){n} [≤<] |[≤<] {n}{ends}", everything, re.M) for n in
           [re.escape(n) + (r" [^\s()]+" if "→" in kind else "") for n, kind in kinds.items() if re.fullmatch(r"(?:.*→ )?ℂ", kind)]):
        found.append(_COMPLEX)
    return found
