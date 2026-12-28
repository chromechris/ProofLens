"""The sentences that say what is given and what is to be proved, written by fixed code.

In the checks of December 2026 every fourth or fifth such sentence a model wrote was wrong: a
condition left out, one variable taken for another, a "monoid" where Lean has a multiplication
and no more. Nothing about them needs a model. Lean's record names everything that is given,
one thing after another, so the sentence is that list, put in words where this file knows
words, in ordinary notation where `formula` can read the formula, and in Lean's own text
where neither is so. Nothing of a line is left out except Lean's own names for things that
have none (`inst✝`, the label of a goal) and universes."""
from __future__ import annotations

import re

from . import formula
from .formula import Unread, Writer, read

# What Lean assumes of an object, with the object it is said of first. "{0} is a group" and
# "{1} is a module over {0}": the numbers count what the condition is applied to.
_SAID = {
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
    "IsAlgClosed": "{0} is algebraically closed",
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
    "ExistsAddOfLE": "whenever one element of {0} is at most another, the other is the first plus some element of {0}",
    "IsFiniteKernel": "the kernel {0} is finite", "IsMarkovKernel": "the kernel {0} is a Markov kernel",
    "SigmaFinite": "{0} is σ-finite", "StandardBorelSpace": "{0} is a standard Borel space",
    "OpensMeasurableSpace": "the open sets of {0} are measurable", "Countable": "{0} is countable", "Infinite": "{0} is infinite",
    "LocallyCompactSpace": "{0} is locally compact", "SecondCountableTopology": "the topology of {0} has a countable basis",
    "Preadditive": "{0} is preadditive", "Abelian": "{0} is abelian", "Linear": "{1} is linear over {0}",
    "HasPullbacks": "{0} has pullbacks", "HasPushouts": "{0} has pushouts", "HasFiniteLimits": "{0} has finite limits",
    "HasFiniteColimits": "{0} has finite colimits", "Epi": "{0} is an epimorphism", "Mono": "{0} is a monomorphism",
    "IsIso": "{0} is an isomorphism", "PreservesFiniteLimits": "{0} preserves finite limits",
    "PreservesFiniteColimits": "{0} preserves finite colimits",
    "Semiring": "{0} is a semiring", "CommSemiring": "{0} is a commutative semiring", "Monoid": "{0} is a monoid",
    "CommMonoid": "{0} is a commutative monoid", "AddMonoid": "{0} is an additive monoid",
    "AddCommMonoid": "{0} is an additive commutative monoid", "AddGroup": "{0} is an additive group",
    "AddCommGroup": "{0} is an additive commutative group", "MonoidWithZero": "{0} is a monoid with zero",
    "CommMonoidWithZero": "{0} is a commutative monoid with zero", "GroupWithZero": "{0} is a group with zero",
    "CommGroupWithZero": "{0} is a commutative group with zero", "DivisionRing": "{0} is a division ring",
    "Semigroup": "{0} is a semigroup", "Mul": "{0} has a multiplication", "Add": "{0} has an addition",
    "Sub": "{0} has a subtraction", "LE": r"{0} has a relation $\le$", "LT": "{0} has a relation $<$",
    "NormedAddTorsor": "{1} is a normed additive torsor for {0}", "AddTorsor": "{1} is an additive torsor for {0}",
    "Zero": "{0} has a zero element", "One": "{0} has an element 1",
    "InvolutiveNeg": "{0} has a negation that gives an element back when applied twice",
    "SMul": "elements of {1} can be multiplied by elements of {0}", "MulAction": "the monoid {0} acts on {1}",
    "Module": "{1} is a module over {0}", "Algebra": "{1} is an algebra over {0}",
    "IsScalarTower": "the actions of {0} on {1}, of {1} on {2} and of {0} on {2} form a scalar tower",
    "SMulCommClass": "multiplying elements of {2} by elements of {0} and of {1} can be done in either order",
    "TopologicalSpace": "{0} is a topological space", "MetricSpace": "{0} is a metric space",
    "PseudoMetricSpace": "{0} is a pseudometric space", "UniformSpace": "{0} is a uniform space",
    "EMetricSpace": "{0} is a metric space in which distances may be infinite",
    "PseudoEMetricSpace": "{0} is a pseudometric space in which distances may be infinite",
    "MeasurableSpace": "{0} is a measurable space",
    "NormedAddCommGroup": "{0} is a normed additive commutative group",
    "SeminormedAddCommGroup": "{0} is a seminormed additive commutative group",
    "NormedSpace": "{1} is a normed space over {0}", "InnerProductSpace": "{1} is an inner product space over {0}",
    "NormedField": "{0} is a normed field", "NontriviallyNormedField": "{0} is a nontrivially normed field",
    "NormedRing": "{0} is a normed ring", "NormedCommRing": "{0} is a normed commutative ring",
    "NormedAlgebra": "{1} is a normed algebra over {0}", "RCLike": "{0} is the field of the real numbers or that of the complex numbers",
    "CStarAlgebra": "{0} is a C*-algebra with unit", "StarOrderedRing": "{0} is a star-ordered ring",
    "T0Space": "{0} is a T0 space", "T1Space": "{0} is a T1 space", "RegularSpace": "{0} is regular as a topological space",
    "NormalSpace": "{0} is normal as a topological space", "T3Space": "{0} is regular and Hausdorff",
    "T4Space": "{0} is normal and Hausdorff",
    "IsTopologicalAddGroup": "{0} is a topological group under addition",
    "ContinuousMul": "multiplication in {0} is continuous", "ContinuousAdd": "addition in {0} is continuous",
    "ContinuousSMul": "multiplying elements of {1} by elements of {0} is continuous",
    "Fintype": "{0} is finite", "DecidableEq": "equality in {0} is decidable",
    "Category": "{0} is a category", "SmallCategory": "{0} is a small category", "Groupoid": "{0} is a groupoid",
    "Quiver": "{0} is a quiver", "HasZeroMorphisms": "{0} has zero morphisms", "ModelCategory": "{0} is a model category",
    "HasLimits": "{0} has limits", "HasColimits": "{0} has colimits", "HasFiniteProducts": "{0} has finite products",
    "HasBinaryProducts": "{0} has binary products", "HasBinaryCoproducts": "{0} has binary coproducts",
    "HasTerminal": "{0} has a terminal object", "HasInitial": "{0} has an initial object",
    "HasEqualizers": "{0} has equalizers", "HasCoequalizers": "{0} has coequalizers",
    "MonoidalCategory": "{0} is a monoidal category",
    "LieRing": "{0} is a Lie ring", "LieAlgebra": "{1} is a Lie algebra over {0}",
    "Lattice": "{0} is a lattice", "DistribLattice": "{0} is a distributive lattice", "CompleteLattice": "{0} is a complete lattice",
    "SemilatticeSup": "{0} is an order in which any two elements have a least upper bound",
    "SemilatticeInf": "{0} is an order in which any two elements have a greatest lower bound",
    "OrderBot": "{0} has a least element", "OrderTop": "{0} has a greatest element",
    "BoundedOrder": "{0} has a least and a greatest element",
    "DenselyOrdered": "whenever one element of {0} is below another, some element lies strictly between them",
    "NoMaxOrder": "{0} has no maximal element", "NoMinOrder": "{0} has no minimal element",
    "ConditionallyCompleteLinearOrder": "{0} is a conditionally complete linear order",
    "Archimedean": "{0} is Archimedean", "IsOrderedRing": "the order of {0} is compatible with its addition and its multiplication",
    "IsStrictOrderedRing": "the order of {0} is strictly compatible with its addition and its multiplication",
    "IsOrderedAddMonoid": "the order of {0} is compatible with its addition",
    "IsOrderedCancelAddMonoid": "the order of {0} is compatible with its addition, and with cancelling in sums",
    "IsOrderedCancelMonoid": "the order of {0} is compatible with its multiplication, and with cancelling in products",
    "NoZeroDivisors": "{0} has no zero divisors", "IsCancelMulZero": "nonzero factors can be cancelled in {0}",
    "Unique": "{0} has exactly one element", "Subsingleton": "{0} has at most one element", "IsEmpty": "{0} is empty",
    # What is said of functions, sets, numbers and measures.
    "Monotone": "{0} is monotone", "Antitone": "{0} is antitone", "StrictMono": "{0} is strictly increasing",
    "StrictAnti": "{0} is strictly decreasing", "Summable": "the family {0} is summable", "HasSum": "the family {0} has the sum {1}",
    "Multipliable": "the family {0} is multipliable", "HasProd": "the family {0} has the product {1}",
    "Function.LeftInverse": "{0} is a left inverse of {1}", "LeftInverse": "{0} is a left inverse of {1}",
    "Function.RightInverse": "{0} is a right inverse of {1}", "RightInverse": "{0} is a right inverse of {1}",
    "Set.InjOn": "{0} is injective on {1}", "InjOn": "{0} is injective on {1}",
    "Set.MapsTo": "{0} maps {1} into {2}", "MapsTo": "{0} maps {1} into {2}",
    "Set.BijOn": "{0} maps {1} bijectively onto {2}", "BijOn": "{0} maps {1} bijectively onto {2}",
    "ContinuousOn": "{0} is continuous on {1}", "ContinuousAt": "{0} is continuous at {1}",
    "DifferentiableAt": "{1} is differentiable at {2} over {0}", "Differentiable": "{1} is differentiable over {0}",
    "DifferentiableOn": "{1} is differentiable on {2} over {0}",
    "AnalyticAt": "{1} is analytic at {2} over {0}", "Convex": "{1} is convex over {0}",
    "MeasurableSet": "{0} is measurable", "NullMeasurableSet": "{0} is measurable up to a set of {1}-measure zero",
    "AEMeasurable": "{0} agrees with a measurable function almost everywhere for {1}",
    "Integrable": "{0} is integrable with respect to {1}",
    "Disjoint": "{0} and {1} are disjoint", "IsCompl": "{0} and {1} are complements of each other",
    "IsUnit": "{0} is a unit", "Irreducible": "{0} is irreducible", "Prime": "{0} is prime", "Nat.Prime": "{0} is prime",
    "IsCoprime": "{0} and {1} are coprime", "Even": "{0} is even", "Odd": "{0} is odd",
    "Periodic": "{0} is periodic with period {1}", "Function.Periodic": "{0} is periodic with period {1}",
    "Antiperiodic": "{0} is antiperiodic with antiperiod {1}", "Function.Antiperiodic": "{0} is antiperiodic with antiperiod {1}",
    "SurjOn": "every element of {2} is the value of {0} at some element of {1}", "IsSelfAdjoint": "{0} is self-adjoint",
    "Set.SurjOn": "every element of {2} is the value of {0} at some element of {1}",
    "Commute": "{0} and {1} commute", "IsOfFinOrder": "{0} has finite order", "OrderTopology": "the topology of {0} is that of its order",
    "IntegrableOn": "{0} is integrable on {1} with respect to {2}", "IsLimit": "{0} is a limit cone", "IsColimit": "{0} is a colimit cocone",
}
# Conditions Lean writes behind the thing, `s.Finite`, `n.Coprime m`.
_BEHIND = {"Finite": "{0} is finite", "Infinite": "{0} is infinite", "Nonempty": "{0} is not empty", "Countable": "{0} is countable",
           "Prime": "{0} is prime", "Coprime": "{0} and {1} are coprime", "IsCartanSubalgebra": "{0} is a Cartan subalgebra",
           "IsPrime": "{0} is prime", "IsMaximal": "{0} is maximal", "Normal": "{0} is normal", "FG": "{0} is finitely generated",
           "Full": "{0} is full", "Faithful": "{0} is faithful", "EssSurj": "{0} is essentially surjective",
           "Additive": "{0} is additive", "IsHaarMeasure": "{0} is a Haar measure", "PosDef": "{0} is positive definite",
           "Monic": "{0} is monic", "Separable": "{0} is separable", "Connected": "{0} is connected", "Subsingleton": "{0} has at most one element"}
# What kind of thing an object is. The rest are said by their notation: x \in M, f : A \to B.
_THINGS = {
    "Set": "a subset of {0}", "Finset": "a finite subset of {0}", "Subgroup": "a subgroup of {0}", "AddSubgroup": "an additive subgroup of {0}",
    "Submonoid": "a submonoid of {0}", "AddSubmonoid": "an additive submonoid of {0}", "Subring": "a subring of {0}",
    "Subsemiring": "a subsemiring of {0}", "Ideal": "an ideal of {0}",
    "Submodule": "a submodule of {1} over {0}", "Subalgebra": "a subalgebra of {1} over {0}", "Filter": "a filter on {0}",
    "Measure": "a measure on {0}", "MeasureTheory.Measure": "a measure on {0}", "List": "a list of elements of {0}",
    "Multiset": "a multiset of elements of {0}", "LieSubalgebra": "a Lie subalgebra of {1} over {0}",
    "LieIdeal": "a Lie ideal of {1} over {0}", "LieSubmodule": "a Lie submodule of {2} over {0} and {1}",
    "Matrix": "a matrix over {2}, with rows indexed by {0} and columns by {1}", "Matroid": "a matroid on {0}",
    "SimpleGraph": "a simple graph on {0}", "Equiv.Perm": "a permutation of {0}", "Perm": "a permutation of {0}",
    "Setoid": "an equivalence relation on {0}",
}
_ARROWS = {"⟶": "a morphism", "→*": "a multiplicative homomorphism", "→+": "an additive homomorphism", "→+*": "a ring homomorphism",
           "→ₗ": "a linear map over {0}", "→L": "a continuous linear map over {0}", "→ₐ": "a homomorphism of algebras over {0}",
           "→ₚ": "a positive linear map over {0}", "→o": "a monotone map", "⥤": "a functor", "≃": "a bijection",
           "≃*": "a multiplicative isomorphism", "≃+": "an additive isomorphism", "≃+*": "a ring isomorphism",
           "≃ₜ": "a homeomorphism", "≃ₗ": "a linear isomorphism over {0}", "≃ₐ": "an isomorphism of algebras over {0}",
           "≃o": "an order isomorphism", "≃ᵢ": "a bijection that keeps distances", "≅": "an isomorphism",
           "↪": "an injective map", "↪o": "an order embedding",
           "→₀": "a function that is zero at all but finitely many places", "⊣": "an adjunction",
           "→*₀": "a multiplicative homomorphism that sends 0 to 0", "≃*₀": "a multiplicative isomorphism that sends 0 to 0"}


def _plural(kind: str) -> str:
    """"a commutative ring" as "commutative rings", "a module over R" as "modules over R"."""
    m = re.match(r"an? (.*?)((?: (?:over|of|on|with|in|under|that)\b| \$|,).*|)$", kind)
    head = m[1]
    if not re.search(r"[a-z]$", head):
        return ""
    head = head[:-1] + "ies" if head.endswith("y") else head[:-2] + "ices" if head.endswith("ix") else head + "s"
    return head + m[2]


def _listing(things: list[str]) -> str:
    return things[0] if len(things) == 1 else ", ".join(things[:-1]) + " and " + things[-1]


class _Speaker:
    """Says Lean's entries of one line. `facts`: "name : type" of those that are statements;
    `local`: every name that stands for something around this goal; `things`: those of them that
    stand for a variable."""

    def __init__(self, facts: set[str], local: set[str], things: set[str] = frozenset()):
        self.facts, self.fact_names = facts, {f.partition(" : ")[0] for f in facts} - set(things)
        self.writer = Writer(local, self.fact_names)
        self.leave: set[str] = set()  # signs: a formula with one of them is left as Lean has it

    def read(self, text: str) -> tuple:
        if any(sign in text for sign in self.leave):
            raise Unread("a sign with two meanings")
        return read(text)

    def maths(self, tree, needs: int = 0) -> str:
        return "$" + self.writer.write(tree, needs) + "$"

    # --- statements

    def applied(self, tree) -> str:
        """`IsOpen s` and its like in words, or ""."""
        tree = self.bare(tree)
        if tree[0] == "app" and tree[1][0] == "name":
            head, args = tree[1][1], tree[2]
        elif tree[0] == "name":
            head, args = tree[1], []
        else:
            return ""
        first, rest = self.writer.split(head)
        if first:
            if len(rest) != 1 or rest[0] not in _BEHIND:
                return ""
            words, args = _BEHIND[rest[0]], [("name", first), *args]
        else:
            head = re.sub(r"^(?:Limits|CategoryTheory|CategoryTheory\.Limits|MeasureTheory|Set|Filter|Topology)\.(?=[A-Z])", "", head) \
                if head not in _SAID else head
            if self.writer.known(head):
                return ""
            if head == "Tendsto" and len(args) == 3:
                return self.limit(*args)
            if head not in _SAID:
                return self.applied(args[0]) if head == "Fact" and len(args) == 1 else ""
            words = _SAID[head]
        if len(args) != len(set(re.findall(r"\{(\d)\}", words))):
            return ""
        return words.format(*(self.maths(a) for a in args))

    def limit(self, f, source, target) -> str:
        """`Tendsto f (𝓝 a) (𝓝 b)`, for the filters whose meaning is plain."""
        def where(tree) -> str:
            tree = self.bare(tree)
            if tree[0] == "name" and tree[1].removeprefix("Filter.") in ("atTop", "atBot") and not self.writer.known(tree[1]):
                return "infinity" if tree[1].endswith("Top") else "minus infinity"
            if tree[0] != "app" or len(tree[2]) != 1:
                return ""
            point = self.maths(tree[2][0])
            if tree[1] == ("name", "𝓝") and not self.writer.known("𝓝"):
                return point
            if tree[1][0] == "side":
                return point + {">": " from above", "<": " from below", "≠": " without being equal to it"}.get(tree[1][1], "") \
                    if tree[1][1] in "><≠" else ""
            return ""
        a, b = where(source), where(target)
        return f"{self.maths(f)} tends to {b} as its argument tends to {a}" if a and b else ""

    def bare(self, tree):
        return self.writer._bare(tree)

    def statement(self, tree) -> str:
        """A statement: in words as far as this file has them, else as a formula."""
        tree = self.bare(tree)
        if said := self.applied(tree):
            return said
        if tree[0] == "app" and tree[1] == ("name", "Fact") and len(tree[2]) == 1:
            return self.statement(tree[2][0])
        if tree[0] == "all":
            # "for every x \in s, f is continuous at x"; without such words the whole is a formula.
            binders, body = tree[1], tree[2]
            if any(how == ":" and self.writer.states(kind) for _, how, kind in binders):
                return self.maths(tree)
            self.writer._enter(binders)
            try:
                inner = self.statement(body)
                if not inner.startswith("$") or not inner.endswith("$") or inner.count("$") > 2:
                    said = _listing([f"${self.writer.member(*b)}$" for b in binders])
                    return f"for all {said}, {inner}"
            finally:
                self.writer._leave()
            return self.maths(tree)
        if tree[0] == "in" and tree[1] in ("↔", "∧") and tree[2] is None:
            a, b = (self.applied(x) for x in tree[3:])
            if a or b:
                a, b = (said or self.whole(x) for said, x in zip((a, b), tree[3:]))
                if a and b:
                    return f"{a} if and only if {b}" if tree[1] == "↔" else f"{a}, and {b}"
        return self.maths(tree)

    def whole(self, tree) -> str:
        """A side of an "and" or an "if and only if" that has no words of its own: only a formula
        whose end is plain to see may stand there."""
        tree = self.bare(tree)
        return self.maths(tree) if tree[0] in ("app", "name", "in") and not self.writer._open(tree, 0) else ""

    # --- what is given

    def entry(self, code: str, elsewhere: str) -> list[tuple[list[str], str, str]]:
        """One entry of the list of what is given, as [(who, "is", what)] or [([], "", clause)]."""
        self.writer.bound = []  # as it was before a formula that was given up half way
        names_, _, rest = code.partition(" : ")
        names = names_.split()
        kind, _, value = rest.partition(" := ")
        instance = all(n.startswith("inst") for n in names)
        if all(f"{n} : {kind}" in self.facts for n in names) and names:
            try:
                return [([], "", self.statement(self.read(kind)))]
            except Unread:
                return [([], "", f"`{kind}`")]
        try:
            tree = ("name", "Type") if _TYPE.fullmatch(kind) else self.bare(self.read(kind))
            is_ = f", namely {self.maths(self.read(value))}" if value else ""
            if kind == "Prop":
                return [([self.maths(("name", n)) for n in names], "is", "a statement" + is_)]
            who = [] if instance else [self.maths(("name", n)) for n in names]
            if tree == ("name", "Type"):
                return [(who, "is", "a set" + is_)]
            structure = self.applied(tree)
            if structure:
                spoken_of = [w for n, w in zip(names, who) if re.search(r"(?<![\w.'])" + re.escape(n) + r"(?![\w'])", elsewhere)]
                return [([], "", structure + (f" (this is written {_listing(spoken_of)})" if spoken_of else "") + is_)]
            if tree[0] == "pi" and (structure := self.family(tree)):
                return [([], "", structure + is_)]
            if instance:
                raise Unread("a structure without words")
            shown = ", ".join(self.writer.symbol(n) for n in names)
            if tree[0] == "app" and tree[1][0] == "name" and tree[1][1] in _THINGS \
                    and len(tree[2]) == len(set(re.findall(r"\{(\d)\}", _THINGS[tree[1][1]]))):
                return [(who, "is", _THINGS[tree[1][1]].format(*(self.maths(a) for a in tree[2])) + is_)]
            if tree[0] == "in" and tree[1] == "→" and _is_type(self.bare(tree[3])):
                if self.bare(tree[4]) == ("name", "Prop") and "Sort" not in kind:
                    return [(who, "is", "a property of sets" + is_)]
                if re.fullmatch(_TYPE.pattern + " → " + _TYPE.pattern, kind) and "Sort" not in kind:
                    return [(who, "is", "an assignment of a set to each set" + is_)]
            if tree[0] == "in" and _speaks_of_types(tree[3]):
                raise Unread("a function of sets")  # P : Type u → Sort v
            if tree[0] == "in" and tree[1] in ("⥤", "→") and _is_type(self.bare(tree[4])):
                if tree[1] == "⥤":
                    return [(who, "is", f"a functor from {self.maths(tree[3])} to the category of sets" + is_)]
                if not self.bare(tree[3])[0] == "pi":
                    return [(who, "is", f"a family of sets, one for each element of {self.maths(tree[3])}" + is_)]
            if tree[0] == "in" and tree[1] in _ARROWS:
                arrow = {"≅": r"\cong", "⊣": r"\dashv", "↪": r"\hookrightarrow", "↪o": r"\hookrightarrow"}.get(
                    tree[1], r"\simeq" if tree[1][0] == "≃" else r"\to")
                own, left, right = formula.INFIX[tree[1]]
                typed = f"${shown} : {self.writer.write(tree[3], left)} {arrow} {self.writer.write(tree[4], max(right, own + 1))}$"
                over = self.maths(tree[2]) if tree[2] else ""
                return [([typed], "is" if len(names) == 1 else "are each", _ARROWS[tree[1]].format(over) + is_)]
            if tree[0] == "in" and tree[1] == "→" and self.bare(tree[4]) == ("name", "Prop"):
                return [(who, "is", f"a property of elements of {self.maths(tree[3])}" + is_)]
            if tree[0] == "in" and tree[1] == "→" and (then := self.bare(tree[4]))[:2] == ("in", "→") \
                    and self.bare(then[4]) == ("name", "Prop") and not _speaks_of_types(then[3]):
                one, two = self.maths(tree[3]), self.maths(then[3])
                return [(who, "is", (f"a relation on {one}" if one == two else f"a relation between elements of {one} and of {two}") + is_)]
            if _speaks_of_types(tree):
                raise Unread("Type")
            if tree[0] == "in" and tree[1] == "→":
                return [([], "", f"${shown} : {self.writer.write(tree)}$" + is_)]
            return [([], "", f"${shown} \\in {self.writer.write(tree, 51)}$" + is_)]
        except Unread:
            return [([], "", f"`{code}`" if not instance else f"`{kind}`")]

    def family(self, tree) -> str:
        """`(i : ι) → Group (G i)`: "for all i, G(i) is a group"; "" without words for the structure."""
        binders, body = tree[1], self.bare(tree[2])
        if self.writer.states(binders[0][2]):
            return ""
        self.writer._enter(binders)
        try:
            inner = self.family(body) if body[0] == "pi" else self.applied(body)
            return f"for all ${self.writer.member(*binders[0])}$, {inner}" if inner else ""
        finally:
            self.writer._leave()

    def given(self, codes: list[str], elsewhere: str) -> str:
        """Everything a goal gives, in Lean's order, with neighbours of one kind said together.
        `elsewhere`: the rest of the line, where a name that a structure has may be used."""
        said: list[tuple[list[str], str, str]] = []
        elsewhere = " ".join(c for c in _codes(elsewhere) if c not in codes)
        for i, code in enumerate(codes):
            others = " ".join([*codes[:i], *codes[i + 1:], elsewhere])
            said += self.entry(code, others)
        # "$\alpha$ is a set" says nothing where something more is said of the same thing.
        more = {w for who, _, what in said for w in who if what != "a set"} | {
            m[0] for who, _, clause in said if not who for m in [re.match(r"\$[^$]*\$(?= is an? )", clause)] if m}
        parts: list[tuple[list[str], str, str]] = []
        for who, verb, what in said:
            if what == "a set":
                who = [w for w in who if w not in more]
                if not who:
                    continue
            if not who:
                m = re.fullmatch(r"(\$[^$]*\$) is (an? .*)", what)
                if m:
                    who, verb, what = [m[1]], "is", m[2]
            if parts and who and parts[-1][0] and parts[-1][1:] == (verb, what) and ", namely" not in what:
                parts[-1][0].extend(who)
                continue
            parts.append((list(who), verb, what))
        clauses = []
        for who, verb, what in parts:
            if not who:
                clauses.append(what)
            elif len(who) == 1 or not _plural(what):
                clauses += [f"{w} {verb} {what}" for w in who]
            else:
                clauses.append(f"{_listing(who)} are {_plural(what)}")
        return "; ".join(clauses[:-1]) + "; and " + clauses[-1] if len(clauses) > 1 else clauses[0]

    def quoted(self, code: str) -> str:
        """A formula, or `name : type`, quoted in a sentence of the Exact reading."""
        names, colon, kind = code.partition(" : ")
        if colon and re.fullmatch(r"[^\s()∀∃{}]+(?: [^\s()∀∃{}]+)*", names):
            return self.given([code], "")
        self.writer.bound = []
        try:
            return self.statement(self.read(code))
        except Unread:
            return f"`{code}`"


    def short(self, code: str) -> str:
        """The same as a formula and nothing but a formula, to stand in the middle of a sentence:
        "replaces the claim $...$ by $...$"."""
        names, colon, kind = code.partition(" : ")
        self.writer.bound = []
        try:
            if not colon or not re.fullmatch(r"[^\s()∀∃{}]+(?: [^\s()∀∃{}]+)*", names):
                return self.maths(self.read(code))
            tree = self.read(kind.partition(" := ")[0])
            if names.startswith("inst") or all(f"{n} : {kind}" in self.facts for n in names.split()):
                return self.maths(tree)
            if _speaks_of_types(tree):
                raise Unread("Type")
            return f"${self.writer.member(names.split(), ':', tree)}$"
        except Unread:
            return f"`{code}`"


# `Type`, `Type u`, `Type (max u v)`: the whole of it. `Type u → Type u` is no set.
_TYPE = re.compile(r"(?:Type|Sort)(?: (?:[^\s()→]+|\((?:[^()→]|\([^()→]*\))*\)))?")


def _is_type(tree) -> bool:
    return tree in (("name", "Type"), ("name", "Sort")) or tree[0] == "app" and _is_type(tree[1])


def _speaks_of_types(tree) -> bool:
    if isinstance(tree, tuple) and tree[:1] == ("name",):
        return tree[1] in ("Type", "Sort", "Prop")
    return isinstance(tree, (tuple, list)) and any(_speaks_of_types(t) for t in tree)


# --- the sentence -----------------------------------------------------------------------------------

_CODES = r"((?:`[^`]*`(?:, )?)+)"
_LABEL = re.compile(r"(?:\(inside the step of line \d+\) )?(?:The goal Lean labels `[^`]*`\. |Case `[^`]*`\. )?")
_GIVEN = re.compile(r"(Given |Besides what the proof started with: |New here: )" + _CODES + r"\. ")
_AGAIN = re.compile(r"The (`[^`]*`(?:, `[^`]*`)*) here (is a new variable, brought in by this case; it is not the earlier (`[^`]*`)"
                    r"|are new variables, brought in by this case; they are not the earlier ones)\. ")
_GONE = re.compile(r"No longer available: " + _CODES + r"\. ")
_RENAMED = re.compile(r"The earlier (`[^`]*` is now shown as `[^`]*`(?:, the earlier `[^`]*` is now shown as `[^`]*`)*)\. ")
_PROVE = re.compile(r"To prove: `([^`]*)`\.")
_GIVE = re.compile(r"To give: an element of `([^`]*)` \(this goal asks for an object, not for the proof of a statement\)\.")
_FOCUS = re.compile(r"In focus, inside `conv`: `([^`]*)`\. ?")
_WHOLE = re.compile(r"This step as a whole (.*?)\. Below are the (?:tactic )?steps written inside it"
                    r"(?:, each block with the goal Lean records for it)?\.", re.S)
_NOW = {"Given ": "What is given: ", "New here: ": "New here: ",
        "Besides what the proof started with: ": "Known here, besides what the proof started with: "}


# The notes the Exact reading has on Lean's notation speak of its signs; here is ordinary notation.
_NOTES = [
    (re.compile(r"A `/` between natural numbers, here and below, rounds down \(`7 / 2 = 3`\)\."),
     "Division of natural numbers rounds down, here and below, also where it is written as a fraction: $7 / 2$ is $3$."),
    (re.compile(r"A `/` between integers, here and below, gives an integer \(it rounds\)\."),
     "Division of integers gives an integer (it rounds), here and below, also where it is written as a fraction."),
    (re.compile(r"A `-` between natural numbers, here and below, stops at 0 \(`2 - 5 = 0`\)\."),
     "Subtraction of natural numbers stops at 0, here and below: $2 - 5$ is $0$."),
    # Said in words already: "f tends to 0 as its argument tends to infinity".
    (re.compile(r"`Tendsto [^`]*` means that [^`]*(?:`[^`]*`[^`]*)*? as its argument tends to (?:minus infinity|infinity|`[^`]*`)\. ?"), ""),
]


def _note(speaker: _Speaker, text: str, before: str) -> str:
    """What stands after the claim, on the notation or on the steps, for a reader of formulas."""
    text = _unlabelled(speaker, text)
    for lean, ordinary in _NOTES:
        if ordinary or "Tendsto" not in before:
            text = lean.sub(lambda _: ordinary, text)
    if re.fullmatch(r"(?:.* )?Notation:\s*", text):
        text = text.rpartition("Notation:")[0]
    keep = "Tendsto" in before  # then its note has to have the sign it explains
    return re.sub(r"`([^`]*)`", lambda c: c[0] if keep and c[1].startswith("Tendsto ") else speaker.short(c[1]), text).strip()


def _codes(text: str) -> list[str]:
    return re.findall(r"`([^`]*)`", text)


def _for_lean_reader(line: str) -> str:
    """The line as it is, with the structures written the way Lean's own source writes them:
    `[Group G]` and not `inst✝³ : Group G`."""
    line = re.sub(r"^\(inside the step of line \d+\) ", "", line)
    line = re.sub(r"`inst(?:'+|✝[⁰¹²³⁴⁵⁶⁷⁸⁹]*)? : ([^`]+)`", r"`[\1]`", line)
    return line.replace("To prove: `", "The goal is `", 1).strip()


def _phrases(effect: str) -> list[str]:
    """What a step does, "adds ...; the claim is unchanged", cut at the signs between."""
    return [p for p in re.findall(r"(?:`[^`]*`|[^`;]|;(?! ))+", effect) if p.strip()]


def _unlabelled(speaker: _Speaker, text: str) -> str:
    """The text without the labels of goals and the names of facts, which this reader is not told."""
    text = re.sub(r" \(the goal labelled [^()\s]+\)(?=:)|the goal labelled [^\s:]+: ", "", text)
    names = {f.partition(" : ")[0] for f in speaker.facts}
    text = re.sub(r"(known fact) `[^`]*` from (`[^`]*`) to", r"\1 \2 to", text)
    return re.sub(r"[;,] the earlier `([^`]*)` is now shown as `([^`]*)`", lambda m: "" if names & {m[1], m[2]} else m[0], text)


def _as_a_whole(speaker: _Speaker, effect: str) -> list[str]:
    """What a step with steps of its own does, a sentence for each thing."""
    put = lambda text: re.sub(r"`([^`]*)`", lambda c: speaker.short(c[1]), text)
    if effect.startswith("splits "):
        return [f"This part {put(_unlabelled(speaker, effect)).replace('splits this into', 'splits the goal into', 1)}."]
    said = []
    for phrase in map(str.strip, _phrases(effect)):
        if m := re.fullmatch(r"introduces " + _CODES, phrase):
            said.append(f"This part brings in: {speaker.given(_codes(m[1]), effect)}.")
        elif m := re.fullmatch(r"adds the known facts? " + _CODES, phrase):
            codes = _codes(m[1])
            said.append("This part adds the known fact" + (" that " if len(codes) == 1 else "s: ") + speaker.given(codes, "") + ".")
        elif m := re.fullmatch(r"changes the known fact `[^`]*` from (`[^`]*`) to (`[^`]*`)", phrase):
            said.append(f"This part replaces the known fact {put(m[1])} by {put(m[2])}.")
        elif m := re.fullmatch(r"replaces the claim (`[^`]*`) by (`[^`]*`)(?: \(a backward step.*\))?", phrase):
            said.append(f"This part replaces the claim {put(m[1])} by {put(m[2])}, which it now suffices to prove.")
        elif m := re.fullmatch(r"(?:, )?the earlier `([^`]*)` is now shown as `([^`]*)`", phrase):
            if m[1] not in speaker.fact_names:  # the reader is not told the names of facts
                said.append(f"The earlier {speaker.short(m[1])} is now written {speaker.short(m[2])}.")
        elif re.match(r"[a-z]+s ", phrase):
            said.append(f"This part {put(phrase)}.")
        else:
            said.append(put(phrase[:1].upper() + phrase[1:]) + ".")
    return said


def sentence(line: str, audience: str, facts: set[str], local: set[str], things: set[str] = frozenset()) -> str:
    """What a line that states a goal says, for one reader. `line`: as the sheet shows it, with
    primes for daggers; `facts`: "name : type" of every statement known around it; `local`: the
    names of everything known around it, `things`: those of variables."""
    if audience == "lean_learner":
        return _for_lean_reader(line)
    speaker = _Speaker(facts, local, things)
    # Where one `/` of the line rounds and another does not, only Lean's text tells them apart.
    speaker.leave = {m for m in re.findall(r"Not every `(.)` (?:here|in this part) is of that kind", line)}
    rest, said = line[_LABEL.match(line).end():], []
    if m := _WHOLE.match(rest):
        said += _as_a_whole(speaker, m[1]) + ["Its steps are set out below."]
        rest = rest[m.end():]
        if rest.strip():
            said.append(_note(speaker, rest.strip(), " ".join(said)))
        return " ".join(filter(None, said))
    known: list[str] = []
    if m := _GIVEN.match(rest):
        known = _codes(m[2])
        said.append(_NOW[m[1]] + speaker.given(_codes(m[2]), rest[m.end():]) + ".")
        rest = rest[m.end():]
    lost = _GONE.search(rest)
    # A name that stands for one thing among what is known and for another among what is gone.
    both = {n for c in known if c not in facts for n in c.partition(" : ")[0].split()} \
        & {n for c in (_codes(lost[1]) if lost else []) if c not in facts for n in c.partition(" : ")[0].split()}
    again = _AGAIN.match(rest)
    twice = [c for c in _codes(again[1]) if c not in speaker.fact_names] if again else []
    twice += sorted(n for n in both if n not in twice and not n.startswith("inst"))
    if twice:  # (the reader is not told the names of facts)
        new = [speaker.short(c) for c in twice]
        said.append(f"The {new[0]} here is new; it is not the earlier {new[0]}." if len(new) == 1
                    else f"The {_listing(new)} here are new; they are not the earlier ones.")
    if again:
        rest = rest[again.end():]
    if m := _GONE.match(rest):
        # A fact that only changed its name is still there for a reader who is not told the names.
        still = {c.partition(" : ")[2] for c in known if c in speaker.facts}
        gone = [c for c in _codes(m[1]) if not (c in speaker.facts and c.partition(" : ")[2] in still)]
        if gone:
            old = [speaker.short(n) for n in twice if any(re.search(r"(?<![\w.'])" + re.escape(n) + r"(?![\w'])", c) for c in gone)]
            meant = f", where {_listing(old)} still {'means' if len(old) == 1 else 'mean'} the earlier {'one' if len(old) == 1 else 'ones'}" if old else ""
            said.append(f"No longer available{meant}: " + speaker.given(gone, rest[m.end():]) + ".")
        rest = rest[m.end():]
    if m := _RENAMED.match(rest):
        names = _codes(m[1])
        pairs = [(a, b) for a, b in zip(names[::2], names[1::2]) if not {a, b} & {f.partition(" : ")[0] for f in facts}]
        if pairs:  # (the reader is not told the names of facts)
            said.append("The earlier " + ", the earlier ".join(
                f"{speaker.short(a)} is now written {speaker.short(b)}" for a, b in pairs) + ".")
        rest = rest[m.end():]
    if m := _FOCUS.match(rest):
        said.append(f"The expression in focus: {speaker.short(m[1])}.")
        rest = rest[m.end():]
    elif m := _PROVE.match(rest):
        said.append(f"To prove: {speaker.quoted(m[1])}.")
        rest = rest[m.end():]
    elif m := _GIVE.match(rest):
        said.append(f"To be given: an element of {speaker.short(m[1])}.")
        rest = rest[m.end():]
    if rest.strip():  # a note on the notation, or on what the steps inside prove
        said.append(_note(speaker, rest.strip(), " ".join(said)))
    return " ".join(filter(None, said))
