"""What Mathlib's conditions, structures and kinds of things are called in words.

Every entry was written after reading what the name means in Lean's own library, and holds for
each thing there that can be shown under it with so many arguments. A name that means one thing
here and another there has no entry: a formula with it stays in Lean's text."""
from __future__ import annotations

import re

# What Lean assumes of an object, with the object it is said of first. "{0} is a group" and
# "{1} is a module over {0}": the numbers count what the condition is applied to.
_HAAR = "{0} is a left Haar measure (it is not said to be regular)"
SAID = {
    "ObjectProperty.Small": "the objects with the property {0} form a small collection",
    "ObjectProperty.EssentiallySmall": "up to isomorphism, the objects with the property {0} form a small collection",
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
    "UniqueFactorizationMonoid": "nonzero factors can be cancelled in {0}, and every nonzero element is a unit times a product of primes, in essentially one way",
    "ExistsAddOfLE": "whenever one element of {0} is at most another, the other is the first plus some element of {0}",
    "IsFiniteKernel": "the kernel {0} is finite: its total masses have a common finite bound", "IsMarkovKernel": "the kernel {0} is a Markov kernel",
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
    "Archimedean": "{0} is Archimedean", "IsOrderedRing": r"in {0}, $0 \le 1$, and $\le$ is kept when an element is added and when both sides are multiplied by an element $\ge 0$",
    "IsStrictOrderedRing": r"in {0}, $0 < 1$, and strict inequalities are kept when an element is added and when both sides are multiplied by an element $> 0$",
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
    "IsCoprime": "some multiple of {0} and some multiple of {1} add up to 1", "Even": "{0} is even", "Odd": "{0} is odd",
    "Periodic": "{0} is periodic with period {1}", "Function.Periodic": "{0} is periodic with period {1}",
    "Antiperiodic": "{0} is antiperiodic with antiperiod {1}", "Function.Antiperiodic": "{0} is antiperiodic with antiperiod {1}",
    "SurjOn": "every element of {2} is the value of {0} at some element of {1}", "IsSelfAdjoint": "{0} is self-adjoint",
    "Set.SurjOn": "every element of {2} is the value of {0} at some element of {1}",
    "Commute": "{0} and {1} commute", "IsOfFinOrder": "{0} has finite order", "OrderTopology": "the topology of {0} is that of its order",
    "IntegrableOn": "{0} is integrable on {1} with respect to {2}", "IsLimit": "{0} is a limit cone", "IsColimit": "{0} is a colimit cocone",
    # Weaker and stronger algebraic structures.
    "Inhabited": "{0} has a chosen element",
    "MulOneClass": "{0} has a multiplication with a unit 1", "AddZeroClass": "{0} has an addition with a neutral element 0",
    "NonUnitalNonAssocSemiring": "{0} is a semiring in which multiplication need not be associative or have a unit",
    "NonAssocSemiring": "{0} is a semiring in which multiplication need not be associative",
    "NonUnitalSemiring": "{0} is a semiring that need not have a unit",
    "NonUnitalCommSemiring": "{0} is a commutative semiring that need not have a unit",
    "NonUnitalNonAssocRing": "{0} is a ring in which multiplication need not be associative or have a unit",
    "NonAssocRing": "{0} is a ring in which multiplication need not be associative",
    "NonUnitalRing": "{0} is a ring that need not have a unit",
    "NonUnitalCommRing": "{0} is a commutative ring that need not have a unit",
    "DivisionSemiring": "{0} is a division semiring", "Semifield": "{0} is a semifield",
    "AddMonoidWithOne": "{0} is an additive monoid with an element 1",
    "AddCommMonoidWithOne": "{0} is an additive commutative monoid with an element 1",
    "AddGroupWithOne": "{0} is an additive group with an element 1",
    "AddCommGroupWithOne": "{0} is an additive commutative group with an element 1",
    "MulZeroClass": "{0} has a multiplication and an element 0 with which every product is 0",
    "MulZeroOneClass": "{0} has a multiplication with a unit 1 and an element 0 with which every product is 0",
    "CommSemigroup": "{0} is a commutative semigroup", "AddSemigroup": "{0} is an additive semigroup",
    "AddCommSemigroup": "{0} is an additive commutative semigroup",
    "CommMagma": "{0} has a commutative multiplication", "AddCommMagma": "{0} has a commutative addition",
    "CancelMonoid": "{0} is a monoid with cancellation", "CancelCommMonoid": "{0} is a commutative monoid with cancellation",
    "AddCancelMonoid": "{0} is an additive monoid with cancellation",
    "AddCancelCommMonoid": "{0} is an additive commutative monoid with cancellation",
    "DivInvMonoid": "{0} is a monoid with an operation written as an inverse, and with division as multiplication by it",
    "SubNegMonoid": "{0} is an additive monoid with an operation written as a negative, and with subtraction as addition of it",
    "DivisionMonoid": "{0} is a division monoid", "DivisionCommMonoid": "{0} is a commutative division monoid",
    "SubtractionMonoid": "{0} is a subtraction monoid", "SubtractionCommMonoid": "{0} is a commutative subtraction monoid",
    "InvolutiveInv": "inverting an element of {0} twice gives it back",
    "InvOneClass": "the inverse of 1 in {0} is 1", "NegZeroClass": "the negative of 0 in {0} is 0",
    "HasDistribNeg": "{0} has a negation that undoes itself and can be moved out of products",
    "Inv": "{0} has an operation written as an inverse", "Neg": "{0} has a negation", "Div": "{0} has a division",
    "Star": "{0} has an operation written as a star", "Bot": r"{0} has an element written $\bot$", "Top": r"{0} has an element written $\top$",
    "Max": "{0} has an operation called the maximum of two elements", "Min": "{0} has an operation called the minimum of two elements",
    "Norm": "each element of {0} has a norm, a real number",
    "NatCast": "natural numbers can be read as elements of {0}", "IntCast": "integers can be read as elements of {0}",
    "Pow": "elements of {0} can be raised to powers in {1}", "VAdd": "elements of {0} can be added to elements of {1}",
    "IsMulCommutative": "multiplication in {0} is commutative", "IsAddCommutative": "addition in {0} is commutative",
    "IsLeftCancelMul": "equal factors on the left can be cancelled in {0}", "IsRightCancelMul": "equal factors on the right can be cancelled in {0}",
    "IsCancelMul": "equal factors can be cancelled in {0}", "IsCancelAdd": "equal summands can be cancelled in {0}",
    "IsLeftCancelAdd": "equal summands on the left can be cancelled in {0}",
    "IsRightCancelAdd": "equal summands on the right can be cancelled in {0}",
    "IsLeftCancelMulZero": "equal nonzero factors on the left can be cancelled in {0}",
    "IsRightCancelMulZero": "equal nonzero factors on the right can be cancelled in {0}",
    "Invertible": "{0} is invertible", "Module.Invertible": "{1} is an invertible module over {0}",
    "Decidable": "the truth of {0} is decidable", "DecidablePred": "the property {0} is decidable", "DecidableRel": "the relation {0} is decidable",
    "DecidableLE": r"the relation $\le$ on {0} is decidable", "DecidableLT": "the relation $<$ on {0} is decidable",
    "Encodable": "{0} is countable, with a chosen numbering of its elements",
    "Denumerable": "{0} has a chosen bijection with the natural numbers",
    "Small": "{0} is small", "AtLeastTwo": "{0} is at least 2", "Nat.AtLeastTwo": "{0} is at least 2",
    # Sets of homomorphisms and of subsets.
    "FunLike": "the elements of {0} are functions from {1} to {2}", "EquivLike": "the elements of {0} are bijections from {1} to {2}",
    "OneHomClass": "the elements of {0} are maps from {1} to {2} that send 1 to 1",
    "ZeroHomClass": "the elements of {0} are maps from {1} to {2} that send 0 to 0",
    "MulHomClass": "the elements of {0} are maps from {1} to {2} that respect products",
    "AddHomClass": "the elements of {0} are maps from {1} to {2} that respect sums",
    "MonoidHomClass": "the elements of {0} are monoid homomorphisms from {1} to {2}",
    "AddMonoidHomClass": "the elements of {0} are additive homomorphisms from {1} to {2}",
    "MonoidWithZeroHomClass": "the elements of {0} are monoid homomorphisms from {1} to {2} that send 0 to 0",
    "RingHomClass": "the elements of {0} are ring homomorphisms from {1} to {2}",
    "NonUnitalRingHomClass": "the elements of {0} are maps from {1} to {2} that respect sums, products and 0",
    "AlgHomClass": "the elements of {0} are homomorphisms of algebras over {1} from {2} to {3}",
    "LinearMapClass": "the elements of {0} are linear maps over {1} from {2} to {3}",
    "ContinuousMapClass": "the elements of {0} are continuous maps from {1} to {2}",
    "OrderHomClass": "the elements of {0} are monotone maps from {1} to {2}",
    "StarHomClass": "the elements of {0} are maps from {1} to {2} that respect the star",
    "MulEquivClass": "the elements of {0} are multiplicative isomorphisms from {1} to {2}",
    "AddEquivClass": "the elements of {0} are additive isomorphisms from {1} to {2}",
    "RingEquivClass": "the elements of {0} are ring isomorphisms from {1} to {2}",
    "SetLike": "each element of {0} stands for a subset of {1}",
    "MulMemClass": "the elements of {0} are subsets of {1} closed under multiplication",
    "AddMemClass": "the elements of {0} are subsets of {1} closed under addition",
    "OneMemClass": "the elements of {0} are subsets of {1} that contain 1", "ZeroMemClass": "the elements of {0} are subsets of {1} that contain 0",
    "NegMemClass": "the elements of {0} are subsets of {1} closed under negation",
    "InvMemClass": "the elements of {0} are subsets of {1} closed under inverses",
    "SMulMemClass": "the elements of {0} are subsets of {2} closed under multiplication by elements of {1}",
    "SubmonoidClass": "the elements of {0} are submonoids of {1}", "AddSubmonoidClass": "the elements of {0} are additive submonoids of {1}",
    "SubgroupClass": "the elements of {0} are subgroups of {1}", "AddSubgroupClass": "the elements of {0} are additive subgroups of {1}",
    "SubringClass": "the elements of {0} are subrings of {1}", "SubsemiringClass": "the elements of {0} are subsemirings of {1}",
    # Actions, modules and algebras.
    "FaithfulSMul": "different elements of {0} act differently on {1}",
    "DistribMulAction": "the monoid {0} acts on {1} by additive homomorphisms",
    "MulDistribMulAction": "the monoid {0} acts on {1} by multiplicative homomorphisms",
    "MulSemiringAction": "the monoid {0} acts on {1} by semiring homomorphisms",
    "AddAction": "the additive monoid {0} acts on {1}",
    "DistribSMul": "multiplying elements of {1} by an element of {0} respects sums and 0",
    "SMulZeroClass": "an element of {0} times the 0 of {1} is 0",
    "SMulWithZero": "an element of {0} times one of {1} is 0 whenever either of them is 0",
    "MulActionWithZero": "the monoid {0} acts on {1}, and an element of {0} times one of {1} is 0 whenever either of them is 0",
    "IsCentralScalar": "elements of {0} multiply those of {1} on the left and on the right in the same way",
    "IsPretransitive": "the action of {0} on {1} takes any element to any other",
    "MulAction.IsPretransitive": "the action of {0} on {1} takes any element to any other",
    "AddAction.IsPretransitive": "the action of {0} on {1} takes any element to any other",
    "Module.IsTorsionFree": "{1} is a torsion-free module over {0}", "IsTorsionFree": "{1} is a torsion-free module over {0}",
    "Module.Projective": "{1} is a projective module over {0}", "Projective": "{0} is projective",
    "Module.Injective": "{1} is an injective module over {0}",
    "Module.FinitePresentation": "{1} is a finitely presented module over {0}",
    "Algebra.FinitePresentation": "{1} is a finitely presented algebra over {0}", "FinitePresentation": "{1} is finitely presented over {0}",
    "Algebra.FiniteType": "{1} is a finitely generated algebra over {0}", "FiniteType": "{1} is a finitely generated algebra over {0}",
    "Algebra.EssFiniteType": "{1} is an algebra essentially of finite type over {0}",
    "EssFiniteType": "{1} is an algebra essentially of finite type over {0}",
    "Flat": "{1} is flat over {0}", "FaithfullyFlat": "{1} is faithfully flat over {0}", "Free": "{1} is free over {0}",
    "Algebra.IsIntegral": "{1} is integral over {0}", "IsIntegral": "{1} is integral over {0}",
    "Algebra.IsAlgebraic": "{1} is algebraic over {0}", "IsAlgebraic": "{1} is algebraic over {0}",
    "Transcendental": "{1} is transcendental over {0}", "Algebra.Transcendental": "some element of {1} is transcendental over {0}",
    "Algebra.IsSeparable": "{1} is separable over {0}", "IsSeparable": "{1} is separable over {0}",
    "IsGalois": "{1} is a Galois extension of {0}", "Normal": "{1} is a normal extension of {0}",
    "IsLocalization": "{1} is a localization at {0}", "IsLocalization.Away": "{1} is a localization at the powers of {0}",
    "IsLocalization.AtPrime": "{0} is a localization at the prime ideal {1}",
    "IsLocalizedModule": "{1} is a localization map of modules at {0}",
    "IsLocalizedModule.Away": "{1} is a localization map of modules at the powers of {0}",
    "IsFractionRing": "{1} is the total ring of fractions of {0}", "IsIntegralClosure": "{0} is the integral closure of {1} in {2}",
    "LiesOver": "{0} lies over {1}", "ExpChar": "{0} has exponential characteristic {1}",
    "NumberField": "{0} is a number field", "PerfectField": "{0} is a perfect field", "IsField": "{0} is a field",
    "PerfectRing": "raising to the power {1} is a bijection of {0}",
    "IsSimpleModule": "{1} is a simple module over {0}", "IsSemisimpleModule": "{1} is a semisimple module over {0}",
    "IsSemisimpleRing": "{0} is a semisimple ring", "IsSimpleRing": "{0} is a simple ring", "IsArtinian": "{1} is Artinian over {0}",
    "StrongRankCondition": "{0} satisfies the strong rank condition", "InvariantBasisNumber": "{0} has the invariant basis number property",
    "IsDiscreteValuationRing": "{0} is a discrete valuation ring", "ValuationRing": "{0} is a valuation ring",
    "IsBezout": "every finitely generated ideal of {0} is principal", "EuclideanDomain": "{0} is a Euclidean domain",
    "GCDMonoid": "nonzero factors can be cancelled in {0}, and any two elements have a chosen greatest common divisor and least common multiple",
    "IsGCDMonoid": "nonzero factors can be cancelled in {0}, and any two elements have a greatest common divisor", "IsJacobsonRing": "{0} is a Jacobson ring",
    "IsCyclic": "{0} is cyclic", "IsAddCyclic": "{0} is cyclic", "IsSolvable": "{0} is solvable", "IsNilpotent": "{0} is nilpotent",
    "Group.IsNilpotent": "{0} is nilpotent", "LieRing.IsNilpotent": "{0} is nilpotent", "Monoid.IsTorsion": "every element of {0} has finite order",
    "IsPGroup": "the order of every element of {1} divides a power of {0}",
    "Group.FG": "{0} is finitely generated", "Monoid.FG": "{0} is finitely generated", "AddGroup.FG": "{0} is finitely generated",
    "AddMonoid.FG": "{0} is finitely generated",
    "IsMulTorsionFree": "commuting elements of {0} are equal as soon as their powers with some positive exponent are",
    "IsAddTorsionFree": "commuting elements of {0} are equal as soon as their multiples by some positive number are",
    "RingHomSurjective": "{0} is surjective", "RingHomInvPair": "{0} and {1} are inverse to each other",
    "RingHomCompTriple": "{2} is {0} followed by {1}", "RingHomIsometric": "{0} keeps norms",
    "IsLocalHom": "every element that {0} sends to a unit is a unit",
    "LieRingModule": "the Lie ring {0} acts on {1}", "LieModule": "{2} is a Lie module over the Lie algebra {1}, with scalars from {0}",
    # Star operations.
    "StarRing": "{0} has a star operation that undoes itself, respects sums and reverses products",
    "StarMul": "{0} has a star operation that undoes itself and reverses products",
    "StarAddMonoid": "{0} has a star operation that undoes itself and respects sums", "InvolutiveStar": "{0} has a star operation that undoes itself",
    "TrivialStar": "every element of {0} is its own star",
    "StarModule": "the star of an element of {0} times one of {1} is the product of their stars",
    "ContinuousStar": "the star operation of {0} is continuous",
    "NonUnitalCStarAlgebra": "{0} is a C*-algebra that need not have a unit", "CommCStarAlgebra": "{0} is a commutative C*-algebra with unit",
    "NonUnitalCommCStarAlgebra": "{0} is a commutative C*-algebra that need not have a unit",
    "CStarRing": "the norm of {0} satisfies the C*-identity",
    # Orders.
    "ConditionallyCompleteLattice": "{0} is a conditionally complete lattice", "CompleteLinearOrder": "{0} is a complete linear order",
    "BooleanAlgebra": "{0} is a Boolean algebra", "GeneralizedBooleanAlgebra": "{0} is a generalized Boolean algebra",
    "HeytingAlgebra": "{0} is a Heyting algebra", "Order.Frame": "{0} is a frame", "IsModularLattice": "{0} is a modular lattice",
    "ComplementedLattice": "every element of {0} has a complement", "SuccOrder": "every element of {0} that is not maximal has a chosen successor, the least of all greater elements",
    "PredOrder": "every element of {0} that is not minimal has a chosen predecessor, the greatest of all smaller elements",
    "LocallyFiniteOrder": "the elements of {0} between any two given ones are finitely many",
    "LocallyFiniteOrderBot": "the elements of {0} below any given one are finitely many",
    "LocallyFiniteOrderTop": "the elements of {0} above any given one are finitely many",
    "WellFoundedLT": "the relation $<$ on {0} is well-founded", "WellFoundedGT": "the relation $>$ on {0} is well-founded",
    "IsWellOrder": "{1} is a well-order on {0}", "NoBotOrder": "{0} has no least element", "NoTopOrder": "{0} has no greatest element",
    "IsSimpleOrder": "{0} has exactly two elements, a least and a greatest one",
    "FloorRing": "{0} has a floor and a ceiling function", "FloorSemiring": "{0} has a floor and a ceiling function with natural numbers as values",
    "LinearOrderedCommGroupWithZero": "{0} is a linearly ordered commutative group with zero",
    "ZeroLEOneClass": r"$0 \le 1$ in {0}", "NeBot": "the filter {0} is proper",
    "CanonicallyOrderedAdd": "one element of {0} is at most another exactly when the other is the first plus some element, and every element is at most itself with any element added on its left",
    "CanonicallyOrderedMul": "one element of {0} is at most another exactly when the other is the first times some element, and every element is at most itself multiplied by any element on its left",
    "OrderedSub": "a difference in {0} is the least element whose sum with what is taken away is at least what it is taken from",
    "AddLeftMono": "adding an element on the left keeps the order of {0}", "AddRightMono": "adding an element on the right keeps the order of {0}",
    "MulLeftMono": "multiplying by an element on the left keeps the order of {0}",
    "MulRightMono": "multiplying by an element on the right keeps the order of {0}",
    "AddLeftStrictMono": "adding an element on the left keeps the strict order of {0}",
    "AddRightStrictMono": "adding an element on the right keeps the strict order of {0}",
    "MulLeftStrictMono": "multiplying by an element on the left keeps the strict order of {0}",
    "MulRightStrictMono": "multiplying by an element on the right keeps the strict order of {0}",
    "AddLeftReflectLE": r"equal summands on the left can be cancelled from inequalities $\le$ in {0}",
    "AddLeftReflectLT": "equal summands on the left can be cancelled from inequalities $<$ in {0}",
    "PosMulMono": r"multiplying on the left by an element $\ge 0$ keeps the order of {0}",
    "MulPosMono": r"multiplying on the right by an element $\ge 0$ keeps the order of {0}",
    "PosMulStrictMono": "multiplying on the left by an element $> 0$ keeps the strict order of {0}",
    "MulPosStrictMono": "multiplying on the right by an element $> 0$ keeps the strict order of {0}",
    "PosSMulMono": r"multiplying by an element $\ge 0$ of {0} keeps the order of {1}",
    "IsOrderedModule": "the order of {1} is compatible with multiplying by elements of {0}",
    "Std.Refl": "the relation {0} is reflexive", "Std.Symm": "the relation {0} is symmetric", "Std.Irrefl": "nothing is related to itself by {0}",
    "Std.Antisymm": "the relation {0} is antisymmetric", "Std.Total": "any two elements are related by {0}, one way or the other",
    "IsTrans": "the relation {1} on {0} is transitive", "Equivalence": "{0} is an equivalence relation",
    "WellFounded": "the relation {0} is well-founded",
    # Topology, metric and norm.
    "DiscreteTopology": "the topology of {0} is discrete", "IsTopologicalSemiring": "addition and multiplication in {0} are continuous",
    "IsTopologicalDivisionRing": "{0} is a topological division ring", "ContinuousInv": "inverting in {0} is continuous",
    "ContinuousNeg": "negation in {0} is continuous", "ContinuousInv₀": "inverting nonzero elements of {0} is continuous",
    "ContinuousSub": "subtraction in {0} is continuous", "ContinuousDiv": "division in {0} is continuous",
    "IsUniformAddGroup": "addition and negation in {0} are uniformly continuous",
    "IsUniformGroup": "multiplication and inverting in {0} are uniformly continuous",
    "UniformContinuousConstSMul": "multiplying {1} by a fixed element of {0} is uniformly continuous",
    "FirstCountableTopology": "every point of {0} has a countable basis of neighbourhoods", "SeparableSpace": "{0} has a countable dense subset",
    "WeaklyLocallyCompactSpace": "every point of {0} has a compact neighbourhood",
    "SigmaCompactSpace": "{0} is the union of countably many compact sets", "ProperSpace": "every closed ball in {0} is compact",
    "PreconnectedSpace": "{0} is preconnected", "LocallyConnectedSpace": "{0} is locally connected",
    "TotallyDisconnectedSpace": "{0} is totally disconnected", "PathConnectedSpace": "{0} is path-connected",
    "SimplyConnectedSpace": "{0} is simply connected", "ContractibleSpace": "{0} is contractible", "ParacompactSpace": "{0} is paracompact",
    "NoncompactSpace": "{0} is not compact", "BaireSpace": "{0} is a Baire space", "PolishSpace": "{0} is a Polish space",
    "R0Space": "{0} is an R0 space", "R1Space": "{0} is an R1 space", "T25Space": "{0} is a T2.5 space",
    "PseudoMetrizableSpace": "the topology of {0} comes from a pseudometric", "MetrizableSpace": "the topology of {0} comes from a metric",
    "IsUltrametricDist": "the distance of {0} satisfies the ultrametric inequality",
    "OrderClosedTopology": "the pairs of elements of {0} with the first at most the second form a closed set",
    "ClosedIciTopology": "for each element of {0}, those at least as large form a closed set",
    "ClosedIicTopology": "for each element of {0}, those at most as large form a closed set",
    "LocallyConvexSpace": "{1} is a locally convex space over {0}",
    "SeminormedRing": "{0} is a seminormed ring", "SeminormedCommRing": "{0} is a seminormed commutative ring",
    "SeminormedAddGroup": "{0} is a seminormed additive group", "SeminormedGroup": "{0} is a seminormed group",
    "SeminormedCommGroup": "{0} is a seminormed commutative group", "NormedAddGroup": "{0} is a normed additive group",
    "NormedGroup": "{0} is a normed group", "NormedCommGroup": "{0} is a normed commutative group",
    "NonUnitalNormedRing": "{0} is a normed ring that need not have a unit",
    "NonUnitalSeminormedRing": "{0} is a seminormed ring that need not have a unit",
    "NormedDivisionRing": "{0} is a normed division ring", "DenselyNormedField": "{0} is a densely normed field",
    "NormOneClass": "the element 1 of {0} has norm 1",
    "NormSMulClass": "the norm of an element of {0} times one of {1} is the product of their norms",
    "ChartedSpace": "{1} has an atlas of charts with values in {0}", "IsManifold": "{2} is a manifold of smoothness {1} with the model {0} (it is not said to be Hausdorff or second countable)",
    "FiberBundle": "{1} is a fibre bundle with fibre {0}", "VectorBundle": "{2} is a vector bundle with fibre {1} and scalars from {0}",
    "IsConnected": "{0} is connected", "IsPreconnected": "{0} is preconnected", "IsPathConnected": "{0} is path-connected",
    "IsClopen": "{0} is both closed and open", "Dense": "{0} is dense", "DenseRange": "the values of {0} form a dense set",
    "IsComplete": "{0} is complete", "TotallyBounded": "{0} is totally bounded", "Bornology.IsBounded": "{0} is bounded",
    "IsBounded": "{0} is bounded",
    "IsOpenMap": "{0} maps open sets to open sets", "IsClosedMap": "{0} maps closed sets to closed sets",
    "IsEmbedding": "{0} is a topological embedding", "IsOpenEmbedding": "{0} is an open embedding", "IsClosedEmbedding": "{0} is a closed embedding",
    "IsInducing": "the topology on the domain of {0} is the one that {0} induces", "IsQuotientMap": "{0} is a topological quotient map",
    "IsHomeomorph": "{0} is a homeomorphism", "IsProperMap": "{0} is a proper map", "IsCoveringMap": "{0} is a covering map",
    "IsUniformInducing": "the uniform structure on the domain of {0} is the one that {0} induces",
    "IsUniformEmbedding": "{0} is a uniform embedding", "UniformContinuous": "{0} is uniformly continuous",
    "UniformContinuousOn": "{0} is uniformly continuous on {1}", "ContinuousWithinAt": "{0} is continuous at {2} within {1}",
    "LipschitzWith": "{1} is Lipschitz continuous with constant {0}", "LipschitzOnWith": "{1} is Lipschitz continuous on {2} with constant {0}",
    "HolderWith": "{2} is Hölder continuous with constant {0} and exponent {1}", "Isometry": "{0} keeps distances",
    "LocallyFinite": "the family {0} is locally finite", "ClusterPt": "{0} is a cluster point of {1}", "AccPt": "{0} is an accumulation point of {1}",
    "CauchySeq": "{0} is a Cauchy sequence", "Cauchy": "{0} is a Cauchy filter", "Inseparable": "{0} and {1} lie in the same open sets",
    "IsTopologicalBasis": "{0} is a basis of the topology", "IsCountablyGenerated": "the filter {0} is countably generated",
    "TendstoUniformly": "{0} converges uniformly to {1} along {2}", "TendstoUniformlyOn": "{0} converges uniformly on {3} to {1} along {2}",
    # Analysis.
    "HasDerivAt": "{0} has the derivative {1} at {2}", "HasStrictDerivAt": "{0} has the strict derivative {1} at {2}",
    "HasDerivWithinAt": "{0} has the derivative {1} at {3} within {2}", "HasFDerivAt": "{0} has the Fréchet derivative {1} at {2}",
    "HasStrictFDerivAt": "{0} has the strict Fréchet derivative {1} at {2}",
    "HasFDerivWithinAt": "{0} has the Fréchet derivative {1} at {3} within {2}",
    "DifferentiableWithinAt": "{1} is differentiable at {3} within {2} over {0}",
    "ContDiff": "{2} is continuously differentiable to order {1} over {0}",
    "ContDiffOn": "{2} is continuously differentiable to order {1} on {3} over {0}",
    "ContDiffAt": "{2} is continuously differentiable to order {1} at {3} over {0}",
    "ContDiffWithinAt": "{2} is continuously differentiable to order {1} at {4} within {3} over {0}",
    "HasCompactSupport": "{0} has compact support", "AnalyticOnNhd": "{1} is analytic at every point of {2} over {0}",
    "MeromorphicAt": "{0} is meromorphic at {1}", "MeromorphicOn": "{0} is meromorphic on {1}",
    "UniqueDiffOn": "{1} is a set of unique differentiability over {0}",
    "UniqueDiffWithinAt": "{1} is a set of unique differentiability at {2} over {0}",
    "ConvexOn": "{2} is convex on {1} over {0}", "ConcaveOn": "{2} is concave on {1} over {0}",
    "StrictConvexOn": "{2} is strictly convex on {1} over {0}", "StrictConcaveOn": "{2} is strictly concave on {1} over {0}",
    "StrictConvex": "{1} is strictly convex over {0}", "StarConvex": "{2} is star-shaped around {1} over {0}",
    "IsMaxOn": "the value of {0} at {2} is at least every value of it on {1}",
    "IsMinOn": "the value of {0} at {2} is at most every value of it on {1}",
    "IsLocalMax": "{0} has a local maximum at {1}", "IsLocalMin": "{0} has a local minimum at {1}",
    # Measures and probability.
    "MeasurableSingletonClass": "every set of one element of {0} is measurable", "DiscreteMeasurableSpace": "every subset of {0} is measurable",
    "SFinite": "{0} is a countable sum of finite measures",
    "IsLocallyFiniteMeasure": "every point has a neighbourhood whose measure for {0} is finite",
    "IsFiniteMeasureOnCompacts": "every compact set has finite measure for {0}",
    "IsOpenPosMeasure": "every nonempty open set has positive measure for {0}",
    "NullSingletonClass": "every set of one point has measure zero for {0}",
    "IsAddLeftInvariant": "{0} is invariant under translations from the left",
    "IsMulLeftInvariant": "{0} is invariant under translations from the left",
    "IsAddRightInvariant": "{0} is invariant under translations from the right",
    "IsMulRightInvariant": "{0} is invariant under translations from the right",
    "IsAddHaarMeasure": _HAAR, "IsHaarMeasure": _HAAR,
    "IsSFiniteKernel": "the kernel {0} is a countable sum of finite kernels",
    "MeasurableSpace.CountablyGenerated": "the measurable sets of {0} are generated by countably many of them",
    "MeasurableSpace.CountableOrCountablyGenerated": "{0} is countable or the measurable sets of {1} are generated by countably many of them",
    "StronglyMeasurable": "{0} is strongly measurable",
    "AEStronglyMeasurable": "{0} agrees with a strongly measurable function almost everywhere for {1}",
    "MemLp": "{0} lies in the Lebesgue space of exponent {1} for {2}",
    "IntervalIntegrable": "{0} is integrable between {2} and {3} with respect to {1}",
    "LocallyIntegrable": "{0} is locally integrable with respect to {1}",
    "HasFiniteIntegral": "the integral of the norm of {0} with respect to {1} is finite",
    "MeasurePreserving": "{0} is measurable and carries {1} to {2}", "MeasurableEmbedding": "{0} is a measurable embedding",
    "AEDisjoint": "{1} and {2} are disjoint up to a set of measure zero for {0}", "IndepFun": "{0} and {1} are independent under {2}",
    "iIndepFun": "the family {0} is independent under {1}", "IsPiSystem": "{0} is closed under those intersections of two sets that are not empty",
    # Categories.
    "LocallySmall": "{0} is locally small", "EssentiallySmall": "{0} is essentially small", "FinCategory": "{0} is a finite category",
    "CategoryStruct": "{0} has morphisms, with identities and composition, that are not assumed to satisfy any laws",
    "ConcreteCategory": "{0} is a concrete category with morphisms given by {1}",
    "HasLimitsOfShape": "{1} has limits of shape {0}", "HasColimitsOfShape": "{1} has colimits of shape {0}",
    "HasLimitsOfSize": "{0} has limits up to a certain size", "HasColimitsOfSize": "{0} has colimits up to a certain size",
    "HasLimit": "{0} has a limit", "HasColimit": "{0} has a colimit", "HasPullback": "{0} and {1} have a pullback",
    "HasPushout": "{0} and {1} have a pushout",
    "HasProduct": "the family {0} has a product", "HasCoproduct": "the family {0} has a coproduct", "HasProducts": "{0} has products",
    "HasCoproducts": "{0} has coproducts",
    "HasFiniteCoproducts": "{0} has finite coproducts", "HasBinaryBiproducts": "{0} has binary biproducts",
    "HasFiniteBiproducts": "{0} has finite biproducts",
    "HasKernels": "{0} has kernels", "HasCokernels": "{0} has cokernels", "HasKernel": "{0} has a kernel", "HasCokernel": "{0} has a cokernel",
    "HasEqualizer": "{0} and {1} have an equalizer", "HasCoequalizer": "{0} and {1} have a coequalizer", "HasImages": "{0} has images",
    "PreservesLimit": "{1} preserves limits of {0}", "PreservesColimit": "{1} preserves colimits of {0}",
    "PreservesLimitsOfShape": "{1} preserves limits of shape {0}", "PreservesColimitsOfShape": "{1} preserves colimits of shape {0}",
    "PreservesLimits": "{0} preserves limits", "PreservesColimits": "{0} preserves colimits",
    "PreservesLimitsOfSize": "{0} preserves limits up to a certain size", "PreservesColimitsOfSize": "{0} preserves colimits up to a certain size",
    "IsFiltered": "{0} is filtered", "IsFilteredOrEmpty": "{0} is filtered or empty", "IsCofiltered": "{0} is cofiltered",
    "IsCofilteredOrEmpty": "{0} is cofiltered or empty",
    "BraidedCategory": "{0} is a braided monoidal category", "SymmetricCategory": "{0} is a symmetric monoidal category",
    "MonoidalClosed": "{0} is a closed monoidal category: tensoring with any object on the left has a right adjoint",
    "CartesianMonoidalCategory": "{0} is a monoidal category whose tensor product is the product",
    "Bicategory": "{0} is a bicategory", "Pretriangulated": "{0} is a pretriangulated category", "IsTriangulated": "{0} is triangulated",
    "HasShift": "{0} has shifts by the elements of {1}", "CategoryWithHomology": "every short complex in {0} has homology",
    "MonObj": "{0} is a monoid object", "GrpObj": "{0} is a group object", "IsCommMonObj": "the monoid object {0} is commutative",
    "HasSheafify": "presheaves with values in {1} have associated sheaves for {0}, given by a functor that preserves finite limits",
    "HasWeakSheafify": "presheaves with values in {1} have associated sheaves for {0}",
    "Presheaf.IsSheaf": "{1} is a sheaf for {0}", "Presieve.IsSheaf": "{1} is a sheaf for {0}", "IsSheaf": "{1} is a sheaf for {0}",
    "Presheaf.IsSeparated": "{1} is separated for {0}", "Presieve.IsSeparated": "{1} is separated for {0}",
    "Presieve.IsSheafFor": "{0} satisfies the sheaf condition for {1}", "IsSheafFor": "{0} satisfies the sheaf condition for {1}",
    "IsSplitEpi": "{0} is a split epimorphism", "IsSplitMono": "{0} is a split monomorphism", "StrongEpi": "{0} is a strong epimorphism",
    "IsRegularEpi": "{0} is a regular epimorphism", "IsRegularMono": "{0} is a regular monomorphism",
    "GaloisCategory": "{0} is a Galois category", "PreGaloisCategory": "{0} is a pre-Galois category", "FiberFunctor": "{0} is a fibre functor",
    "IsGrothendieckAbelian": "{0} is a Grothendieck abelian category", "EnoughInjectives": "{0} has enough injective objects",
    "EnoughProjectives": "{0} has enough projective objects",
    "CommSq": "{0} followed by {2} is {1} followed by {3}", "IsPullback": "{0} and {1} are the projections of a pullback of {2} and {3}",
    "IsPushout": "{0}, {1}, {2} and {3} form a pushout square", "IsZero": "{0} is a zero object",
    "IsTerminal": "{0} is a terminal object", "IsInitial": "{0} is an initial object",
    "Monad": "{0} has the operations of a monad", "Applicative": "{0} has the operations of an applicative functor", "LawfulFunctor": "{0} satisfies the laws of a functor",
    "LawfulApplicative": "{0} satisfies the laws of an applicative functor", "LawfulMonad": "{0} satisfies the laws of a monad",
    # Schemes and morphisms of rings.
    "IsAffine": "{0} is an affine scheme", "IsAffineOpen": "{0} is an affine open set", "IsOpenImmersion": "{0} is an open immersion",
    "IsClosedImmersion": "{0} is a closed immersion", "QuasiCompact": "{0} is quasi-compact", "QuasiSeparated": "{0} is quasi-separated",
    "LocallyOfFiniteType": "{0} is locally of finite type", "IsAffineHom": "{0} is an affine morphism",
    "IsIntegralHom": "{0} is an integral morphism",
    "Algebra.Smooth": "{1} is a smooth algebra over {0}", "Algebra.Etale": "{1} is an étale algebra over {0}",
    "Algebra.FormallySmooth": "{1} is a formally smooth algebra over {0}", "Algebra.FormallyEtale": "{1} is a formally étale algebra over {0}",
    "Algebra.FormallyUnramified": "{1} is a formally unramified algebra over {0}",
    # Statements about sets, functions, elements and families.
    "BddAbove": "{0} is bounded above", "BddBelow": "{0} is bounded below", "IsLUB": "{1} is a least upper bound of {0}",
    "IsGLB": "{1} is a greatest lower bound of {0}", "IsLeast": "{1} is a least element of {0}", "IsGreatest": "{1} is a greatest element of {0}",
    "IsMax": "{0} is a maximal element", "IsMin": "{0} is a minimal element", "IsTop": "{0} is at least as large as every element",
    "IsBot": "{0} is at most as large as every element", "Maximal": "{1} is maximal among those that satisfy {0}",
    "Minimal": "{1} is minimal among those that satisfy {0}", "MonotoneOn": "{0} is monotone on {1}", "AntitoneOn": "{0} is antitone on {1}",
    "StrictMonoOn": "{0} is strictly increasing on {1}", "StrictAntiOn": "{0} is strictly decreasing on {1}",
    "GaloisConnection": "{0} and {1} form a Galois connection", "Directed": "any two members of the family {1} are related by {0} to a common member",
    "DirectedOn": "any two elements of {1} are related by {0} to a common element of it",
    "IsAntichain": "no two different elements of {1} are related by {0}", "IsAtom": "{0} is an atom", "IsCoatom": "{0} is a coatom",
    "Codisjoint": "{0} and {1} are codisjoint", "Order.IsSuccLimit": "{0} is neither minimal nor an immediate successor", "IsCofinal": "{0} is cofinal",
    "iSupIndep": "the family {0} is independent in its lattice",
    "EqOn": "{0} and {1} agree on {2}", "LeftInvOn": "{0} undoes {1} on {2}", "RightInvOn": "{1} undoes {0} on {2}",
    "Function.Involutive": "{0} is its own inverse", "Involutive": "{0} is its own inverse",
    "Function.Semiconj": "{1} followed by {0} is {0} followed by {2}", "Function.IsFixedPt": "{1} is a fixed point of {0}",
    "IsFixedPt": "{1} is a fixed point of {0}",
    "Function.Exact": "the image of {0} is exactly what {1} sends to 0", "Exact": "the image of {0} is exactly what {1} sends to 0",
    "LinearIndependent": "the family {1} is linearly independent over {0}",
    "LinearIndepOn": "the members of the family {1} with index in {2} are linearly independent over {0}",
    "AffineIndependent": "the family {1} is affinely independent over {0}",
    "AlgebraicIndependent": "the family {1} is algebraically independent over {0}",
    "AlgebraicIndepOn": "the members of the family {1} with index in {2} are algebraically independent over {0}",
    "IsTranscendenceBasis": "the family {1} is a transcendence basis over {0}",
    "IsIdempotentElem": "{0} is idempotent", "IsLeftRegular": "{0} can be cancelled on the left of products",
    "IsRightRegular": "{0} can be cancelled on the right of products", "IsSMulRegular": "multiplying by {1} is injective on {0}",
    "IsSquare": "{0} is a square", "Squarefree": "{0} is squarefree", "IsPrimePow": "{0} is a prime power",
    "Associated": "{0} and {1} differ by a unit factor", "IsRelPrime": "{0} and {1} have only units as common divisors",
    "Nat.Coprime": "{0} and {1} are coprime", "Coprime": "{0} and {1} are coprime",
    "IsPrimitiveRoot": "{0} is a primitive root of unity of order {1}", "Irrational": "{0} is irrational", "Liouville": "{0} is a Liouville number",
    "IsStarNormal": "{0} commutes with its star", "IsStrictlyPositive": "{0} is strictly positive",
    "Collinear": "the points of {1} are collinear over {0}", "Cospherical": "the points of {0} lie on a common sphere",
    "EuclideanGeometry.Cospherical": "the points of {0} lie on a common sphere",
    "Sbtw": "{2} lies strictly between {1} and {3}, with scalars from {0}",
    "Wbtw": "{2} lies between {1} and {3} or is one of them, with scalars from {0}",
    "HasCardinalLT": "{0} has fewer than {1} elements",
}
# The same name with another number of arguments is another condition.
ALSO = {
    ("Finite", 2): "{1} is a finitely generated module over {0}", ("Projective", 2): "{1} is a projective module over {0}",
    ("Invertible", 2): "{1} is an invertible module over {0}", ("IsIntegral", 1): "{0} is integral", ("IsGalois", 1): "{0} is Galois",
    ("IsSeparable", 1): "{0} lies in the closure of a countable set", ("IsSheaf", 1): "{0} is a sheaf",
}
# Conditions Lean writes behind the thing, `s.Finite`, `n.Coprime m`.
BEHIND = {"Initial": "{0} is an initial functor", "IsBasis": "{1} is a basis of {2} in {0}", "Dep": "{1} is dependent in {0}",
           "Finite": "{0} is finite", "Infinite": "{0} is infinite", "Nonempty": "{0} is not empty", "Countable": "{0} is countable",
           "Prime": "{0} is prime", "Coprime": "{0} and {1} are coprime", "IsCartanSubalgebra": "{0} is a Cartan subalgebra",
           "IsPrime": "{0} is prime", "IsMaximal": "{0} is maximal", "Normal": "{0} is normal", "FG": "{0} is finitely generated",
           "Full": "{0} is full", "Faithful": "{0} is faithful", "EssSurj": "{0} is essentially surjective",
           "Additive": "{0} is additive", "IsHaarMeasure": _HAAR, "PosDef": "{0} is positive definite",
           "Monic": "{0} is monic", "Separable": "{0} is separable", "Connected": "{0} is connected", "Subsingleton": "{0} has at most one element",
    "Nontrivial": "{0} has at least two elements", "OrdConnected": "{0} contains everything between any two of its elements",
    "Pairwise": "any two different elements of {0} are related by {1}",
    "PairwiseDisjoint": "the members of the family {1} with index in {0} are pairwise disjoint",
    "NeBot": "the filter {0} is proper", "IsCountablyGenerated": "the filter {0} is countably generated",
    "HasBasis": "the filter {0} has as a basis the members of the family {2} whose index satisfies {1}",
    "Nodup": "{0} has no repeated elements", "IsRoot": "{1} is a root of {0}", "Splits": "{0} splits into linear factors",
    "LiesOver": "{0} lies over {1}", "IsTwoSided": "{0} is a two-sided ideal", "IsPrincipal": "{0} is principal", "IsPrimary": "{0} is primary",
    "IsRadical": "{0} is radical", "FiniteIndex": "{0} has finite index", "Characteristic": "{0} is characteristic",
    "IsSymm": "{0} is symmetric", "IsHermitian": "{0} is Hermitian", "PosSemidef": "{0} is positive semidefinite", "IsDiag": "{0} is diagonal",
    "IsEquivalence": "{0} is an equivalence of categories", "IsLeftAdjoint": "{0} has a right adjoint", "IsRightAdjoint": "{0} has a left adjoint",
    "PreservesZeroMorphisms": "{0} preserves zero morphisms", "PreservesMonomorphisms": "{0} preserves monomorphisms",
    "PreservesEpimorphisms": "{0} preserves epimorphisms", "ReflectsIsomorphisms": "{0} reflects isomorphisms",
    "Monoidal": "{0} is a monoidal functor", "LaxMonoidal": "{0} is a lax monoidal functor", "OplaxMonoidal": "{0} is an oplax monoidal functor",
    "Braided": "{0} is a braided monoidal functor", "LaxBraided": "{0} is a lax braided monoidal functor", "Final": "{0} is a final functor",
    "FullyFaithful": "{0} is full and faithful", "CommShift": "{0} commutes with the shifts by {1}", "IsTriangulated": "{0} is triangulated",
    "IsMultiplicative": "{0} is multiplicative", "IsStableUnderComposition": "{0} is stable under composition",
    "IsStableUnderBaseChange": "{0} is stable under base change", "ContainsIdentities": "{0} contains the identities",
    "RespectsIso": "{0} respects isomorphisms", "IsClosedUnderIsomorphisms": "{0} is closed under isomorphisms",
    "Exact": "{0} is exact", "ShortExact": "{0} is short exact", "HasHomology": "{0} has homology", "Compatible": "{0} is compatible",
    "Preconnected": "{0} is preconnected", "IsAcyclic": "{0} has no cycles", "IsTree": "{0} is a tree", "Adj": "{1} and {2} are adjacent in {0}",
    "Reachable": "{2} can be reached from {1} in {0}", "Colorable": "{0} can be coloured with {1} colours", "IsClique": "{1} is a clique in {0}",
    "Indep": "{1} is independent in {0}", "IsBase": "{1} is a base of {0}", "IsCircuit": "{1} is a circuit of {0}",
    "IsNilpotent": "{0} is nilpotent", "IsIntegral": "{0} is integral", "FiniteType": "{0} is of finite type",
    "FinitePresentation": "{0} is of finite presentation",
    "HasOrthogonalProjection": "there is an orthogonal projection onto {0}",
}
# Kinds of things that always share something, 0 or 1 or the like: two of them are never disjoint as sets.
SUBSTRUCTURES = ("Submodule", "Subspace", "Subgroup", "AddSubgroup", "Submonoid", "AddSubmonoid", "Ideal", "LieSubmodule", "LieIdeal",
                 "LieSubalgebra", "Subalgebra", "IntermediateField", "Subring", "Subsemiring", "Subfield", "TwoSidedIdeal", "ClosedSubmodule",
                 "NonUnitalSubring", "NonUnitalSubsemiring", "NonUnitalSubalgebra", "NonUnitalStarSubalgebra", "HomogeneousIdeal",
                 "HomogeneousSubmodule", "PointedCone")
# Of these, what Lean carries over with an arrow to a plain subspace. `↑I` of any other is the set of its elements.
WITHIN_SUBSPACES = {"LieSubmodule", "LieIdeal", "LieSubalgebra", "ClosedSubmodule", "HomogeneousSubmodule"}
# Functions whose values are subspaces, and how many things they take where that tells them from others of
# the name: `MvPolynomial.supported R s` is a subalgebra, `Ideal.span s` is found by its first name.
SUBSPACES = {"span": 2, "supported": 3, **dict.fromkeys((
    "eigenspace", "genEigenspace", "maxGenEigenspace", "weightSpace", "genWeightSpace", "genWeightSpaceOf", "rootSpace", "corootSpace",
    "posFittingComp", "posFittingCompOf"), 0)}
# What kind of thing an object is. The rest are said by their notation: x \in M, f : A \to B.
THINGS = {
    "Set": "a subset of {0}", "Finset": "a finite subset of {0}", "Subgroup": "a subgroup of {0}", "AddSubgroup": "an additive subgroup of {0}",
    "Submonoid": "a submonoid of {0}", "AddSubmonoid": "an additive submonoid of {0}", "Subring": "a subring of {0}",
    "Subsemiring": "a subsemiring of {0}", "Ideal": "an ideal of {0}",
    "Submodule": "a submodule of {1} over {0}", "Subalgebra": "a subalgebra of {1} over {0}", "Filter": "a filter on {0}",
    "Measure": "a measure on {0}", "MeasureTheory.Measure": "a measure on {0}", "List": "a list of elements of {0}",
    "Multiset": "a multiset of elements of {0}", "LieSubalgebra": "a Lie subalgebra of {1} over {0}",
    "LieIdeal": "a Lie ideal of {1} over {0}", "LieSubmodule": "a Lie submodule of {2} over {0} and {1}",
    "Matrix": "a matrix over {2}, with rows indexed by {0} and columns by {1}", "Matroid": "a matroid on a subset of {0}",
    "SimpleGraph": "a simple graph on {0}", "Equiv.Perm": "a permutation of {0}", "Perm": "a permutation of {0}",
    "Setoid": "an equivalence relation on {0}",
    "MvPolynomial": "a polynomial over {1} with variables indexed by {0}", "PowerSeries": "a power series over {0}",
    "Kernel": "a kernel from {0} to {1}", "Valuation": "a valuation on {0} with values in {1}",
    "AbsoluteValue": "an absolute value on {0} with values in {1}", "Seminorm": "a seminorm on {1} over {0}",
    "GrothendieckTopology": "a Grothendieck topology on {0}", "Sieve": "a sieve on {0}", "Presieve": "a presieve on {0}",
    "Cone": "a cone over {0}", "Cocone": "a cocone under {0}", "PullbackCone": "a cone over the cospan of {0} and {1}",
    "PushoutCocone": "a cocone under the span of {0} and {1}", "TopCat.Sheaf": "a sheaf on {1} with values in {0}",
    "ObjectProperty": "a property of objects of {0}", "MorphismProperty": "a property of morphisms of {0}",
    "ComplexShape": "a shape for complexes with indices in {0}", "HomologicalComplex": "a complex in {0} of shape {1}",
    "ChainComplex": "a chain complex in {0} with indices in {1}", "CochainComplex": "a cochain complex in {0} with indices in {1}",
    "ShortComplex": "a short complex in {0}", "Triangle": "a triangle in {0}", "Arrow": "a morphism of {0}",
    "Basis": "a basis of {2} over {1}, with indices in {0}", "Module.Basis": "a basis of {2} over {1}, with indices in {0}",
    "OrthonormalBasis": "an orthonormal basis of {2} over {1}, with indices in {0}",
    "AffineSubspace": "an affine subspace of {1} over {0}", "IntermediateField": "a field between {0} and {1}", "Subfield": "a subfield of {0}",
    "TwoSidedIdeal": "a two-sided ideal of {0}", "Opens": "an open subset of {0}", "TopologicalSpace.Opens": "an open subset of {0}",
    "LinearMap.BilinForm": "a bilinear form on {1} over {0}", "BilinForm": "a bilinear form on {1} over {0}",
    "QuadraticForm": "a quadratic form on {1} over {0}", "Representation": "a representation of {1} on {2} over {0}",
    "Sym2": "an unordered pair of elements of {0}, possibly equal", "Option": "an element of {0} or nothing", "Path": "a path from {0} to {1}",
    "Ultrafilter": "an ultrafilter on {0}", "Digraph": "a directed graph on {0}", "SetRel": "a relation between elements of {0} and of {1}",
    "PrimeSpectrum": "a prime ideal of {0}", "Finpartition": "a partition of {0} into finitely many parts",
    "ArithmeticFunction": "an arithmetic function with values in {0}", "AddChar": "an additive character of {0} with values in {1}",
    "DirichletCharacter": "a Dirichlet character modulo {1} with values in {0}",
    "FormalMultilinearSeries": "a formal multilinear series from {1} to {2} over {0}",
    "ProbabilityMeasure": "a probability measure on {0}", "FiniteMeasure": "a finite measure on {0}", "OuterMeasure": "an outer measure on {0}",
    "PMF": "a discrete probability distribution on {0}", "ModelWithCorners": "a model with corners that embeds {2} in {1}, over {0}",
    "ModuleCat": "a module over {0}", "Cardinal": "a cardinal number", "Ordinal": "an ordinal number", "TopCat": "a topological space",
    "Scheme": "a scheme", "CommRingCat": "a commutative ring", "RingCat": "a ring", "CompHaus": "a compact Hausdorff space",
    "Profinite": "a profinite space", "LightProfinite": "a light profinite space", "SSet": "a simplicial set", "Nat.Primes": "a prime number",
    "Bool": "a truth value",
}


# Namespaces that Lean may show before a name of these tables, and that change nothing.
_BEFORE = re.compile(r"^(?:CategoryTheory\.Limits|CategoryTheory|Limits|MeasureTheory|Set|Filter|Topology|TopologicalSpace|ProbabilityTheory"
                     r"|AlgebraicGeometry|CategoryTheory\.Functor)\.(?=[A-Za-z])")


# Those of the names above that are, or can be, a structure something has and not a statement
# about it, as Lean's own types tell: `Group G` is no statement, `IsOpen s` is one.
_STRUCTURES = set("""
    Abelian Add AddAction AddCancelCommMonoid AddCancelMonoid AddCommGroup AddCommGroupWithOne AddCommMagma AddCommMonoid
    AddCommMonoidWithOne AddCommSemigroup AddGroup AddGroupWithOne AddMonoid AddMonoidWithOne AddSemigroup AddTorsor AddZeroClass Additive
    Algebra Applicative Bicategory BooleanAlgebra Bot BoundedOrder Braided BraidedCategory CStarAlgebra CancelCommMonoid CancelMonoid
    CartesianMonoidalCategory Category CategoryStruct Cauchy ChartedSpace CommCStarAlgebra CommGroup CommGroupWithZero CommMagma CommMonoid
    CommMonoidWithZero CommRing CommSemigroup CommSemiring CommShift CompleteLattice CompleteLinearOrder ConcreteCategory
    ConditionallyCompleteLattice ConditionallyCompleteLinearOrder Decidable DecidableEq DecidableLE DecidableLT DecidablePred DecidableRel
    DenselyNormedField Denumerable DistribLattice DistribMulAction DistribSMul Div DivInvMonoid DivisionCommMonoid DivisionMonoid
    DivisionRing DivisionSemiring EMetricSpace Encodable EquivLike EuclideanDomain FiberBundle Field FinCategory Fintype FloorRing
    FloorSemiring Free FullyFaithful FunLike GCDMonoid GeneralizedBooleanAlgebra Group GroupWithZero Groupoid GrpObj HasDistribNeg HasShift
    HasZeroMorphisms HeytingAlgebra Inhabited InnerProductSpace IntCast Inv InvOneClass Invertible InvolutiveInv InvolutiveNeg
    InvolutiveStar IsColimit IsInitial IsLimit IsTerminal LE LT Lattice LaxBraided LaxMonoidal LieAlgebra LieRing LieRingModule Linear
    LinearOrder LinearOrderedCommGroupWithZero LocallyFinite LocallyFiniteOrder LocallyFiniteOrderBot LocallyFiniteOrderTop Max
    MeasurableSpace MetricSpace Min ModelCategory Module MonObj Monad Monoid MonoidWithZero Monoidal MonoidalCategory MonoidalClosed Mul
    MulAction MulActionWithZero MulDistribMulAction MulOneClass MulSemiringAction MulZeroClass MulZeroOneClass NatCast Neg NegZeroClass
    NonAssocRing NonAssocSemiring NonUnitalCStarAlgebra NonUnitalCommCStarAlgebra NonUnitalCommRing NonUnitalCommSemiring
    NonUnitalNonAssocRing NonUnitalNonAssocSemiring NonUnitalNormedRing NonUnitalRing NonUnitalSeminormedRing NonUnitalSemiring
    NontriviallyNormedField Norm NormedAddCommGroup NormedAddGroup NormedAddTorsor NormedAlgebra NormedCommGroup NormedCommRing
    NormedDivisionRing NormedField NormedGroup NormedRing NormedSpace One OplaxMonoidal Order.Frame OrderBot OrderTop Pairwise PartialOrder
    Pow Preadditive PredOrder Preorder Pretriangulated Projective PseudoEMetricSpace PseudoMetricSpace Quiver RCLike Ring SMul SMulWithZero
    SMulZeroClass Semifield Semigroup SemilatticeInf SemilatticeSup SeminormedAddCommGroup SeminormedAddGroup SeminormedCommGroup
    SeminormedCommRing SeminormedGroup SeminormedRing Semiring SetLike SmallCategory Star StarAddMonoid StarMul StarRing Sub SubNegMonoid
    SubtractionCommMonoid SubtractionMonoid SuccOrder SymmetricCategory Top TopologicalSpace UniformSpace Unique VAdd Zero
""".split())


# Names whose words depend on what the first thing is, as far as Lean's list of what is given tells:
# (name, what the first thing is) -> words. What a thing is: the head of its type, or one of the
# structures it has; "noncommutative" stands for a ring whose multiplication need not commute.
_TRIVIALLY = "{0} and {1} intersect only trivially"
BY_KIND = {
    ("IsNoetherianRing", "noncommutative"): "{0} is left Noetherian", ("IsArtinianRing", "noncommutative"): "{0} is left Artinian",
    ("IsPrincipalIdealRing", "noncommutative"): "every left ideal of {0} is principal",
    ("Ideal", "noncommutative"): "a left ideal of {0}", ("Subfield", "DivisionRing"): "a division subring of {0}",
    ("IsSeparable", "Measure"): "the measure {0} is separable", ("Subsingleton", "Filter"): "some set in the filter {0} has at most one element",
    ("IsCoprime", "ℤ"): "{0} and {1} are coprime", ("IsCoprime", "Ideal"): "the ideals {0} and {1} add up to the whole ring",
    ("Adj", "Digraph"): "there is an edge from {1} to {2} in {0}", ("Prime", "Ideal"): "{0} is prime as an element of the monoid of ideals",
    **{("Disjoint", kind): _TRIVIALLY for kind in SUBSTRUCTURES},
    # The least of these is not {0}: the image of ℤ, the prime field, the scalars.
    **{("Disjoint", kind): f"the intersection of {{0}} and {{1}} is as small as it can be: the least {least}" for kind, least in {
        "Subring": "subring", "Subsemiring": "subsemiring", "Subfield": "subfield", "Subalgebra": "subalgebra", "StarSubalgebra": "star subalgebra",
        "IntermediateField": "intermediate field"}.items()},
    ("Disjoint", "a part of its own kind"): "the intersection of {0} and {1} is as small as it can be",
    **{("Disjoint", kind): "{0} and {1} have no edge in common" for kind in ("SimpleGraph", "Digraph")},
}
# The same, by what the second thing is: `NormedSpace K E` where E has only a seminorm.
_SEMI = ("SeminormedAddCommGroup", "SeminormedRing", "SeminormedCommRing", "NonUnitalSeminormedRing")
BY_SECOND = {(name, kind): words for kind in _SEMI for name, words in {
    "NormedSpace": "{1} is a seminormed space over {0}", "NormedAlgebra": "{1} is a seminormed algebra over {0}",
    "InnerProductSpace": "{1} is a space over {0} with an inner product under which a vector other than 0 may be orthogonal to itself"}.items()}
BY_SECOND |= {("PairwiseDisjoint", kind): "the members of the family {1} with index in {0} pairwise " + (
    "intersect only trivially" if BY_KIND["Disjoint", kind] == _TRIVIALLY else "have as small an intersection as they can") for kind in SUBSTRUCTURES}
_COMMUTATIVE = re.compile(r"(?:.*Comm.*Ring|.*Comm.*Semiring|.*Field|Semifield|EuclideanDomain|RCLike)$")
_RING = re.compile(r"(?:.*Ring|.*Semiring)$")


def fitted(words: str, name: str, kinds: list[set[str]]) -> str:
    """The words for `name`, changed where they would not be exact for what it is said of.
    `kinds`: for each thing, what Lean's list of what is given tells of it."""
    short = name.rpartition(".")[2]
    first, second = (kinds + [set(), set()])[:2]
    if any(_RING.match(k) for k in first) and not any(_COMMUTATIVE.match(k) for k in first):
        first = first | {"noncommutative"}
    if short == "Disjoint":  # what one of them is tells what both are: a subspace beside a set stands for its elements
        first, second = {"Set"} if "Set" in first | second else first | second, set()
    for table, has in ((BY_KIND, first), (BY_SECOND, second)):
        for kind in sorted(has):
            if other := table.get((short, kind)):
                return other
    return words


def places(words: str) -> int:
    """How many things the words speak of."""
    return len(set(re.findall(r"\{(\d)\}", words)))


def condition(name: str, count: int) -> str:
    """The words for a condition on so many things, or ""."""
    for key in (name, _BEFORE.sub("", name)):
        for words in (SAID.get(key, ""), ALSO.get((key, count), "")):
            if words and places(words) == count:
                return words
    return ""


# Words that hold for `IsZero X` and not for everything Lean shows as `x.IsZero`.
_NOT_BEHIND = {"IsZero", "IsInitial", "IsTerminal", "Cauchy", "LocallyFinite", "Free", "IsLocalization", "HasCardinalLT", "Pairwise", "IsSeparable",
               "Monad", "Star", "Small", "Top", "Bot", "Min", "Max", "Norm",
               # `x : P.Ring` is an element of the ring that belongs to P, and so for these:
               "Ring", "Group", "Category", "SmallCategory", "AddGroup", "AddGroupWithOne", "Neg", "Inv"}


def behind(name: str, count: int) -> str:
    """The words for a condition Lean writes behind the first thing it is about, `s.Finite`, or ""."""
    if name in BEHIND:
        return BEHIND[name] if places(BEHIND[name]) == count else ""
    return "" if name in _NOT_BEHIND else condition(name, count)


def thing(name: str, count: int) -> str:
    """The words for a kind of thing made from so many others, "a subset of {0}", or ""."""
    words = THINGS.get(name) or THINGS.get(_BEFORE.sub("", name), "")
    return words if words and places(words) == count else ""


def thing_behind(name: str, count: int) -> str:
    """The same where Lean writes it behind the first thing it is made from, `G.Subgraph`."""
    words = {"Opens": "an open subset of {0}", "Subgraph": "a subgraph of {0}", "Walk": "a walk in {0} from {1} to {2}"}.get(name, "")
    return words if words and places(words) == count else ""


# Conditions with the name of a kind of thing: said of what is known to be a fact, or by its name an assumption.
TWICE = {"Cauchy", "LocallyFinite", "Projective", "Free", "Pairwise", "Additive", "Monad", "Star"}


def states(name: str, count: int, is_behind: bool = False) -> bool:
    """Whether this is a condition that is a statement, by the name Lean shows for it."""
    short = _BEFORE.sub("", name)
    return not {name, short} & _STRUCTURES and bool((behind if is_behind else condition)(name, count))
