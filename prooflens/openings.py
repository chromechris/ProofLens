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

from . import formula, linebreaks, words
from .formula import Unread, Writer, evaluated, outer, own_letters, read

_ARROWS = {"⟶": "a morphism", "→*": "a multiplicative homomorphism that takes 1 to 1", "→+": "an additive homomorphism that takes 0 to 0", "→+*": "a ring homomorphism",
           "→ₗ": "a linear map over {0}", "→L": "a continuous linear map over {0}", "→ₐ": "a homomorphism of algebras over {0}",
           "→ₚ": "a positive linear map over {0}", "→o": "a monotone map", "⥤": "a functor", "≃": "a bijection",
           "≃*": "a multiplicative isomorphism", "≃+": "an additive isomorphism", "≃+*": "a ring isomorphism",
           "≃ₜ": "a homeomorphism", "≃ₗ": "a linear isomorphism over {0}", "≃ₐ": "an isomorphism of algebras over {0}",
           "≃o": "an order isomorphism", "≃ᵢ": "a bijection that keeps distances", "≅": "an isomorphism",
           "↪": "an injective map", "↪o": "an order embedding",
           "→₀": "a function that is zero at all but finitely many places", "⊣": "an adjunction",
           "→*₀": "a multiplicative homomorphism that takes 0 to 0 and 1 to 1", "≃*₀": "a multiplicative isomorphism that sends 0 to 0",
           "≌": "an equivalence of categories", "→ₛₗ": "a semilinear map along {0}", "≃ₛₗ": "a semilinear isomorphism along {0}",
           "→SL": "a continuous semilinear map along {0}", "≃SL": "a semilinear isomorphism along {0}, continuous both ways",
           "≃L": "a linear isomorphism over {0}, continuous both ways", "≃ₗᵢ": "a linear isomorphism over {0} that keeps norms",
           "→ₗᵢ": "a linear map over {0} that keeps norms", "→ᵃ": "an affine map over {0}", "≃ᵃ": "an affine isomorphism over {0}",
           "→A": "a continuous homomorphism of algebras over {0}", "→ᴬ": "a continuous affine map over {0}",
           "→ₗ⁅": "a homomorphism of Lie algebras over {0}", "→⋆ₐ": "a homomorphism of algebras over {0} that respects the star",
           "≃⋆ₐ": "an isomorphism of algebras over {0} that respects the star", "→ᵇ": "a bounded continuous function",
           "→g": "a homomorphism of graphs", "↪g": "an embedding of graphs", "≃g": "an isomorphism of graphs",
           "≃ᵐ": "a bijection measurable both ways", "→*o": "a monotone multiplicative homomorphism",
           "≃*o": "an order isomorphism that respects multiplication", "→+*o": "a monotone ring homomorphism"}


def _plural(kind: str) -> str:
    """"a commutative ring" as "commutative rings", "a module over R" as "modules over R"."""
    m = re.match(r"an? (.*?)((?: (?:over|of|on|with|in|under|that|between|for|from|along|to|whose|into|onto|at|as|by|which|between|or|and|"
                 r"modulo|measurable|continuous both|made|given|up|both|inside|preserving|respecting|where|such)\b| \$|,).*|)$", kind)
    head, rest = m[1], m[2]
    if head.endswith("series"):
        return head + rest
    if not re.search(r"[a-z]$", head) or " that embeds " in rest or re.match(r" (?:or|and|as)\b", rest):
        return ""
    head = head[:-1] + "ies" if re.search(r"[^aeiou]y$", head) else head[:-2] + "ices" if head.endswith("rix") else \
        head[:-2] + "es" if head.endswith("sis") else head[:-1] + "ves" if head.endswith("sheaf") else head + "es" if re.search(r"(?:s|x|z|ch|sh)$", head) else head + "s"
    return head + rest


def _listing(things: list[str]) -> str:
    return things[0] if len(things) == 1 else ", ".join(things[:-1]) + " and " + things[-1]


def _and(things: list[str]) -> str:
    if len(things) == 2 and "," in re.sub(r"\$[^$]*\$", "", things[0]):
        return ", and ".join(things)
    return things[0] if len(things) == 1 else " and ".join(things) if len(things) == 2 else ", ".join(things[:-1]) + ", and " + things[-1]


def _bounded(said: str) -> str:
    """A statement in front of "and" or "if and only if": a "not" that would seem to reach over
    what follows is closed in by quotation marks."""
    return f"“{said}”" if said.startswith(_NOT) else said


def _formula(said: str) -> bool:
    """Whether what is said is one formula and nothing else."""
    return said.startswith("$") and said.endswith("$") and said.count("$") == 2


_NOT = "it is not true that "
_EVERYTHING = (("name", "univ"), ("name", "Set.univ"), ("name", "Finset.univ"))
_SET_KINDS = {"Set", "Finset"}
_FILTERS = {"Filter", "Ultrafilter"}
_MEASURES = {"Measure", "OuterMeasure", "ProbabilityMeasure", "FiniteMeasure", "SignedMeasure", "ComplexMeasure", "VectorMeasure"}


def _between_arrows(kind: str) -> list[str]:
    """The A, B and C of the type `A → B → C`."""
    depth, parts = 0, [""]
    for word in re.split(r"( )", kind):
        if word == "→" and depth == 0:
            parts.append("")
        else:
            depth += sum(ch in "([{⟨" for ch in word) - sum(ch in ")]}⟩" for ch in word)
            parts[-1] += word
    return [p.strip() for p in parts]


def _of_what(kind, heads: set[str]):
    """The X of `Set X` or `Measure X`."""
    kind = kind[1] if kind and kind[0] == "round" else kind
    return kind[2][0] if kind and kind[0] == "app" and kind[1][0] == "name" and kind[1][1].rpartition(".")[2] in heads else None


def _side_of(kind, which: int):
    """The A (0) or the B (-1) of `f : A → B`, also for a map with more to it."""
    kind = kind[1] if kind and kind[0] == "round" else kind
    return (kind[3] if which == 0 else kind[4]) if kind and kind[0] == "in" and (kind[1] == "→" or kind[1] in _ARROWS) \
        and kind[1] not in ("⟶", "⥤", "≅", "≌", "⊣") else None


_WORD = re.compile(r"[^\W\d][\w'✝]*")


class _Speaker:
    """Says Lean's entries of one line. `facts`: "name : type" of those that are statements;
    `local`: every name that stands for something around this goal; `things`: those of them that
    stand for a variable; `kinds`: "name : type" of these, which tells what they are."""

    def __init__(self, facts: set[str], local: set[str], things: set[str] = frozenset(), kinds: set[str] = frozenset(),
                 over: dict[str, str | dict[str, str]] | None = None, here: dict[str, tuple[str, bool]] | None = None):
        # `here`: what the names of the very goal are, and whether that is a statement. It goes
        # before what the same names are in other steps.
        here = here or {}
        kinds = {f"{n} : {kind}" for k in kinds for name, _, kind in [k.partition(" : ")] for n in name.split() if n not in here} \
            | {f"{n} : {kind}" for n, (kind, states) in here.items() if not states}
        # A letter may be one thing in one step and another in the next: then a formula with it is left to Lean.
        of_name: dict[str, dict[tuple, str]] = {}
        for name, _, kind in (k.partition(" : ") for k in sorted(kinds)):
            for n in name.split():
                of_name.setdefault(n, {})[(kind.rpartition("→ ")[2].split(" ")[0], "→" in kind)] = kind
        self.unsure = {n for n, found in of_name.items() if len(found) > 1 and not n.startswith("inst")}
        self.kinds: dict[str, set[str]] = {}
        self.values: dict[str, set[tuple[int, str]]] = {}  # of `X : ι → Set M`: that it takes one thing and gives a Set
        for name, _, kind in (k.partition(" : ") for k in kinds):
            head, *of = kind.split()
            head = head.lstrip("(").rpartition(".")[2]
            if len(of) == 1 and name.startswith("inst"):  # `CommRing R`
                self.kinds.setdefault(of[0], set()).add(head)
            elif "→" not in of and ":" not in of:
                for n in name.split():
                    self.kinds.setdefault(n, set()).add(head)
            elif len(parts := _between_arrows(kind)) > 1:
                for n in name.split():
                    self.values.setdefault(n, set()).add((len(parts) - 1, parts[-1].split()[0].lstrip("(").rpartition(".")[2]))
        self.all_kinds = kinds
        self.facts = facts
        self.paired: list[tuple] = []  # what `pairs` wrote out
        self.fact_names = ({f.partition(" : ")[0] for f in facts} - set(things) | {n for n, (_, states) in here.items() if states}) \
            - {n for n, (_, states) in here.items() if not states}
        self.writer = Writer(local, self.fact_names)
        says: dict[str, set[str]] = {}
        for name, _, what in (f.partition(" : ") for f in facts):
            says.setdefault(name, set()).add(what)
        says.update({n: {what} for n, (what, states) in here.items() if states})
        for name, found in says.items():
            if len(found) == 1 and name in self.fact_names:
                self.writer.stated[name] = next(iter(found))
                try:
                    self.writer.proved[name] = evaluated(read(*found))
                except Unread:
                    pass
        self.writer.types = {n: kind for name, _, kind in (k.partition(" : ") for k in kinds) for n in name.split() if n not in self.unsure}
        several: dict[str, set[str]] = {}
        for name, _, kind in (k.partition(" : ") for k in kinds):
            for n in name.split():
                several.setdefault(n, set()).add(kind)
        self.sure = {n for n, found in several.items() if len(found) == 1}  # what these are does not change from step to step
        everything = "\n".join([*kinds, *facts])
        # Whole numbers may become equal in a ring, 7 = 0 in ZMod 7, unless something says that they do not.
        self.writer.lossy = bool(re.search(r"ZMod|CharP|ExpChar|: (?:\w*Ring|\w*Semiring|\w*Field|AddMonoidWithOne|AddGroupWithOne) ", everything)
                                 ) and not re.search(r"CharZero|IsStrictOrderedRing|IsOrderedRing|RCLike", everything)
        self.writer.convolves = "ArithmeticFunction" in everything or bool({"ζ", "μ", "Λ", "σ"} - set(local)) and "divisors" in everything
        # What a variable after ∃ ranges over, where that can be said; and the same for one formula, by its text.
        self.over: dict[str, tuple] = {}
        self.over_in: dict[str, dict[str, tuple]] = {}
        for name, kind, ranges in [(n, k, self.over) for n, k in (over or {}).items() if isinstance(k, str)] + [
                (n, k, self.over_in.setdefault(said, {})) for said, own in (over or {}).items() if isinstance(own, dict) for n, k in own.items()]:
            try:
                tree = evaluated(read(kind), frozenset(self.writer.local))
                self.writer.write(tree)
            except Unread:
                continue
            if not re.match(r"(?:Type|Sort)\b", kind):
                ranges[name] = tree
        self.leave: set[str] = set()  # signs: a formula with one of them is left as Lean has it
        self.in_lean: set[str] = set()  # facts told in Lean's words, as they read the same as others: a note on one quotes them too
        self.supposing = False  # whether what is told is assumed of things that are any whatever
        # The structures that give a space its topology, by the names Lean has for them, and whether a space has two.
        self.structures: dict[str, set[str]] = {}
        spaces: dict[str, set[str]] = {}
        for name, _, kind in (k.partition(" : ") for k in kinds):
            head, _, space = kind.partition(" ")
            for n in name.split():
                if n.startswith("inst"):
                    self.structures.setdefault(n, set()).add(head)
                if head in _WITH_A_TOPOLOGY and (n in here or not here):
                    spaces.setdefault(space, set()).add(head if n.startswith("inst") else n)
        # One that is put on ℝ, or on the maps between two spaces, stands beside the one that Mathlib gives these.
        self.rivals = any(len(found) > 1 or not re.fullmatch(_WORD.pattern, space) or space not in local for space, found in spaces.items()) or any(
            re.search(r"(?:^|→ )TopologicalSpace\b(?!\.)", kind) and not name.startswith("inst") for name, _, kind in (k.partition(" : ") for k in kinds))

    def read(self, text: str) -> tuple:
        if any(sign in text for sign in self.leave):
            raise Unread("a sign with two meanings")
        tree = read(text)
        if self.unsure and self.unsure & outer(tree):  # one that the formula brings in itself has that meaning only
            raise Unread("a letter with two meanings")
        tree = self.ranged(self.topologies(tree) if "[" in text else tree, {**self.over, **self.over_in.get(text, {})})
        if ("fun " in text or ")." in text or "⟩." in text or "}." in text) and (value := evaluated(tree, frozenset(self.writer.local))) != tree \
                and (self.writes(value) or not self.writes(tree)):
            tree = value
        tree = own_letters(tree, self.writer.local)
        tree = self.spaces(tree, {}) if "univ" in text else tree
        return self.pairs(tree) if "airwise " in text else tree

    def writes(self, tree) -> bool:
        """Whether a formula can be made of this."""
        writer = self.writer
        before = writer.bound, {text: set(of) for text, of in writer.hidden.items()}, writer.keeps, writer.seen
        writer.bound, writer.keeps, writer.seen = [], None, None
        try:
            return bool(writer.write(tree))
        except Unread:
            return False
        finally:
            writer.bound, writer.hidden, writer.keeps, writer.seen = before

    # --- `IsOpen[t] s`, for the topology t

    def topologies(self, tree):
        """The formula without the topologies that Lean names in it, where each is the one its space has."""
        if not isinstance(tree, (tuple, list)):
            return tree
        if len(tree) == 3 and tree[0] == "for" and all(map(self.own_topology, tree[2])):
            return ("name", tree[1])
        return type(tree)(self.topologies(part) for part in tree)

    def own_topology(self, tree) -> bool:
        """Whether this is the topology that a space has anyway, by its one structure or by Mathlib's rule for spaces
        of that kind, and nothing around it knows a second one of the same space."""
        name = tree[1] if tree[0] == "name" else ""
        if self.rivals or not name:
            return False
        first, _, rest = name.partition(".")
        if first in self.structures:
            return (self.structures[first] == {"TopologicalSpace"} and not rest) or (
                self.structures[first] <= _WITH_A_TOPOLOGY - {"TopologicalSpace"} and rest.endswith("toTopologicalSpace"))
        return not self.writer.known(first) and _BY_RULE.fullmatch(name) is not None

    def ranged(self, tree, over: dict[str, tuple]):
        """The formula with what its ∃ range over: Lean prints `∃ U, a ∈ U` also where U is an open set."""
        if not over or not isinstance(tree, (tuple, list)):
            return tree
        if len(tree) == 4 and tree[0] in ("some", "only") and isinstance(tree[1], list):
            bound = []
            for names, how, kind, *rest in tree[1]:
                if how != "" or not any(n in over for n in names):
                    bound.append((names, how, kind, *rest))
                    continue
                for n in names:
                    how, kind = (":", over[n]) if n in over else ("", None)
                    if bound and bound[-1][1:3] == (how, kind):
                        bound[-1] = ([*bound[-1][0], n], *bound[-1][1:])
                    else:
                        bound.append(([n], how, kind, *rest))
            if any(how == "" for _, how, *_ in bound):  # `∃ n, y ∈ F` would say it of n as well
                bound = tree[1]
            return (tree[0], bound, self.ranged(tree[2], over), self.ranged(tree[3], over))
        return type(tree)(self.ranged(part, over) for part in tree)

    # --- `univ`: all of a space, which Lean does not name

    def spaces(self, tree, bound: dict[str, tuple | None]):
        """The formula with the space itself where Lean has `univ`, if what stands beside it tells which: `μ univ` is
        μ(X) for a measure μ on X, and `s = univ` is s = X for a subset s of X."""
        if not isinstance(tree, (tuple, list)) or not tree:
            return tree
        if len(tree) > 1 and isinstance(tree[1], list) and all(isinstance(b, tuple) and len(b) == 3 and isinstance(b[0], list) for b in tree[1]):
            bound = {**bound, **{n: kind if how == ":" else None for names, how, kind in tree[1] for n in names}}
        parts = [self.spaces(part, bound) for part in tree]
        everything = [i for i, part in enumerate(parts) if part in _EVERYTHING and not self.writer.known(part[1])]
        if tree[0] == "in" and len(tree) == 5 and {3, 4} & set(everything):
            other = parts[3 if 4 in everything else 4]
            kind = self.type_of(other, bound)
            if tree[1] in ("∈", "∉"):  # `x ∈ univ` is about the space of x, `univ ∈ F` about that of the sets in F
                space = kind if 4 in everything else _of_what(kind, _FILTERS) or _of_what(_of_what(kind, _SET_KINDS), _SET_KINDS)
            else:
                space = _side_of(kind, 0 if tree[1] == "''" else -1) if tree[1] in ("''", "⁻¹'") else \
                    _of_what(kind, _SET_KINDS) if tree[1] in ("=", "≠", "⊆", "⊂", "∪", "∩", "\\", "≤", "⊓", "⊔") else None
            if space and self.can_be_said(space):
                parts[3 if 3 in everything else 4] = space
        elif tree[0] == "app" and isinstance(tree[2], list):
            args = parts[2]
            for i, arg in enumerate(args):
                if arg in _EVERYTHING and not self.writer.known(arg[1]):
                    space = _of_what(self.type_of(parts[1], bound), _MEASURES) if len(args) == 1 else \
                        _side_of(self.type_of(args[i - 1], bound), 0) if i and parts[1][0] == "name" and re.search(r"On(?:Nhd)?$", parts[1][1]) else None
                    if space and self.can_be_said(space):
                        args[i] = space
        return type(tree)(parts)

    def can_be_said(self, tree) -> bool:
        try:
            return bool(self.writer.write(tree)) and not _speaks_of_types(tree)
        except Unread:
            return False

    def type_of(self, tree, bound: dict[str, tuple | None]):
        """What kind of thing an expression is, read, as far as the names in it tell. Or None."""
        tree = tree[1] if tree[0] == "round" else tree
        if tree[0] == "name":
            if tree[1] in bound:
                return bound[tree[1]]
            try:
                return self.writer._bare(read(self.writer.types[tree[1]])) if tree[1] in self.sure else None
            except Unread:
                return None
        if tree[0] == "list" and tree[1]:
            of = self.type_of(tree[1][0], bound)
            return of and ("app", ("name", "Set"), [of])
        if tree[0] == "in" and tree[1] in ("∪", "∩", "\\"):
            return self.type_of(tree[3], bound) or self.type_of(tree[4], bound)
        if tree[0] == "in" and tree[1] in ("''", "⁻¹'"):
            of = _side_of(self.type_of(tree[3], bound), -1 if tree[1] == "''" else 0)
            return of and ("app", ("name", "Set"), [of])
        if tree[0] == "app" and tree[1] in (("name", "Set.range"), ("name", "range")) and len(tree[2]) == 1 and not self.writer.known(tree[1][1]):
            of = _side_of(self.type_of(tree[2][0], bound), -1)
            return of and ("app", ("name", "Set"), [of])
        if tree[0] == "app":
            of = self.type_of(tree[1], bound)
            for _ in tree[2]:
                of = _side_of(of, -1)
            return of
        return None

    def maths(self, tree, needs: int = 0) -> str:
        return "$" + self.writer.write(tree, needs) + "$"

    # --- statements

    def applied(self, tree) -> str:
        """`IsOpen s` and its like in words, or ""."""
        tree = self.bare(tree)
        head, args = (self.bare(tree[1]), tree[2]) if tree[0] == "app" else (tree, [])
        if head[0] not in ("name", "dot"):
            return ""
        first, rest = self.writer.split(head[1]) if head[0] == "name" else ("", [])
        if first or head[0] == "dot":  # s.Finite, (f x).Prime: behind the first thing it is about
            subject, name = (("name", first), rest[-1]) if first else (head[1], head[2])
            for field in rest[:-1]:
                subject = ("dot", subject, field)
            args = [subject, *args]
            said = words.behind(name, len(args))
        else:
            name = head[1]
            if self.writer.known(name):
                return ""
            if re.fullmatch(r"(?:Filter\.)?Tendsto", name) and len(args) == 3:
                return self.limit(*args)
            if name == "Fact" and len(args) == 1:
                return self.applied(args[0])
            if name in ("Minimal", "Maximal") and len(args) == 2 and (said := self.extreme(name.lower(), *args)):
                return said
            said = words.condition(name, len(args))
        # `IsUnit ↑I`: an ideal I as a fractional ideal is a unit, not I among the ideals.
        if said and name in ("IsUnit", "IsNilpotent", "IsSquare", "Irreducible", "Prime") and _carried(args[0]):
            raise Unread("a property of a thing that is carried over")
        kinds = [self.members(a) if i and name == "PairwiseDisjoint" else self.kind(a) for i, a in enumerate(args)]
        return words.fitted(said, name, kinds).format(*(self.maths(a) for a in args)) if said else ""

    def extreme(self, how: str, which, thing) -> str:
        """`Minimal (fun y => y ∈ s) x` as "x is a minimal element of s", and `Minimal (fun k => 0 < k ∧ p k) n` as
        "n is minimal with 0 < n ∧ p(n)"; "" for a property that is not written out."""
        which, thing = self.bare(which), self.bare(thing)
        if which[0] != "lambda" or len(which[1]) != 1 or len(which[1][0][0]) != 1:
            return ""
        (own,), body = which[1][0][0], self.bare(which[2])
        if body[:3] == ("in", "∈", None) and self.bare(body[3]) == ("name", own) and not formula.mentions(body[4], own):
            return f"{self.maths(thing)} is a {how} element of {self.maths(body[4])}"
        if thing[0] != "name" or "." in thing[1] or thing[1] != own and formula.mentions(body, thing[1]) or self.writer._open(body, 0):
            return ""
        return f"{self.maths(thing)} is {how} with {self.maths(formula.called(body, own, thing[1]))}"

    def kind(self, tree) -> set[str]:
        """What is known of a thing: the head of its type and the structures it has."""
        while tree[0] == "round":
            tree = tree[1]
        if tree[:2] == ("cast", "↑") and (has := self.kind(tree[2]) & set(words.SUBSTRUCTURES)):
            return {"Submodule"} if has & words.WITHIN_SUBSPACES else {"Set"}  # an ideal, as the set of its elements
        tree, args = self.bare(tree), []
        if tree[0] == "name" and tree[1] in self.kinds:
            return self.kinds[tree[1]]
        if tree[0] == "in" and tree[1] in ("⊓", "⊔", "+", "*", "∆", "\\") and tree[2] is None:
            return self.kind(tree[3]) or (self.kind(tree[4]) if tree[1] in ("⊓", "⊔", "∆", "\\") else set())
        while tree[0] == "app":
            tree, args = self.bare(tree[1]), [*tree[2], *args]
        if tree[0] not in ("name", "dot"):
            return set()
        first, rest = self.writer.split(tree[1]) if tree[0] == "name" else ("", [tree[2]])
        if not first and tree[0] == "name" and self.writer.known(tree[1]):
            return {head for count, head in self.values.get(tree[1], ()) if count == len(args)}
        space, _, name = rest[-1].rpartition(".")
        if space.rpartition(".")[2] in words.SUBSTRUCTURES:
            return {space.rpartition(".")[2]}
        if name in words.SUBSPACES and words.SUBSPACES[name] in (0, len(args)):
            return {"Submodule"}
        if name not in ("ker", "range"):
            return set()
        # The kernel or the range of a map. That of a filter is a set, and so is the range of a plain function.
        some = {"a part of its own kind"}  # least among its kind: 0, or the image of the whole numbers
        if space:  # LinearMap.ker f
            is_map = space.endswith("Hom") or space.rpartition(".")[2] in ("LinearMap", "Weight")
            return set() if not is_map else {"Submodule"} if name == "ker" or not space.endswith(("RingHom", "AlgHom")) else some
        if first and len(rest) == 1:  # f.ker
            of = self.writer.types.get(first, "")
            return set() if not re.search(r" →(?:[ₗ*+ₐ]|SL|L\[)", of) else {"Submodule"} if name == "ker" or not re.search(r" →(?:\+\*|ₐ)", of) else some
        return some if (first or tree[0] == "dot" and not self.kind(tree[1]) & (_FILTERS | {"Setoid"})) and not args else set()

    def pairs(self, tree):
        """`Pairwise fun i j => p i j` as what it is defined to be, ∀ i j, i ≠ j → p i j, and `s.Pairwise fun i j => p i j` with
        i and j in s. That any two things "are related by i ↦ (j ↦ p(i, j))" is no way to say it."""
        if isinstance(tree, list):
            return [self.pairs(x) for x in tree]
        if not isinstance(tree, tuple):
            return tree
        tree = tuple(self.pairs(x) for x in tree)
        if tree[0] != "app" or len(tree) != 3 or not tree[2]:
            return tree
        head, args = self.bare(tree[1]), tree[2]
        if head[0] == "dot" and head[2] == "Pairwise":
            of = [head[1]]
        elif head[0] == "name" and head[1].rpartition(".")[2] == "Pairwise":
            first, rest = self.writer.split(head[1])
            if first and rest == ["Pairwise"]:
                of = [("name", first)]
            elif head[1] == "Pairwise" and not self.writer.known("Pairwise"):
                of = []
            elif head[1] == "Set.Pairwise" and len(args) == 2:
                of, args = [args[0]], args[1:]
            else:
                return tree
        else:
            return tree
        how = self.bare(args[0])
        if len(args) != 1 or how[0] != "lambda":
            return tree
        binders, body = how[1], how[2]
        if len(binders) == 1 and len(binders[0][0]) == 1 and (inner := self.bare(body))[0] == "lambda":
            binders, body = [*binders, *inner[1]], inner[2]
        names = [n for b in binders for n in b[0]]
        if len(names) != 2 or names[0] == names[1] or "_" in names or any(formula.mentions(x, n) for x in of for n in names):
            return tree
        said = ("in", "→", None, ("in", "≠", None, *(("name", n) for n in names)), body)
        said = ("all", [([names[0]], "∈", of[0])], ("all", [([names[1]], "∈", of[0])], said, None), None) if of else ("all", binders, said, None)
        self.paired.append(said)
        return said

    def for_different(self, tree) -> str:
        """What `pairs` wrote out as "p(i, j) for all i ≠ j in s", where p(i, j) is short enough to have a plain end; or "".
        Not where it begins with "some multiple of ...": that could be taken for one that does for all of them."""
        if tree not in self.paired:
            return ""
        of = tree[1][0][2] if tree[1][0][1] == "∈" else None
        differ, body = (tree[2][2] if of else tree[2])[3:]
        body = self.bare(body)
        if body[0] not in ("app", "name") and (body[0] != "in" or body[1] not in formula.RELATIONS):
            return ""
        where, before = f" in {self.maths(of)}" if of else "", list(self.writer.bound)
        try:
            self.writer.enter([([differ[3][1], differ[4][1]], "", None)])
            what = self.side(body)
            return f"{what} for all {self.maths(differ)}{where}" if what.startswith("$") and " for all " not in what else ""
        finally:
            self.writer.bound = before

    def members(self, family) -> set[str]:
        """The same of the members of a family, `p` or `fun i => p i`."""
        family = self.bare(family)
        if family[0] == "lambda" and len(family[1]) == 1 and len(family[1][0][0]) == 1:
            return self.kind(family[2])
        return {head for count, head in self.values.get(family[1], ()) if count == 1} if family[0] == "name" else set()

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

    def clause(self, tree) -> str:
        """A statement in words whose end is plain to see, so that more may follow it; or ""."""
        said = self._clause(tree)
        if said and self.writer.seen is not None:
            said = "[…]" if (part := self.bare(tree)) in self.writer.leaves else said
            self.writer.seen.append((part, said))
        return said

    def _clause(self, tree) -> str:
        tree = self.bare(tree)
        if said := self.applied(tree) or self.for_different(tree):
            return said
        if tree[0] == "not" and (said := self.applied(tree[1])):
            return said[:-len("not empty")] + "empty" if said.endswith("$ is not empty") else _NOT + said
        if tree[0] == "app" and tree[1] == ("name", "Pairwise") and len(tree[2]) == 1 and not self.writer.known("Pairwise"):
            how = self.bare(tree[2][0])
            family = how[4] if how[:3] == ("in", "on", None) and self.bare(how[3]) == ("name", "Disjoint") else \
                how[2][1] if how[0] == "app" and how[1] in (("name", "Function.onFun"), ("name", "onFun")) \
                and len(how[2]) == 2 and self.bare(how[2][0]) == ("name", "Disjoint") else None
            if family and not self.writer.known("Disjoint"):
                how = words.fitted("the members of the family {1} are pairwise disjoint", "PairwiseDisjoint", [set(), self.members(family)])
                return how.replace(" with index in {0}", "").format("", self.maths(family))
            return f"any two different things are related by {self.maths(how)}"
        return ""

    def side(self, tree) -> str:
        """The same, or a formula that may stand there."""
        return self.clause(tree) or self.whole(tree)

    def isa(self, tree) -> bool:
        """Whether this is a statement, as far as its form or its name tells."""
        return self.writer.states(tree) or bool(self.clause(tree))

    def statement(self, tree, inside: bool = False) -> str:
        """A statement: in words as far as this file has them, else as a formula. `inside`: it
        stands behind "if ..., then"."""
        tree = self.bare(tree)
        if said := self.clause(tree):
            return said
        if tree[0] == "app" and tree[1] == ("name", "Fact") and len(tree[2]) == 1:
            return self.statement(tree[2][0])
        before = list(self.writer.bound)
        try:
            said = self.spelled(tree, inside)
        except Unread:
            said = ""
        self.writer.bound = before
        return said or self.maths(tree)

    def spelled(self, tree, inside: bool) -> str:
        """A statement made of others, in words; "" where a formula says it as well or better."""
        if tree[0] in ("all", "pi"):
            return self.for_all(tree)
        if tree[0] == "some":
            return self.there_is(tree)
        if tree[0] == "in" and tree[1] in ("↔", "∧") and tree[2] is None:
            if self.clause(tree[3]) or self.clause(tree[4]):
                a, b = self.side(tree[3]), self.side(tree[4])
                if a == b and self.bare(tree[3]) != self.bare(tree[4]):
                    raise Unread("two sides that look alike")  # with ↑x on one of them, or two kinds of sheaf
                if a and b:
                    said = f"{_bounded(a)} if and only if {b}" if tree[1] == "↔" else f"{_bounded(a)}, and {b}"
                    return "it holds that " + said if inside and tree[1] == "↔" else said
        if tree[0] == "in" and tree[1] == "→" and self.isa(tree[3]):
            given = self.side(tree[3])
            then = self.statement(tree[4], inside=True)
            if given == then and self.bare(tree[3]) != self.bare(tree[4]):
                raise Unread("two sides that look alike")
            if given and not (_formula(given) and _formula(then)):
                return f"if {given}, then {then}"
        return ""

    def for_all(self, tree) -> str:
        """"for all x in X, if s is open, then f is continuous at x"; "" where nothing in it has
        words, and one formula says it."""
        before = list(self.writer.bound)
        try:
            return self._for_all(tree)
        finally:
            self.writer.bound = before

    def _for_all(self, tree) -> str:
        parts, words_ = [], False
        while True:
            tree = self.bare(tree)
            if tree[0] == "in" and tree[1] == "→" and self.isa(tree[3]):
                binders, tree = [([], ":", tree[3])], tree[4]
            elif tree[0] in ("all", "pi"):
                binders, tree = tree[1], tree[2]
            else:
                break
            for names, how, kind in binders:
                if how == "[]" or how == ":" and self.isa(kind):
                    said = self.clause(kind) or (self.family(self.bare(kind)) if self.bare(kind)[0] == "pi" else "")
                    if not said:
                        if how == "[]":
                            raise Unread("a structure without words")
                        said = self.whole(kind)
                        if not said:
                            raise Unread("a condition with an open end")
                    words_ = words_ or not _formula(said)
                    if any(formula.mentions(tree, n) for n in names) and how == "[]":
                        raise Unread("a structure that is spoken of")
                    self.writer.enter([(names, how, kind)], proofs=how == ":")
                    kind_, text = "if", said
                else:
                    if kind is not None and _is_type(self.bare(kind)):
                        self.writer.enter([(names, how, kind)])
                        text = ("every set " if len(names) == 1 else "all sets ") + _listing([f"${self.writer.symbol(n)}$" for n in names])
                        words_, kind_ = True, "set"
                    else:
                        self.writer.enter([(names, how, kind)])
                        kind_, text = "all", f"${self.writer.member(names, how, kind)}$"
                if parts and parts[-1][0] == kind_ and kind_ != "set":
                    parts[-1][1].append(text)
                else:
                    parts.append((kind_, [text]))
        end = self.statement(tree, inside=any(k == "if" for k, _ in parts))
        if not words_ and _formula(end):
            return ""
        if parts and parts[-1] == ("if", [end]):
            raise Unread("two sides that may be different and look alike")
        said = [f"for all {_listing(t)}" if k == "all" else f"for {t[0]}" if k == "set" else
                f"if {' and if '.join(t)}" if any(x.startswith(_NOT) for x in t[:-1]) else f"if {_and(t)}" for k, t in parts]
        out = ""
        for (kind_, _), one in zip(parts, said):
            out += one + (", then " if kind_ == "if" else ", ")
        return out + end

    def there_is(self, tree) -> str:
        """"there is x in X such that s is open and such that ..."; "" where nothing in it has words."""
        lead, sets = [], []
        while (tree := self.bare(tree))[0] == "some" and tree[1][0][1] != "[]" and not any(self.writer.fact(b) for b in tree[1]):
            for names, how, kind in tree[1]:
                self.writer.enter([(names, how, kind)])
                if kind is None:
                    lead += [f"${self.writer.symbol(n)}$" for n in names]
                elif _is_type(self.bare(kind)):
                    sets += names
                    lead.append(("a set " if len(names) == 1 else "sets ") + _listing([f"${self.writer.symbol(n)}$" for n in names]))
                else:
                    lead.append(f"${self.writer.member(names, how, kind)}$")
            tree = tree[2]
        if not lead:
            return ""
        parts = []
        while True:
            tree = self.bare(tree)
            if tree[0] == "in" and tree[1] == "∧":
                parts.append(self.side(tree[3]))
                tree = tree[4]
            elif tree[0] == "some" and len(tree[1]) == 1 and self.writer.fact(tree[1][0]):
                parts.append(self.side(tree[1][0][2]))
                self.writer.enter(tree[1], proofs=True)
                tree = tree[2]
            else:
                break
        parts.append(self.statement(tree))
        if not all(parts) or not sets and all(map(_formula, parts)):
            return ""
        return f"there {'is' if len(lead) == 1 and ',' not in lead[0].split(' : ')[0].split(chr(92) + 'in')[0] else 'are'} {_listing(lead)} " \
            + _and([f"such that {p}" for p in parts])

    def whole(self, tree) -> str:
        """A side of an "and" or an "if and only if" that has no words of its own: only a formula
        whose end is plain to see may stand there."""
        tree = self.bare(tree)
        return self.maths(tree) if tree[0] in ("app", "name", "in", "not") and not self.writer._open(tree, 0) else ""

    # --- what is given

    def entry(self, code: str, elsewhere: str, gone: bool = False) -> list[tuple[list[str], str, str]]:
        """One entry of the list of what is given, or of what is `gone`, as [(who, "is", what)] or [([], "", clause)]."""
        self.writer.bound = []  # as it was before a formula that was given up half way
        names_, _, rest = code.partition(" : ")
        names = names_.split()
        kind, value = formula.defined(rest)
        instance = all(n.startswith("inst") for n in names)
        if all(f"{n} : {kind}" in self.facts for n in names) and names:
            try:
                return [([], "", self.statement(self.read(kind)))]
            except Unread:
                return [([], "", f"`{kind}`")]
        try:
            tree = ("name", "Type") if _TYPE.fullmatch(kind) else self.bare(self.read(kind))
            what = self.read(value) if value else ()
            is_ = f", namely {self.maths(what)}" if value else ""
            if kind == "Prop":
                return [([self.maths(("name", n)) for n in names], "is", "a statement" + is_)]
            if not instance and (self.writer.states(tree) or tree[0] == "app" and tree[1][0] == "name"
                                 and tree[1][1].split(".")[-1] in words.TWICE):
                raise Unread("the name of a condition for a kind of thing")
            structure = "" if tree == ("name", "Type") else self.applied(tree) or (self.family(tree) if tree[0] == "pi" else "")
            if structure and not instance and not self.supposing and tree[:2] == ("app", ("name", "Fintype")):
                # `have := Fintype.ofFinite ι`: that ι is finite is not new, only the set that Lean now has for it.
                structure = f"a finite set that contains every element of {self.maths(tree[2][0])}"
            if structure and gone and not instance and any(
                    k.partition(" : ")[2] == kind and not set(k.partition(" : ")[0].split()) <= set(names) for k in self.all_kinds):
                # Of `A B : Lattice α` only A is gone, or taken apart: α is a lattice as before.
                which = "one of the structures" if len(names) == 1 else "structures"
                return [([], "", f"{_listing([self.maths(('name', n)) for n in names])}, {which} by which {structure}{is_}")]
            if structure:
                # A structure's own name is told where something else of the line speaks of it.
                spoken_of = [] if instance else [self.maths(("name", n)) for n in names
                                                 if re.search(r"(?<![\w.'])" + re.escape(n) + r"(?![\w'])", elsewhere)]
                if value and not structure.startswith("a finite set ") and not (structure.endswith(" has a chosen element") and self.bare(what)[0] == "angle"):
                    is_ = is_.replace(", namely ", ", given by ", 1)  # M is a module over R, given by compHom(M, f)
                return [([], "", structure + (f" (this is written {_listing(spoken_of)})" if spoken_of else "") + is_)]
            if instance:
                raise Unread("a structure without words")
            who = [self.maths(("name", n)) for n in names]
            if tree == ("name", "Type"):
                return [(who, "is", "a set" + is_)]
            shown = ", ".join(self.writer.symbol(n) for n in names)
            if tree[0] == "pi" and (tree[1][0][1] == "[]" or _is_type(self.bare(tree[1][0][2]) if tree[1][0][2] else tree)
                                    or self.bare(tree[2])[0] == "pi" and self.bare(tree[2])[1][0][1] == "[]") or self.on_terms(tree):
                return [(who, "gives,", self.gives(tree) + is_)]
            if thing := self.thing(tree):
                return [(who, "is", thing + is_)]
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

    def on_terms(self, tree) -> bool:
        """Whether this is `(a : α) → a ∈ s → β`, a function that has a value only where something holds."""
        before, terms = list(self.writer.bound), False
        try:
            while tree[0] == "pi" or tree[:3] == ("in", "→", None) and self.isa(tree[3]):
                terms = terms or tree[0] == "in"
                if tree[0] == "pi":
                    self.writer.enter(tree[1])
                tree = self.bare(tree[4] if tree[0] == "in" else tree[2])
            return terms and not self.isa(tree)
        finally:
            self.writer.bound = before

    def gives(self, tree) -> str:
        """`{α : Type} → [Fintype α] → M α`, whose elements are given for some things only:
        "for every set α, if α is finite, an element of M(α)"."""
        before, out = list(self.writer.bound), []
        try:
            while tree[0] == "pi" or tree[:3] == ("in", "→", None) and self.isa(tree[3]):
                if tree[0] == "in":
                    out.append("if " + (self.side(tree[3]) or f"${self.writer.write(tree[3], 26)}$"))
                    tree = self.bare(tree[4])
                    continue
                names, how, kind = tree[1][0]
                bare = self.bare(kind)
                if how == "[]" or self.writer.states(bare):
                    said = self.side(kind) if how != "[]" else self.clause(kind)
                    if not said:
                        raise Unread("a structure without words")
                    out.append(f"if {said}")
                    self.writer.enter(tree[1], proofs=how == ":")
                elif _is_type(bare):
                    self.writer.enter(tree[1])
                    out.append(("for every set " if len(names) == 1 else "for all sets ") + _listing([f"${self.writer.symbol(n)}$" for n in names]))
                else:
                    self.writer.enter(tree[1])
                    out.append(f"for all ${self.writer.member(names, how, kind)}$")
                tree = self.bare(tree[2])
            if _speaks_of_types(tree):
                raise Unread("Type")
            return ", ".join(out) + f", {self.one_of(tree)}"
        finally:
            self.writer.bound = before

    def one_of(self, tree) -> str:
        """What a function gives: "a subset of X", "a morphism from X to Y", "an element of A"."""
        if thing := self.thing(tree):
            return thing
        if tree[0] == "in" and (tree[1] in _ARROWS or tree[1:3] == ("→", None)) and not any(
                side[0] == "in" and (side[1] in _ARROWS or side[1] == "→") for side in map(self.bare, tree[3:5])):
            kind = _ARROWS[tree[1]].format(self.maths(tree[2]) if tree[2] else "") if tree[1] in _ARROWS else "a function"
            return f"{kind} from {self.maths(tree[3])} to {self.maths(tree[4])}"
        return "an element of " + self.maths(tree)

    def thing(self, tree) -> str:
        """The kind of thing something is, "a subset of X", or ""."""
        head, args = (self.bare(tree[1]), tree[2]) if tree[0] == "app" else (tree, [])
        if head[0] != "name" or self.writer.known(head[1]):
            return ""
        first, rest = self.writer.split(head[1])
        if first:
            args = [("name", first), *args]
        said = (words.thing_behind(rest[0], len(args)) if len(rest) == 1 else "") if first else words.thing(head[1], len(args))
        return words.fitted(said, rest[0] if first else head[1], [self.kind(a) for a in args]).format(*(self.maths(a) for a in args)) if said else ""

    def family(self, tree) -> str:
        """`(i : ι) → Group (G i)`: "for all i, G(i) is a group"; "" without words for the structure."""
        binders, body = tree[1], self.bare(tree[2])
        if binders[0][1] == "[]" or self.writer.states(binders[0][2]) or _is_type(self.bare(binders[0][2])):
            end = body
            while end[0] in ("all", "pi") or end[:2] == ("in", "→"):
                end = self.bare(end[4] if end[0] == "in" else end[2])
            return self.for_all(tree) if self.isa(end) else ""
        self.writer._enter(binders)
        try:
            inner = self.family(body) if body[0] == "pi" else self.applied(body)
            return f"for all ${self.writer.member(*binders[0])}$, {inner}" if inner else ""
        finally:
            self.writer._leave()

    def given(self, codes: list[str], elsewhere: str, gone: bool = False) -> str:
        """Everything a goal gives, or what is `gone`, in Lean's order, with neighbours of one kind said together.
        `elsewhere`: the rest of the line, where a name that a structure has may be used."""
        said: list[tuple[list[str], str, str]] = []
        shown = _RENAMING.sub(lambda m: m[0] if self.told_anew(m[1], m[2]) else "", elsewhere)
        elsewhere = " ".join(c for c in _codes(shown) if c not in codes)
        for i, code in enumerate(codes):
            others = " ".join([*codes[:i], *codes[i + 1:], elsewhere])
            said += self.entry(code, others, gone)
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
            if parts and who and parts[-1][0] and parts[-1][1:] == (verb, what) and not _BY_VALUE.search(what):
                parts[-1][0].extend(who)
                continue
            parts.append((list(who), verb, what))
        clauses = []
        for who, verb, what in parts:
            if not who:
                clauses.append(what)
            elif len(who) == 1 or verb == "gives," or not _plural(what):
                clauses += [f"{w} {verb} {what}" for w in who]
            else:
                clauses.append(f"{_listing(who)} are {_plural(what)}")
        clauses = [c for i, c in enumerate(clauses) if c not in clauses[:i]]  # finite by `Finite κ` and by `Fintype κ`
        return "; ".join(clauses[:-1]) + "; and " + clauses[-1] if len(clauses) > 1 else clauses[0]

    def told_anew(self, was: str, now: str) -> bool:
        """Whether the reader is told that what was written `was` is written `now` from here on. They are not told the names
        of facts, nor of structures that were given none."""
        return not {was, now} & {f.partition(" : ")[0] for f in self.facts} and not _NAMELESS.match(was)

    def told_as_one(self, codes: list[str]) -> list[list[str]]:
        """Of these facts, those that Lean writes differently and `given` says once, because they read the same: a family
        over ℕ and the same over ℕ+, `0 < n` and `0 < ↑n`. (`Fact p` is only Lean's wrapping of p.)"""
        read = {}
        for code in codes:
            if code in self.facts:
                kind = code.partition(" : ")[2]
                for who, _, clause in self.entry(code, ""):
                    if not who and "`" not in clause:
                        read.setdefault(clause, []).append(kind[6:-1] if re.fullmatch(r"Fact \((.*)\)", kind) else kind)
        return [several for kinds in read.values() if len(several := list(dict.fromkeys(kinds))) > 1]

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

    def cited(self, tree) -> str:
        """A statement in the middle of a sentence: its words stand in quotation marks."""
        said = self.statement(tree) if self.isa(tree) or tree[0] in ("all", "some") else self.maths(tree)
        return said if _formula(said) else "“" + said.replace("“", "‘").replace("”", "’") + "”"

    def asked(self, code: str) -> str:
        """What is to be given where a goal asks for an object."""
        self.writer.bound = []
        try:
            tree = self.bare(self.read(code))
            if thing := self.thing(tree):
                return thing
            if said := self.applied(tree):
                return f"the data by which {said}"
        except Unread:
            pass
        return "an element of " + self.short(code)

    def name(self, name: str) -> str:
        """A variable that is spoken of, whatever it stands for."""
        try:
            return self.maths(("name", name)) if re.fullmatch(r"[^\W\d][\w']*", name) else f"`{name}`"
        except Unread:
            return f"`{name}`"

    def short(self, code: str) -> str:
        """The same as a formula and nothing but a formula, to stand in the middle of a sentence:
        "replaces the claim $...$ by $...$"."""
        names, colon, kind = code.partition(" : ")
        self.writer.bound = []
        try:
            if not colon or not re.fullmatch(r"[^\s()∀∃{}]+(?: [^\s()∀∃{}]+)*", names):
                return self.cited(self.read(code))
            tree = self.read(formula.defined(kind)[0])
            if names.startswith("inst") or all(f"{n} : {kind}" in self.facts for n in names.split()):
                return self.cited(tree)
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

# Structures that give a space a topology, and what Lean calls the topology of a space that has it by a general rule.
# With `_` Mathlib prints the one that Lean finds for the space by itself (Mathlib/Util/DelabNonCanonical.lean).
_WITH_A_TOPOLOGY = {"TopologicalSpace", "UniformSpace", "PseudoEMetricSpace", "EMetricSpace", "PseudoMetricSpace", "MetricSpace", "RCLike", "Valued"} | {
    f"{a}Normed{b}" for a in ("", "Semi", "Nontrivially", "Densely") for b in (
        "Group", "AddGroup", "CommGroup", "AddCommGroup", "Ring", "CommRing", "Field", "DivisionRing", "AddTorsor")} | {
    f"Semi{b}" for b in ("normedGroup", "normedAddGroup", "normedCommGroup", "normedAddCommGroup", "normedRing", "normedCommRing")}
_BY_RULE = re.compile(r"_|(?:Pseudo(?:E)?MetricSpace\.toUniformSpace|UniformSpace)\.toTopologicalSpace|Pi\.topologicalSpace"
                      r"|instTopologicalSpace(?:Subtype|Prod)?")
_NAMELESS = re.compile(r"inst|this(?![\w])")  # what Lean itself calls a thing that was given no name
_CODES = r"((?:`[^`]*`(?:, )?)+)"
_LABEL = re.compile(r"(?:\(inside the step of line \d+\) )?(?:The goal Lean labels `[^`]*`\. |Case `[^`]*`\. )?")
_GIVEN = re.compile(r"(Given |Besides what the proof started with: |New here: )" + _CODES + r"\. ")
_AGAIN = re.compile(r"The (`[^`]*`(?:, `[^`]*`)*) here (is a new (?:variable|fact), brought in by (?:this case|an earlier step); it is not the earlier (`[^`]*`)"
                    r"|are new (?:variables|facts), brought in by (?:this case|an earlier step); they are not the earlier ones)\. ")
_GONE = re.compile(r"No longer available: " + _CODES + r"\. ")
_BY_VALUE = re.compile(r", (?:namely|given by) ")  # what stands behind it is one thing's own
_RENAMING = re.compile(r"[Tt]he earlier `([^`]*)` is now shown as `([^`]*)`")
_RENAMED = re.compile(r"The earlier (`[^`]*` is now shown as `[^`]*`(?:, the earlier `[^`]*` is now shown as `[^`]*`)*)\. ")
_PROVE = re.compile(r"To prove: `([^`]*)`\.")
_GIVE = re.compile(r"To give: an element of `([^`]*)` \(this goal asks for an object, not for the proof of a statement\)\.")
_FOCUS = re.compile(r"In focus, inside `conv`: `([^`]*)`\. ?")
_WHOLE = re.compile(r"This step as a whole (.*?)\. Below are the (?:tactic )?steps written inside it"
                    r"(?:, each block with the goal Lean records for it)?\.", re.S)
_NOW = {"Given ": "What is given: ", "New here: ": "New here: ",
        "Besides what the proof started with: ": "Known here, besides what the proof started with: "}


def _carried(tree) -> bool:
    """Whether the thing is written as carried over from another kind, `↑I`."""
    return tree[0] == "cast" or tree[0] == "round" and _carried(tree[-1])


# The notes the Exact reading has on Lean's notation speak of its signs; here is ordinary notation.
_NOTES = [
    (re.compile(r"A `/` between natural numbers, here and below, rounds down \(`7 / 2 = 3`\)\."),
     "Division of natural numbers rounds down, here and below, also where it is written as a fraction: $7 / 2$ is $3$."),
    (re.compile(r"A `/` between integers, here and below, gives an integer \(it rounds\)\."),
     "Division of integers gives an integer (it rounds), here and below, also where it is written as a fraction."),
    (re.compile(r"A `-` between natural numbers, here and below, stops at 0 \(`2 - 5 = 0`\)\."),
     "Subtraction of natural numbers stops at 0, here and below: $2 - 5$ is $0$."),
    (re.compile(r"`⨍`, here and below, is an average: the integral, divided by the measure of the whole space \(or of the set named after `in`\)\."
                r" It is not the integral itself\. Where that measure is 0 or infinite, it is 0\."),
     "The sign $\\fint$ stands for an average, here and below: the integral, divided by the measure of the set under the sign (of the whole "
     "space, if there is none). Where that measure is $0$ or infinite, the average is $0$."),
    # The rule by which an induction on a known fact goes: this reader is not told its name.
    (re.compile(r"\(by the cases of the rule `[^`]*`\)"), "(by a rule for facts of this kind)"),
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
    # Of two facts that read the same, a note on one says in Lean's words which.
    return re.sub(r"`([^`]*)`", lambda c: c[0] if keep and c[1].startswith("Tendsto ") or c[1] in speaker.in_lean else speaker.short(c[1]), text).strip()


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


def _now_written(speaker: _Speaker, names: list[str]) -> list[str]:
    """The sentence on what goes by another name now, `names` in turn the earlier and the present one. The
    reader is not told the names of facts, nor of structures."""
    pairs = [(a, b) for a, b in zip(names[::2], names[1::2]) if speaker.told_anew(a, b)]
    return ["The earlier " + ", the earlier ".join(
        f"{speaker.name(a)} is now written {speaker.name(b)}" for a, b in pairs) + "."] if pairs else []


def _as_a_whole(speaker: _Speaker, effect: str) -> list[str]:
    """What a step with steps of its own does, a sentence for each thing."""
    put = lambda text: re.sub(r"`([^`]*)`", lambda c: speaker.short(c[1]), text)
    if effect.startswith("splits "):
        from .steps import cases  # they are told as those of a single step are
        if each := cases(speaker, effect):
            return [f"This part splits the goal into {len(each)} goals, each to be proved separately: {'. '.join(each)}."]
        return [f"This part {put(_unlabelled(speaker, effect)).replace('splits this into', 'splits the goal into', 1)}."]
    said = []
    for phrase in map(str.strip, _phrases(effect)):
        if m := re.fullmatch(r"introduces " + _CODES, phrase):
            said.append(f"This part brings in: {speaker.given(_codes(m[1]), effect)}.")
        elif m := re.fullmatch(r"adds the known facts? " + _CODES, phrase):
            codes = _codes(m[1])
            said.append("This part adds the known fact" + (" that " if len(codes) == 1 else "s: ") + speaker.given(codes, "") + ".")
        elif m := re.fullmatch(r"(changes the known fact) `[^`]*` from (`[^`]*`) to (`[^`]*`)", phrase) \
                or re.fullmatch(r"(replaces the claim) (`[^`]*`) by (`[^`]*`)(?: \(a backward step.*\))?", phrase):
            what, was, now = "claim" if m[1].endswith("claim") else "known fact", put(m[2]), put(m[3])
            other = was == now and m[2] != m[3]
            said.append(f"This part replaces the {what} {was} by {'one that reads the same here' if other else now}"
                        + (", which it now suffices to prove." if what == "claim" else ".")
                        + (f" Lean tells them apart as {m[2]} and {m[3]}." if other else ""))
        elif m := re.fullmatch(r"the earlier (`[^`]*` is now shown as `[^`]*`(?:, the earlier `[^`]*` is now shown as `[^`]*`)*)", phrase):
            said += _now_written(speaker, _codes(m[1]))
        elif m := re.fullmatch(r"changes the type of " + _CODES + " from " + _CODES + " to " + _CODES, phrase):
            was, now = (speaker.given([f"{_codes(m[1])[0]} : {_codes(kind)[0]}"], effect) for kind in (m[2], m[3]))
            said.append(f"Instead of {was} there is now {now}." if _formula(was) and _formula(now) else f"“{was}” now reads “{now}”.")
        elif re.match(r"[a-z]+s ", phrase):
            said.append(f"This part {put(phrase)}.")
        else:
            said.append(put(phrase[:1].upper() + phrase[1:]) + ".")
    return said


def writer(facts: set[str], local: set[str], things: set[str] = frozenset(), kinds: set[str] = frozenset(),
           over: dict[str, str | dict[str, str]] | None = None, here: dict[str, tuple[str, bool]] | None = None):
    """A function that sets one formula of Lean's in ordinary notation, "$...$"; None for one that fixed code cannot read."""
    speaker = _Speaker(facts, local, things, kinds, over, here)

    def write(code: str) -> str | None:
        try:
            return speaker.maths(speaker.read(code))
        except (Unread, RecursionError):
            return None

    return write


def sentence(line: str, audience: str, facts: set[str], local: set[str], things: set[str] = frozenset(),
             kinds: set[str] = frozenset(), over: dict[str, str | dict[str, str]] | None = None,
             here: dict[str, tuple[str, bool]] | None = None) -> str:
    """What a line that states a goal says, for one reader. `line`: as the sheet shows it, with
    primes for daggers; `facts`: "name : type" of every statement known around it; `local`: the
    names of everything known around it, `things`: those of variables, `kinds`: "name : type" of
    these; `here`: what each name is in the very goal, and whether that is a statement."""
    if audience == "lean_learner":
        return _for_lean_reader(line)
    return with_remarks(told_apart(lambda apart: _in_formulas(line, facts, local, things, kinds, over, here, apart)), local, line)


def _two_kinds(line: str) -> set[str]:
    """The signs that stand for two things in a line. Where one `/` rounds and another does not, only Lean's text tells them apart."""
    return set(re.findall(r"Not every `(.)` (?:here|in this part) is of that kind", line))


TITLE, IN_FULL = 90, 100  # letters and signs: a claim with more than 100 is cut down to 90 for a title
_KIND_OF_CLAIM = {"=": "an equation", "≤": "an inequality", "<": "an inequality", "≥": "an inequality", ">": "an inequality",
                  "↔": "an equivalence", "→": "an implication", "⊆": "an inclusion", "⊇": "an inclusion", "∣": "a divisibility",
                  "⊂": "a strict inclusion", "≡": "a congruence", "∈": "a membership statement", "∉": "a non-membership statement"}


_IN = {"case": "in this case", "assumed": "in the case assumed", "base": "in the base case", "step": "in the inductive step"}


def title(kind: str, code: str, role: str, *known, line: str = "", meant: tuple = ((), ())) -> str:
    """What stands above a part of a proof: what the part proves (`Node.proves`), in the words of the sentence below it that
    states the claim, and whether only in one case (`role`, see `principles.roles`). Of a long claim it says what kind of
    statement it is, which its outermost sign tells for certain. `known`: as in `sentence`. `line`: what the sheet says
    of the goal, for its notes on the notation. `meant`: what the claim does not show by itself (`model.meant_in`)."""
    if role in ("reduced", "enough"):
        return f"Why the {'case assumed' if role == 'reduced' else 'new claim'} is enough"
    said = _title(kind, code, known, line, meant)
    if role not in _IN or kind not in ("claim", "object") or said == "Part of the proof":
        return said
    word, _, what = said.partition(" ")  # not at the end, where it could belong to the last clause of the claim only
    return f"{word}, {_IN[role]}, {what}"


def _seems_trivial(speaker, code: str) -> bool:
    """`𝓝 0 ≤ 𝓝 0`, with two topologies on one space, or `gcd = gcd`: a claim whose two sides Lean prints alike,
    and which would hold by itself if they were. (`0 = 0` and `a + b = a + b` hide nothing.)"""
    try:
        tree = speaker.bare(speaker.read(code))
    except (Unread, RecursionError):
        return False
    while tree[0] in ("all", "pi"):
        tree = speaker.bare(tree[2])

    def whole(x) -> bool:
        return x[0] == "number" or x[0] == "name" and x[1] in speaker.writer.local or x[0] in ("round", "neg") and whole(x[1]) or \
            x[0] == "in" and x[1] in ("+", "-", "*", "/", "^", "•") and whole(x[3]) and whole(x[4])

    if tree[0] != "in" or tree[1] not in ("=", "≤", "≥", "↔", "⊆", "⊇", "∣") or tree[3] != tree[4] or whole(tree[3]):
        return False
    halves = [(text[:at.start()], text[at.end():]) for text in [" ".join(code.split())] for at in re.finditer(rf" {re.escape(tree[1])} ", text)]
    return any(a == b or a.endswith(", " + b) for a, b in halves)  # in Lean's own text: `↑↑n = ↑n` shows what differs


MEANT = re.compile(r" \((?:(?:division|subtraction) of |in Lean a |sqrt rounds |the 0 before )[^()]*\)")  # as `as_meant` puts it


def as_meant(said: str, code: str, known: tuple, arithmetic, elsewhere) -> str:
    """The formula of a title or a heading with what it does not show by itself (`model.meant_in`). It stands alone there, and
    `d = 1`, said of the integers modulo p, is another statement than the one that a reader takes it for. "" where that
    cannot be said in a few words."""
    for relation, of in elsewhere:
        speaker = _Speaker(*known)
        where = speaker.short(of)
        try:
            tree = speaker.bare(speaker.read(code))
            while tree[0] in ("all", "pi", "not"):
                tree = speaker.bare(tree[1] if tree[0] == "not" else tree[2])
            whole = len(elsewhere) == 1 and tree == speaker.bare(speaker.read(relation))
        except (Unread, RecursionError):  # by itself the relation may have a letter that means two things in the proof
            whole = False
        if not whole or "`" in where:
            return ""
        said += f" in {where}"
    divides, notes = re.search(r"\\frac| / ", said), []
    if "natDiv" in arithmetic and divides:
        notes.append("division of natural numbers rounds down")
    if "natSub" in arithmetic and " - " in said:
        notes.append(f"{'their subtraction' if notes else 'subtraction of natural numbers'} stops at 0")
    if "intDiv" in arithmetic and divides:
        notes.append("division of integers gives an integer")
    if "divZero" in arithmetic and divides:
        notes.append("in Lean a division by 0 has a value")
    if "natSqrt" in arithmetic and "sqrt}" in said:
        notes.append("sqrt rounds down")
    if any(_ZERO_OF.search(part) for part in said.split("$")[1::2]):
        notes.append("the 0 before a bracket is a function")
    return said + (f" ({', and '.join(notes)})" if notes else "")


def _title(kind: str, code: str, known: tuple, line: str, meant: tuple) -> str:
    if kind == "claim" and code == "False":
        return "Derivation of a contradiction"
    if kind in ("claim", "object"):
        def say(apart: frozenset[str]):
            speaker = _Speaker(*known)
            speaker.writer.apart = apart
            speaker.leave = _two_kinds(line)
            return speaker.quoted(code) if kind == "claim" else speaker.asked(code), speaker.writer.hidden

        said = "" if kind == "claim" and _seems_trivial(_Speaker(*known), code) else told_apart(say)
        if "`" in said or linebreaks.width(said) > IN_FULL:
            said = _outline(kind, code, known, line)
        if said and (said := as_meant(said, code, known, *meant)):
            return ("Proof that " if kind == "claim" else "Construction of ") + said
        if kind == "object":
            return "Construction of an object"
        try:
            speaker = _Speaker(*known)
            tree = speaker.bare(speaker.read(code))
            while tree[0] in ("all", "pi"):
                tree = speaker.bare(tree[2])
        except (Unread, RecursionError):
            tree = ("",)
        sign = tree[1] if tree[0] == "in" else tree[0]
        if sign in ("∧", "∨"):
            parts, rest = 1, tree
            while rest[0] == "in" and rest[1] == sign:
                parts, rest = parts + 1, speaker.bare(rest[4])
            return f"Proof of {parts} statements" if sign == "∧" else f"Proof that one of {parts} statements holds"
        if sign in _KIND_OF_CLAIM:
            return "Proof of " + _KIND_OF_CLAIM[sign]
        return {"some": "Proof of an existence statement", "only": "Proof of existence and uniqueness", "≠": "Proof that two things are different",
                "not": "Proof that a statement is false", "∀ᵐ": "Proof that something holds almost everywhere",
                "∀ᶠ": "Proof that something holds eventually"}.get(sign, "Part of the proof")
    return {"enough": "Why the new claim is enough", "other": "The other direction", "rewrite": "Rewriting " + code,
            "several": code, "step": "Details of one step"}.get(kind, "Part of the proof")


_GAP = re.compile(re.escape(formula.LEFT_OUT) + r"|\[…\]")
_GAPS = 4  # with more of them a title is a riddle
_OF_UNTOLD_KIND = re.compile(r"\\(?:forall|exists) [^,]*:[^,]*\\to " + re.escape(formula.LEFT_OUT))  # ∀ P : ℕ → […], where P is a property


def _outline(kind: str, code: str, known: tuple, line: str) -> str:
    """A claim that is too long for a title, or that has a part no formula can be made of, with "[…]" for what is left out.
    "" where nothing much would be left. What is said is said word for word in the sentence below the title."""
    seen: list[tuple[tuple, str]] = []
    nothing = False

    def say(apart: frozenset[str]):
        nonlocal nothing
        speaker = _Speaker(*known)
        speaker.writer.apart = apart
        speaker.leave = _two_kinds(line)
        try:
            tree = speaker.bare(speaker.read(code))
        except (Unread, RecursionError):
            return "", {}
        keeps = [tree]  # what the statement hangs on: ∀ x, P → Q hangs on P → Q, and that on Q
        while tree[0] in ("all", "pi", "some", "only", "not", "∀ᵐ", "∀ᶠ", "∃ᶠ") or tree[:2] == ("in", "→"):
            tree = speaker.bare(tree[4] if tree[0] == "in" else tree[1] if tree[0] == "not" else tree[2])
            keeps.append(tree)
        speaker.writer.keeps, speaker.writer.leaves, speaker.writer.seen = keeps, leaves, []
        said = speaker.quoted(code) if kind == "claim" else speaker.asked(code)
        gone = [part for part, text in speaker.writer.seen if _GAP.fullmatch(text)]

        def empty(part) -> bool:  # "[…] = […]", "[…](x)"
            part = speaker.bare(part)
            return part in gone or part[0] == "in" and empty(part[3]) and empty(part[4]) or part[0] == "app" and empty(part[1])

        nothing = empty(tree)
        seen[:] = [(part, text) for part, text in speaker.writer.seen if part not in keeps]
        return said, speaker.writer.hidden

    def told(more: list[tuple]) -> tuple[str, int]:
        nonlocal leaves
        leaves = more
        said = told_apart(say)
        good = said and not nothing and "`" not in said and len(_GAP.findall(said)) <= _GAPS
        return (said, linebreaks.width(said)) if good and not _OF_UNTOLD_KIND.search(said) else ("", 0)

    leaves: list[tuple] = []
    said, width = told([])
    while said and width > TITLE and len(leaves) < 4:
        before, pieces = leaves, {}
        for part, text in seen:
            if (times := said.count(text)) and not _GAP.fullmatch(text):
                pieces[repr(part)] = width - times * (linebreaks.width(text if "$" in text else f"${text}$") - 3), part
        fits = sorted((p for p in pieces.values() if p[0] <= TITLE), key=lambda p: -p[0])  # the smallest cut that is enough
        for _, part in [*fits[:5], *sorted((p for p in pieces.values() if p[0] > TITLE), key=lambda p: p[0])[:2]]:
            shorter = told([*before, part])
            if shorter[0] and shorter[1] < width:
                said, width = shorter
                break
        else:
            return ""
    return said if width <= TITLE else ""


_ZERO_OF = re.compile(r"(?<![\w.}^_])0\(")  # 0(2a), where the 0 is a function


def with_remarks(said: str, local: set[str], line: str) -> str:
    """The sentence, and what a formula in it does not show by itself. What `univ` is: Mathlib has other things of that
    name, a polynomial, which takes arguments, and a cardinal and an ordinal number, which Lean prints with their
    universes. And that the 0 of `0 (2 * a)` is a function: a product is never written that way, but it is read that way."""
    whole = re.search(r"(\\operatorname\{(?:Finset\.|Set\.)?univ)(?:\}(?!\()|\.)", said)
    if whole and "univ.{" not in line and local.isdisjoint({"univ", "Set.univ", "Finset.univ"}):
        said += f" Here ${whole[1]}}}$ stands for a whole set or space, which Lean's line does not name."
    if any(_ZERO_OF.search(part) for part in said.split("$")[1::2]):
        said += " Here the $0$ in front of a bracket is a function, not a factor."
    return said


def told_apart(say) -> str:
    """What `say` makes of a line. It returns the sentence and what it wrote with dots: where two things came
    out alike, `xn h k` and `xn h' k` both as xn(⋯, k), it is asked again with these told in full."""
    apart: frozenset[str] = frozenset()
    for _ in range(9):
        said, hidden = say(apart)
        alike = {text for text, of in hidden.items() if len(of) > 1} - apart
        if not alike:
            break
        apart |= alike
    return said


def _in_formulas(line: str, facts: set[str], local: set[str], things: set[str], kinds: set[str], over: dict[str, str | dict[str, str]] | None,
                 here: dict[str, tuple[str, bool]] | None, apart: frozenset[str]) -> tuple[str, dict[str, set[tuple]]]:
    """The sentence for a line that states a goal, and what in it was written with dots."""
    told = {}  # what the line itself says a letter is goes before what it is elsewhere in the part
    for code in _codes(line):
        name, colon, kind = code.partition(" : ")
        if colon and set(name.split()) <= things:
            told.update({n: (formula.defined(kind)[0], False) for n in name.split()})
    if lost := _GONE.search(line):  # a fact that is gone, told in the names of today, is still a fact
        known_facts = {f.partition(" : ")[0] for f in facts}
        facts = facts | {c for c in _codes(lost[1]) for name, _, what in [c.partition(" : ")]
                         if name in known_facts and not any(f"{n} : {what}" in kinds for n in name.split())}
    speaker = _Speaker(facts, local, things, kinds, over, told | (here or {}))
    speaker.writer.apart = apart
    for code in _codes(line):  # `p q : α → Prop`: "p x" is a statement
        if (m := re.fullmatch(r"((?:[^\s:()]+ )+): ((?:[^()→:]+ → )*)Prop", code)) and code not in facts:
            speaker.writer.properties.update(dict.fromkeys(m[1].split(), m[2].count("→")))
    speaker.leave = _two_kinds(line)
    rest, said = line[_LABEL.match(line).end():], []
    if m := _WHOLE.match(rest):
        said += _as_a_whole(speaker, m[1]) + ["Its steps are set out below."]
        same = lambda c: "that" if f"changes the known fact `{c[1]}` from " in m[1] else "a"  # (the reader is not told the names of facts)
        rest = re.sub(r"the known fact `([^`]*)`(?=: what they work on is an expression in focus)", lambda c: same(c) + " known fact", rest[m.end():])
        if rest.strip():
            said.append(_note(speaker, rest.strip(), " ".join(said)))
        return " ".join(filter(None, said)), speaker.writer.hidden
    known: list[str] = []
    if m := _GIVEN.match(rest):
        known = _codes(m[2])
        said.append(_NOW[m[1]] + speaker.given(_codes(m[2]), rest[m.end():]) + ".")
        if one := speaker.told_as_one(known):
            said.append(f"Facts that read the same are told as one here; Lean has them as "
                        f"{'; '.join(_listing([f'`{c}`' for c in several]) for several in one)}.")
            speaker.in_lean |= {c for several in one for c in several}
        rest = rest[m.end():]
    lost = _GONE.search(rest)
    # A name that stands for one thing among what is known and for another among what is gone.
    both = {n for c in known if c not in facts for n in c.partition(" : ")[0].split()} \
        & {n for c in (_codes(lost[1]) if lost else []) if c not in facts for n in c.partition(" : ")[0].split()}
    by_name: list[str] = []
    while found := _AGAIN.match(rest):  # brought in by this case, and by an earlier step
        by_name, rest = by_name + _codes(found[1]), rest[found.end():]
    twice = [c for c in by_name if c not in speaker.fact_names and not c.startswith("inst")]
    twice += sorted(n for n in both if n not in twice and not n.startswith("inst"))
    if twice:  # (the reader is not told the names of facts)
        new = [speaker.name(c) for c in twice]
        said.append(f"The {new[0]} here is new; it is not the earlier {new[0]}." if len(new) == 1
                    else f"The {_listing(new)} here are new; they are not the earlier ones.")
    if m := _GONE.match(rest):
        # A fact that only changed its name is still there for a reader who is not told the names.
        still = {c.partition(" : ")[2] for c in known if c in speaker.facts}
        gone = [c for c in _codes(m[1]) if not (c in speaker.facts and c.partition(" : ")[2] in still)]
        # `0 < ↑n` is gone and `0 < n` is known: for this reader nothing is gone.
        heard = {(w, what) for c in known if c in speaker.facts for who, _, what in speaker.entry(c, "") for w in who or [""]}
        gone = [c for c in gone if c not in speaker.facts or any(re.search(r"(?<![\w.'])" + re.escape(n) + r"(?![\w'])", c) for n in twice)
                or not {(w, what) for who, _, what in speaker.entry(c, "") for w in who or [""]} <= heard]
        if gone:
            old = [speaker.name(n) for n in twice if any(re.search(r"(?<![\w.'])" + re.escape(n) + r"(?![\w'])", c) for c in gone)]
            meant = f", where {_listing(old)} still {'means' if len(old) == 1 else 'mean'} the earlier {'one' if len(old) == 1 else 'ones'}" if old else ""
            said.append(f"No longer available{meant}: " + speaker.given(gone, rest[m.end():], gone=True) + ".")
        rest = rest[m.end():]
    if m := _RENAMED.match(rest):
        said += _now_written(speaker, _codes(m[1]))
        rest = rest[m.end():]
    if m := _FOCUS.match(rest):
        said.append(f"The expression in focus: {speaker.short(m[1])}.")
        rest = rest[m.end():]
    elif m := _PROVE.match(rest):
        said.append(f"To prove: {(claim := speaker.quoted(m[1]))}.")
        rest = rest[m.end():]
        # `1 < ↑b` where `1 < b` is known, or two kinds of norm: in ordinary notation nothing seems to be left to prove.
        for what in dict.fromkeys(c.partition(" : ")[2] for c in known if c in speaker.facts and "`" not in claim):
            if what != m[1] and speaker.quoted(what) == claim:
                said.append(f"Lean tells this claim apart from the fact above that reads the same: the fact is `{what}`, and the claim is `{m[1]}`.")
                for one, code in (("known fact", what), ("claim", m[1])):  # a note on the notation says of which it speaks
                    rest = re.sub(rf"(?<=\. |: )(?=`{re.escape(code)}` is )", f"The {one} ", rest)
        if _seems_trivial(speaker, m[1]):
            said.append("Both sides read the same here. Lean does not print everything: if they are not the same, they differ in "
                        "something that it leaves out, such as which order or which topology is meant.")
    elif m := _GIVE.match(rest):
        said.append(f"To be given: {speaker.asked(m[1])}.")
        rest = rest[m.end():]
    if rest.strip():  # a note on the notation, or on what the steps inside prove
        said.append(_note(speaker, rest.strip(), " ".join(said)))
    return " ".join(filter(None, said)), speaker.writer.hidden
