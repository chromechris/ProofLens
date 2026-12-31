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

from . import formula, words
from .formula import Unread, Writer, read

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


_WORD = re.compile(r"[^\W\d][\w'✝]*")


class _Speaker:
    """Says Lean's entries of one line. `facts`: "name : type" of those that are statements;
    `local`: every name that stands for something around this goal; `things`: those of them that
    stand for a variable; `kinds`: "name : type" of these, which tells what they are."""

    def __init__(self, facts: set[str], local: set[str], things: set[str] = frozenset(), kinds: set[str] = frozenset(),
                 over: dict[str, str] | None = None):
        # A letter may be one thing in one step and another in the next: then a formula with it is left to Lean.
        of_name: dict[str, dict[tuple, str]] = {}
        for name, _, kind in (k.partition(" : ") for k in sorted(kinds)):
            for n in name.split():
                of_name.setdefault(n, {})[(kind.rpartition("→ ")[2].split(" ")[0], "→" in kind)] = kind
        self.unsure = {n for n, found in of_name.items() if len(found) > 1 and not n.startswith("inst")}
        self.kinds: dict[str, set[str]] = {}
        for name, _, kind in (k.partition(" : ") for k in kinds):
            head, *of = kind.split()
            head = head.lstrip("(").rpartition(".")[2]
            if len(of) == 1 and name.startswith("inst"):  # `CommRing R`
                self.kinds.setdefault(of[0], set()).add(head)
            elif "→" not in of and ":" not in of:
                for n in name.split():
                    self.kinds.setdefault(n, set()).add(head)
        self.facts, self.fact_names = facts, {f.partition(" : ")[0] for f in facts} - set(things)
        self.writer = Writer(local, self.fact_names)
        self.writer.types = {n: kind for name, _, kind in (k.partition(" : ") for k in kinds) for n in name.split()}
        everything = "\n".join([*kinds, *facts])
        # Whole numbers may become equal in a ring, 7 = 0 in ZMod 7, unless something says that they do not.
        self.writer.lossy = bool(re.search(r"ZMod|CharP|ExpChar|: (?:\w*Ring|\w*Semiring|\w*Field|AddMonoidWithOne|AddGroupWithOne) ", everything)
                                 ) and not re.search(r"CharZero|IsStrictOrderedRing|IsOrderedRing|RCLike", everything)
        self.writer.convolves = "ArithmeticFunction" in everything or bool({"ζ", "μ", "Λ", "σ"} - set(local)) and "divisors" in everything
        self.over: dict[str, tuple] = {}  # what a variable after ∃ ranges over, where that can be said
        for name, kind in (over or {}).items():
            try:
                tree = read(kind)
                self.writer.write(tree)
            except Unread:
                continue
            if not re.match(r"(?:Type|Sort)\b", kind):
                self.over[name] = tree
        self.leave: set[str] = set()  # signs: a formula with one of them is left as Lean has it

    def read(self, text: str) -> tuple:
        if any(sign in text for sign in self.leave):
            raise Unread("a sign with two meanings")
        if self.unsure and self.unsure & set(_WORD.findall(text)):
            raise Unread("a letter with two meanings")
        return self.ranged(read(text))

    def ranged(self, tree):
        """The formula with what its ∃ range over: Lean prints `∃ U, a ∈ U` also where U is an open set."""
        if not self.over or not isinstance(tree, (tuple, list)):
            return tree
        if len(tree) == 4 and tree[0] in ("some", "only") and isinstance(tree[1], list):
            bound = []
            for names, how, kind, *rest in tree[1]:
                if how != "" or not any(n in self.over for n in names):
                    bound.append((names, how, kind, *rest))
                    continue
                for n in names:
                    how, kind = (":", self.over[n]) if n in self.over else ("", None)
                    if bound and bound[-1][1:3] == (how, kind):
                        bound[-1] = ([*bound[-1][0], n], *bound[-1][1:])
                    else:
                        bound.append(([n], how, kind, *rest))
            if any(how == "" for _, how, *_ in bound):  # `∃ n, y ∈ F` would say it of n as well
                bound = tree[1]
            return (tree[0], bound, self.ranged(tree[2]), self.ranged(tree[3]))
        return type(tree)(self.ranged(part) for part in tree)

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
            said = words.condition(name, len(args))
        # `IsUnit ↑I`: an ideal I as a fractional ideal is a unit, not I among the ideals.
        if said and name in ("IsUnit", "IsNilpotent", "IsSquare", "Irreducible", "Prime") and _carried(args[0]):
            raise Unread("a property of a thing that is carried over")
        return words.fitted(said, name, [self.kind(a) for a in args]).format(*(self.maths(a) for a in args)) if said else ""

    def kind(self, tree) -> set[str]:
        """What is known of a thing: the head of its type and the structures it has."""
        tree = self.bare(tree)
        if tree[0] == "name" and tree[1] in self.kinds:
            return self.kinds[tree[1]]
        if tree[0] == "in" and tree[1] in ("⊓", "⊔", "+", "*") and tree[2] is None:
            return self.kind(tree[3])
        if tree[0] == "app":
            tree = self.bare(tree[1])
        if tree[0] == "name" and not self.writer.known(tree[1]):
            space = tree[1].rpartition(".")[0]
            if space in words.SUBSTRUCTURES or tree[1] in ("LinearMap.ker", "LinearMap.range", "MonoidHom.ker", "MonoidHom.range"):
                return {space if space in words.SUBSTRUCTURES else "Submodule"}
        return {"Submodule"} if tree[0] == "dot" and tree[2] in ("ker", "range") else set()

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
        tree = self.bare(tree)
        if said := self.applied(tree):
            return said
        if tree[0] == "not" and (said := self.applied(tree[1])):
            return said[:-len("not empty")] + "empty" if said.endswith("$ is not empty") else _NOT + said
        if tree[0] == "app" and tree[1] == ("name", "Pairwise") and len(tree[2]) == 1 and not self.writer.known("Pairwise"):
            how = self.bare(tree[2][0])
            family = how[4] if how[:3] == ("in", "on", None) and self.bare(how[3]) == ("name", "Disjoint") else \
                how[2][1] if how[0] == "app" and how[1] in (("name", "Function.onFun"), ("name", "onFun")) \
                and len(how[2]) == 2 and self.bare(how[2][0]) == ("name", "Disjoint") else None
            if family and not self.writer.known("Disjoint"):
                return f"the members of the family {self.maths(family)} are pairwise disjoint"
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
            if not instance and (self.writer.states(tree) or tree[0] == "app" and tree[1][0] == "name"
                                 and tree[1][1].split(".")[-1] in words.TWICE):
                raise Unread("the name of a condition for a kind of thing")
            if tree != ("name", "Type") and (structure := self.applied(tree) or (self.family(tree) if tree[0] == "pi" else "")):
                # A structure's own name is told where something else of the line speaks of it.
                spoken_of = [] if instance else [self.maths(("name", n)) for n in names
                                                 if re.search(r"(?<![\w.'])" + re.escape(n) + r"(?![\w'])", elsewhere)]
                return [([], "", structure + (f" (this is written {_listing(spoken_of)})" if spoken_of else "") + is_)]
            if instance:
                raise Unread("a structure without words")
            who = [self.maths(("name", n)) for n in names]
            if tree == ("name", "Type"):
                return [(who, "is", "a set" + is_)]
            shown = ", ".join(self.writer.symbol(n) for n in names)
            if tree[0] == "pi" and (tree[1][0][1] == "[]" or _is_type(self.bare(tree[1][0][2]) if tree[1][0][2] else tree)
                                    or self.bare(tree[2])[0] == "pi" and self.bare(tree[2])[1][0][1] == "[]"):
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

    def gives(self, tree) -> str:
        """`{α : Type} → [Fintype α] → M α`, whose elements are given for some things only:
        "for every set α, if α is finite, an element of M(α)"."""
        before, out = list(self.writer.bound), []
        try:
            while tree[0] == "pi":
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
            return ", ".join(out) + f", {self.thing(tree) or 'an element of ' + self.maths(tree)}"
        finally:
            self.writer.bound = before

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
            elif len(who) == 1 or verb == "gives," or not _plural(what):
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

    def short(self, code: str) -> str:
        """The same as a formula and nothing but a formula, to stand in the middle of a sentence:
        "replaces the claim $...$ by $...$"."""
        names, colon, kind = code.partition(" : ")
        self.writer.bound = []
        try:
            if not colon or not re.fullmatch(r"[^\s()∀∃{}]+(?: [^\s()∀∃{}]+)*", names):
                return self.cited(self.read(code))
            tree = self.read(kind.partition(" := ")[0])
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


def sentence(line: str, audience: str, facts: set[str], local: set[str], things: set[str] = frozenset(),
             kinds: set[str] = frozenset(), over: dict[str, str] | None = None) -> str:
    """What a line that states a goal says, for one reader. `line`: as the sheet shows it, with
    primes for daggers; `facts`: "name : type" of every statement known around it; `local`: the
    names of everything known around it, `things`: those of variables, `kinds`: "name : type" of these."""
    if audience == "lean_learner":
        return _for_lean_reader(line)
    told = {}  # what the line itself says a letter is goes before what it is elsewhere in the part
    for code in _codes(line):
        name, colon, kind = code.partition(" : ")
        if colon and set(name.split()) <= things:
            told.update(dict.fromkeys(name.split(), kind.partition(" := ")[0]))
    if told:
        kinds = {f"{n} : {kind}" for k in kinds for name, _, kind in [k.partition(" : ")] for n in name.split() if n not in told} \
            | {f"{n} : {kind}" for n, kind in told.items()}
    speaker = _Speaker(facts, local, things, kinds, over)
    for code in _codes(line):  # `p q : α → Prop`: "p x" is a statement
        if (m := re.fullmatch(r"((?:[^\s:()]+ )+): ((?:[^()→:]+ → )*)Prop", code)) and code not in facts:
            speaker.writer.properties.update(dict.fromkeys(m[1].split(), m[2].count("→")))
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
        said.append(f"To be given: {speaker.asked(m[1])}.")
        rest = rest[m.end():]
    if rest.strip():  # a note on the notation, or on what the steps inside prove
        said.append(_note(speaker, rest.strip(), " ".join(said)))
    return " ".join(filter(None, said))
