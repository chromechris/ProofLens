"""Three more things fixed code can hold a sentence to, by looking at Lean's own lines.

- Renamed variables. A step that brings in a new `s` over an old one makes Lean's record show
  the old one as `s'`. Models tell the new one as s' too, which is the other set.
- Hypotheses left out. A sentence that says what is given may leave a condition out, and then
  states something the proof does not prove. The missing ones are added in Lean's words.
- Objects misread. `0 univ`, a measure applied to a set, told as a product; a bracket told as
  a pairing; a map said to go into something that its type does not name."""
from __future__ import annotations

import re

from .compose import _GREEK

_MATH = re.compile(r"\$[^$]*\$")
_FORMULA = re.compile(r"\$[^$]*\$|`[^`\n]+`")
_REMARK = re.compile(r"(?:the )?earlier `([^`]+)` is now shown as `([^`]+)`(?:, )?")
_LATEX_OF = {letter: name for name, letter in _GREEK.items() if not name.startswith("var")}
_OF_OLD = re.compile(r"\b(?:earlier|original|previous|former|old)\b", re.I)


def _spelled(name: str) -> str:
    """A pattern for a variable's name, without its primes, as a formula writes it."""
    bare = name.rstrip("'")
    return r"\\" + _LATEX_OF[bare] + r"\s*" if bare in _LATEX_OF else r"(?<![A-Za-z\\'])" + re.escape(bare)


def _used(name: str, text: str) -> bool:
    return bool(re.search(r"(?<![\w.'])" + re.escape(name) + r"(?![\w'])", text))


def _clauses(text: str) -> list[str]:
    """The sentence cut at its commas, semicolons and full stops, formulas left whole."""
    hidden = _FORMULA.sub(lambda m: "x" * len(m[0]), text)
    cuts = [0] + [m.end() for m in re.finditer(r"[,;.](?=\s)|\band\b", hidden)] + [len(text)]
    return [text[a:b] for a, b in zip(cuts, cuts[1:])]


def _renamed(quoted: str) -> list[tuple[str, str]]:
    return [(a, b) for a, b in _REMARK.findall(quoted) if b.rstrip("'") == a.rstrip("'") and len(b) > len(a)]


def put_new_names_right(text: str, quoted: str) -> str:
    """Where the lines bring in a new `s`, show the old one as `s'` and do not use s' for
    anything else, every s' of the sentence that is not about the old one is the new s."""
    own = _REMARK.sub("", quoted)
    swaps = [(new, old) for new, old in _renamed(quoted) if _used(new, own) and not _used(old, own)]
    if not swaps:
        return text
    done = []
    for clause in _clauses(text):
        if not _OF_OLD.search(clause):
            for new, old in swaps:
                primes, wanted = len(old) - len(old.rstrip("'")), len(new) - len(new.rstrip("'"))
                clause = _FORMULA.sub(lambda m, p=_spelled(old), k=primes, w=wanted: re.sub(
                    f"({p})" + rf"(?:'{{{k}}}(?!')|\^\{{?(?:\\prime\s*){{{k}}}\}}?)", lambda n: n[1] + "'" * w, m[0]), clause)
        done.append(clause)
    return "".join(done)


def wrong_newcomer(text: str, quoted: str) -> str:
    """"introducing x''" where the line introduces x' and x'' is the earlier one."""
    renamed = _renamed(quoted)
    new = set()
    for part in re.findall(r"[Ii]ntroduces ((?:`[^`]+`(?:, | and )?)+)", quoted):
        for code in re.findall(r"`([^`]+)`", part):
            new |= set(code.split(" : ")[0].split())
    for name, old in renamed:
        if name not in new or old in new:
            continue
        said = _spelled(old) + "'" * (len(old) - len(old.rstrip("'"))) + "(?!')"
        for m in re.finditer(r"\bintroduc(?:es?|ing)\b", text, re.I):
            for clause in _clauses(text[m.end():])[:3]:
                for formula in _FORMULA.findall(clause):
                    if re.match(r"[$`]\s*(?:[\w', ]+,\s*)?" + said, formula) and not _OF_OLD.search(clause):
                        return (f"It says {old} is introduced. The line introduces {name}; {old} is the variable that "
                                f"was called {name} before. Say that {name} is introduced.")
                if re.search(r"\b(?:the claim|reduc|replac|becom)", clause):
                    break
        if re.search(r"\$" + said + r"\s*\$ is (?:then |now )?introduced", text):
            return f"It says {old} is introduced. The line introduces {name}; {old} is the earlier variable of that name."
    return ""


# --- hypotheses left out ----------------------------------------------------------------------

_NOT_TELLING = {"is", "has", "of", "on", "at", "in", "for", "to", "and", "or", "fact", "mk", "coe", "fun", "with", "within",
                "val", "set", "type", "sort", "prop"}


def _stems(formula: str) -> set[str]:
    """What a fact speaks of: the beginnings of the words in the names it uses."""
    words = set()
    for name in re.findall(r"[^\W\d_]{3,}", formula):
        for w in re.findall(r"[A-Z]?[a-z]+|[A-Z]+(?![a-z])|[α-ω]+", name):
            if len(w) > 2 and w.lower() not in _NOT_TELLING:
                words.add(w.lower()[:5])
    # "Compact" says all that `CompactSpace A` does.
    return words - {"space"} or words


def given(line: str) -> list[tuple[str, str]]:
    """(name, what it says) of everything a line that states a goal gives."""
    found = []
    for code in re.findall(r"`([^`]+)`", line.split("To prove:")[0].split("To give:")[0]):
        name, colon, says = code.partition(" : ")
        if colon:
            found.append((name, says))
    return found


def _idle(line: str) -> set[str]:
    """The objects a line gives that have no part in its goal, not even through another object
    or a hypothesis: the variables of a section, which Lean lists whether they are used or not."""
    things = given(line)
    objects = {n for name, says in things if not name.startswith("inst") for n in name.split()}
    speaks = [(set(name.split()) & objects, set(re.findall(r"(?<![\w.])[^\W\d]\w*'*", says)) & objects) for name, says in things]
    used = set(re.findall(r"(?<![\w.])[^\W\d]\w*'*", line.rpartition("To prove:")[2])) & objects
    while True:
        more = set().union(*(own | of for own, of in speaks if (own | of) & used)) - used
        if not more:
            return objects - used
        used |= more


_INTERVAL = {"Icc": "[]", "Ico": "[)", "Ioc": "(]", "Ioo": "()"}


def _said_in_brackets(says: str, text: str) -> bool:
    """`x ∈ Icc 0 1`, where the sentence has x \\in [0, 1]."""
    m = re.fullmatch(r"(\w+) ∈ (?:Set\.)?(I[co][co]) (\w+) (\w+)", says)
    return bool(m) and f"{m[1]}\\in{_INTERVAL[m[2]][0]}{m[3]},{m[4]}{_INTERVAL[m[2]][1]}" in "".join(text.split())


# Conditions that are told in words which share nothing with the name Lean has for them.
_TOLD = {"Module.FaithfullyFlat": "faithfully flat", "HasPullbacks": "has (?:all )?pullbacks", "HasPushouts": "has (?:all )?pushouts",
         "Preadditive": "preadditive", "IsKilling": "killing form is non-?degenerate"}


def told(says: str, line: str, text: str) -> bool:
    """Whether the sentence has the condition in other words. Only where the line has no second
    condition of the kind, of which the words could speak instead."""
    low = text.lower()
    if says.endswith(".FG"):
        return len(re.findall("finitely generated", low)) >= line.count(".FG")
    if re.fullmatch(r"eval \w+ \(derivative \w+\) = 0", says):
        return "root of the derivative" in low
    head = says.split()[0].removeprefix("Limits.").removeprefix("CategoryTheory.")
    if head in _TOLD:
        return bool(re.search(_TOLD[head], low)) and len(re.findall(r"\b" + re.escape(head) + r"\b", line)) == 1
    ends = re.search(r"\bI([co])([co]) (\w+) (\w+)\)?", says)
    if ends and (says.startswith("∀ ") or says.startswith("ContinuousOn ") and line.count("Continuous") == 1):
        # `x ∈ Ioo a b` said as x \in (a, b): then only the rest has to be spoken of.
        left, right = _INTERVAL["I" + ends[1] + ends[2]]
        close = "".join(text.split())
        rest = says[ends.end():] if says.startswith("∀ ") else says[:ends.start()]
        value = re.fullmatch(r", (\w+'*) (\w+) (≤|<) 0", rest)
        if value:  # f' x ≤ 0
            return f"{left}{ends[3]},{ends[4]}{right}" in close and f"{value[1]}({value[2]}){chr(92) + 'le' if value[3] == '≤' else '<'}0" in close
        return f"{left}{ends[3]},{ends[4]}{right}" in close and bool(_stems(rest)) \
            and all(s in re.sub(r"[^a-z]", "", low) for s in _stems(rest))
    return False


def unsaid(text: str, line: str, facts: set[str]) -> list[str]:
    """The conditions of a line that states a goal which the sentence for it does not speak
    of. `facts`: the names that stand for conditions and not for objects. Left out as well:
    what Lean assumes of an object that neither the goal nor the sentence speaks of."""
    idle = {x for x in _idle(line) if not re.search(_spelled(x) + r"(?![A-Za-z'])", " ".join(_FORMULA.findall(text)))} \
        if "To prove:" in line else set()
    words = re.sub(r"[^a-zα-ω]", " ", text.lower())
    joined = words.replace(" ", "")
    missing = []
    for name, says in given(line):
        if name not in facts or says in text or _said_in_brackets(says, text) or told(says, line, text):
            continue
        if name.startswith("inst") and idle & set(re.findall(r"(?<![\w.])[^\W\d]\w*'*", says)):
            continue
        stems = _stems(says)
        if any(s not in joined for s in stems):
            missing.append(says)
        elif not stems:
            # Only signs and one-letter names: some formula has to speak of the same things.
            letters = {x for x in re.findall(r"(?<![\w.])[^\W\d_]'*(?![\w'])", says) if x[0].isalpha()}  # not ¹
            maths = re.sub(r"\\([A-Za-z]+)", lambda m: _GREEK.get(m[1], " "), " ".join(_FORMULA.findall(text)))
            if any(not re.search(r"(?<![^\W\d_])" + re.escape(x) + r"(?![^\W\d_'])", maths) for x in letters):
                missing.append(says)
    return missing


_STRUCTURE_WORDS = {"Group": "group", "Ring": "ring|domain|field|algebra", "Field": "field", "Order": "order|poset|lattice"}


# Without these the claim about the object makes no sense, or is false: how Lean writes them, and
# the words by which a sentence says so.
_NEEDED = [(re.compile(r"(?:\(\w+ : [^()]+\) → )?Abelian (?:\w+|\(.*\))"), "abelian"),
           (re.compile(r"(?:\(\w+ : [^()]+\) → )?Preadditive (?:\w+|\(.*\))"), "additive|abelian"),
           (re.compile(r"(?:Category)?Linear \w+ (?:\w+|\(.*\))"), "linear"),
           (re.compile(r"LieAlgebra \w+ \w+"), "lie algebra"), (re.compile(r"\w+\.Structure \w+"), "structure")]


def unsaid_structures(text: str, line: str) -> list[str]:
    """The groups, rings, fields and orders of a line that states a goal of which the sentence
    says nothing, though it speaks of the thing itself: "an ordered monoid" for an ordered group."""
    low, missing = text.lower(), []
    for name, says in given(line):
        m = re.fullmatch(r"(?:Comm|Division|Linear|Partial|Pre)?(Group|Ring|Field|[Oo]rder) (\w+)", says)
        if m and name.startswith("inst") and not re.search(_STRUCTURE_WORDS[m[1].capitalize()], low) \
                and re.search(_spelled(m[2]) + r"(?![A-Za-z'])", " ".join(_FORMULA.findall(text))):
            missing.append(says)
        elif name.startswith("inst") and says not in text and any(lean.fullmatch(says) and not re.search(words, low) for lean, words in _NEEDED):
            missing.append(says)
    return missing


# --- objects misread --------------------------------------------------------------------------

_PRODUCT = re.compile(r"(?:^|[=<>(${\s])(\d+|[A-Za-z]'*|\\[a-z]+)\s*(?:\\cdot|\\times|\*)\s*"
                      r"(\\(?:text|operatorname|mathrm)\{\s*([A-Za-z]\w+)\s*\})")


def brackets(text: str, quoted: str) -> str:
    """Lean's ⁅x, y⁆ told as ⟨x, y⟩, the sign for a pairing: written [x, y], as is usual."""
    if "⁅" not in quoted:
        return text
    pairs = {"".join(p.split()) for p in re.findall(r"⁅([^⁅⁆]*)⁆", quoted)}
    others = {"".join(p.split()) for p in re.findall(r"⟨([^⟨⟩]*)⟩", quoted)}

    def fix(m: re.Match) -> str:
        inside = "".join(re.sub(r"\\(?:text|operatorname|mathrm)\{([^{}]*)\}", r"\1", m[1]).split())
        return "[" + m[1] + "]" if inside in pairs - others else m[0]
    return _MATH.sub(lambda f: re.sub(r"\\langle(?![A-Za-z])((?:(?!\\[lr]angle).)*?)\\rangle(?![A-Za-z])", fix, f[0]), text)


def _said_names(target: str) -> set[str]:
    s = re.sub(r"\\([A-Za-z]+) ?", lambda m: _GREEK.get(m[1], m[0]), target)
    s = re.sub(r"\\(?:text|operatorname|mathrm|mathcal|mathsf)\s*\{([^{}]*)\}", r"\1", s)
    return {n for n in re.findall(r"[^\W\d_]{3,}", s)}


_ELEMENT = r"[^\W_](?:_\{?\w\}?|')*"
_LISTED = re.compile(r"\\\{\s*(" + _ELEMENT + r"(?:\s*,\s*" + _ELEMENT + r")+)\s*\\\}")


def other_list(text: str, record: str) -> str:
    """A set given by its elements, {1, a}, that the lines do not have, or "": a claim about
    `{1} ∪ {a}` told as one about {1, a} is a step of the proof and not the same claim."""
    def elements(listed: str) -> tuple:
        return tuple(sorted(re.sub(r"[\s{}_]", "", x) for x in listed.split(",")))
    known = {elements(x) for x in re.findall(r"\{([^{}|:]*,[^{}|:]*)\}", record)}
    for listed in (x for formula in _MATH.findall(text) for x in _LISTED.findall(formula)):
        if elements(listed) not in known:
            return (f"It speaks of the set {{{listed}}}, which its lines do not have. "
                    "Write the sets as the lines give them.")
    return ""


def misread(text: str, quoted: str, everything: str) -> str:
    """An object of the line told as another kind of thing, or ""."""
    maths = _MATH.findall(text)
    for formula in maths:
        for m in _PRODUCT.finditer(formula.strip("$")):
            a = re.sub(r"\\([a-z]+)", lambda g: _GREEK.get(g[1], g[0]), m[1])
            if re.search(r"(?<![\w.'])" + re.escape(a) + r" " + re.escape(m[3]) + r"(?![\w'])", quoted) \
                    and not re.search(re.escape(a) + r" [*•·⬝×] " + re.escape(m[3]), quoted):
                return (f"It writes a product, ${m[0].strip(' =(')}$. The line has `{a} {m[3]}`: {a} applied to {m[3]}, "
                        f"not multiplied by it. Write ${m[1]}({m[2]})$.")
    if re.search(r"\bpairings?\b|\binner products?\b", text, re.I) \
            and not re.search(r"pairing|inner|dotProduct|⬝ᵥ|⟪|IsPairing", everything, re.I):
        return ("It speaks of a pairing. The lines have none: `⟨v, hv⟩` is the element v together with the fact hv "
                "about it, and `⁅x, v⁆` is a bracket, the action of x on v. Say \"the element v\" or \"[x, v]\".")
    if re.search(r"\bprojections?\b", text, re.I) \
            and not re.search(r"proj|\bfst\b|\bsnd\b|\.1|\.2|π|orthogonal", everything, re.I):
        return "It speaks of a projection. The lines have none: name the thing as the line gives it."
    # `g : A ⟶ obj I κ f` told as a map into πObj, another thing of the same line.
    types = {}
    for code in re.findall(r"`([^`]+)`", quoted):
        m = re.fullmatch(r"([^:]+) : ([^∀∃:,=]+?) [⟶→] ([^∀∃:,=→⟶]+)", code)
        if m:
            types.update({n: m[3] for n in m[1].split()})
        for who, target in re.findall(r"[({⦃]([^(){}⦃⦄:]+) : [^(){}⦃⦄:]+? [⟶→] ([^(){}⦃⦄:⟶→]+)[)}⦄]", code):
            types.update({n: target for n in who.split() if n not in types})
    for formula in maths:
        for name, target in re.findall(r"(?<![A-Za-z\\])([A-Za-z](?:_\d)?'*)\s*(?::|\\colon)\s*[^:,;]+?\\(?:to|rightarrow|longrightarrow)"
                                       r"(?![A-Za-z])\s*([^:,;$]+)", formula):
            if name not in types:
                continue
            strange = {n for n in _said_names(target)
                       if _used(n, quoted) and not _used(n, types[name])}
            if strange:
                return (f"It says that {name} is a map into {sorted(strange)[0]}. In the line the maps with that name go "
                        f"to `{types[name]}`: `{name} : ... {types[name]}`. Copy where it goes from the line.")
    return ""
