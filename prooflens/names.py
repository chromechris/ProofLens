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


def given(line: str) -> list[tuple[str, str]]:
    """(name, what it says) of everything a line that states a goal gives."""
    found = []
    for code in re.findall(r"`([^`]+)`", line.split("To prove:")[0].split("To give:")[0]):
        name, colon, says = code.partition(" : ")
        if colon:
            found.append((name, says))
    return found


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
