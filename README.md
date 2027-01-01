# ProofLens

Turns a Lean 4 proof into explanations a person can read, for three readers:

- **Mathematician**: paper-style prose, no Lean vocabulary.
- **Learning Lean**: what each tactic does to the goal and why.
- **Undergraduate**: small steps, techniques explained.

The sentence that says what is given and what is to be proved is put in words
by fixed code from Lean's own record, and so is the title of each part. For the Mathematician and the
Undergraduate, so is each step that brings in something new, makes an assumption or splits the proof. The other
sentences are the model's and can be wrong: on proofs ProofLens had not been tuned on, about one in thirteen
was, and about one in nineteen after the slow "careful check". On long proofs, read
with the checks that version 1.8.0 adds, it was about one in 26 (see
[How often a sentence is wrong](#how-often-a-sentence-is-wrong)).

A fourth reading, **Exact**, involves no model at all: it reads the proof out
step by step from Lean's goals by fixed rules. It is stiff, but it is the one
to trust when the other three disagree with it.

In all four readings, the **proof principle** that a set of steps uses is written
above it: *Direct proof*, *Proof by contradiction*, *Proof by induction on n*,
*Proof by cases*, *Uniqueness proof* and so on. Fixed code reads it from the
proof that Lean built; no model has a say in it (see
[The proof principles](#the-proof-principles)).

It works one way only: Lean to natural language. By default everything runs on
this machine: Lean checks the proof and a local model (through Ollama) writes
the prose. No account or API key is needed, and the Exact reading needs no
model either.

It is a Windows desktop program with an installer (see [Setup](#setup)); the
same pipeline can be run from the command line. A reading can be saved as a
PDF, a web page, LaTeX or Markdown.

## How it stays faithful to Lean

Lean's kernel checks the formal proof; nothing can check English the same way.
ProofLens therefore never explains the source text directly. Instead:

1. **Extract** (`lean/Main.lean`). Lean elaborates the file and records every
   tactic the author wrote, the goals before and after it, and the lemmas that
   ended up in the proof term. For each formula it also notes arithmetic that
   prints like the ordinary kind and is not (division of natural numbers,
   for one), and whether a division that does divide exactly stands beside
   it. For each goal it notes whether it is a statement to prove or asks for
   an object (`A ≃ B`: a bijection), and for each link of a calc chain the
   relation Lean elaborated it to, with the `_` filled in. For each step it
   notes by which rule the step proves its goal (`Nat.rec`, `Or.casesOn`,
   `Classical.byContradiction`, …), what is assumed on the way and which goals
   are left. This trace is Lean's own output.
2. **Structure** (`prooflens/model.py`). The trace is arranged into proofs,
   sub-proofs (multi-step cases, `have` blocks and the like) and steps. For
   every step an "effect" is computed from Lean's goals by fixed rules, with no
   model involved: which facts it added, how the claim changed, whether it
   finished the goal, and whether it worked backwards ("it now suffices to
   prove…"). Put in order, these effects are the Exact reading of a sub-proof
   (next section): one line per step, with no model involved. From the rules
   in the trace, `prooflens/principles.py` names the principle of each set of
   steps (see [The proof principles](#the-proof-principles)).
3. **Restate** (`prooflens/explain.py`). The model does not explain the proof
   from Lean's trace. It is given the lines of the Exact reading of one
   sub-proof and asked to restate them for one reader, saying for each
   sentence which lines it restates. (Asked to explain real proofs from the
   raw trace, the model misread the structure of arguments and was wrong in
   one sentence in thirteen; see "Tried on real proofs".)

   With the lines it is given, for every goal Lean has labelled (`zero`,
   `succ`, `mp`, `inl`), which step made that goal and which goal the step
   acted on: "`zero`, `succ`: goals made by the step `induction n with`,
   acting on the goal `0 + n = n`". This is read off Lean's own numbering of
   the goals before and after each step. A label alone does not say which
   variable a case is about, and a model that guesses says "n" where the
   split was on k.
4. **Check every sentence** (same file), each on its own against the lines it
   restates:
   - by fixed rules, with no model involved: a line that works backwards is
     not told as an established fact; a link of a `calc` chain is not told as
     the claim being reduced, nor is a claim that the lines simply prove said
     to be what something "reduces to", nor a changed fact told as a changed
     claim; a variable keeps the kind of number the line gives it (`R : NNReal`
     is not made a real number); a function that tends to infinity is not said
     to converge; an induction on a known fact is not told as an induction on
     a variable; a variable that is fixed in the lines is not given a "for
     all", and one that an induction generalizes (`induction k generalizing
     n`) is not called fixed; a fact a step only uses is not said to be
     "added to the known facts"; `IsCoprime a b` is not written as
     gcd(a, b) = 1 where the lines have no gcd; no number appears that the
     sub-proof does not contain; a variable
     Lean keeps apart (`n✝` beside `n`, `x₂` beside `x2`) is not merged, no
     primed name is made up, and a fact's name does not stand where a number
     belongs; an element of a set is not called a subset of it; no real
     numbers where the lines have none; a goal labelled
     `succ` is not told as "the case where n is a successor" unless the step
     that made the goal names n (`induction n`); a number read as an integer (`↑x`)
     is not written as a rounding; formulas are valid and will display;
     and for readers who do not know Lean: no Lean jargon or limit notation,
     no `False` for a contradiction, no `n.succ` or `xs.length`, no names of
     hypotheses (`hn`) or of goals (`inl`), no natural-number division
     written as an ordinary fraction and no natural-number square root
     written as `√`, no name written between its arguments as Lean writes
     `b.gcd c`; no algebraic structure the theorem does not assume ("a ring"
     for `AddCommMonoidWithOne`); and for the reader learning Lean: a step is
     quoted as it is written, and a rule of a rewrite is not called a tactic;
   - by comparing its formulas with Lean's own (`prooflens/compose.py`,
     `prooflens/names.py`), again with no model involved. The order of a
     composition: Lean's `f ≫ g` is "first f, then g", which is written
     $g \circ f$, and the model nearly always kept Lean's order with the
     other sign. Code finds which maps are composed and turns the formula
     round (for the reader learning Lean it puts Lean's sign back). A new
     variable is not told under the name the earlier one now has (`s'` for a
     new `s`). A map applied to something is not told as a product, Lean's
     bracket `⁅x, v⁆` not as a pairing, and a map is said to go where its
     type says. What code cannot put right or make out counts as failed.
     Slips of writing that change what a formula says are put right in the
     same way (`prooflens/signs.py`): $V = 1$ for Lean's `V = {1}`,
     $\psi a^n$ for `(ψ a)^n`, $f'x$ for a function applied, a union sign for
     a join of subspaces, "R is an algebra over S" for `Algebra R S`, which
     says the reverse. A sentence that is true but hard to read is put right
     too, where the lines settle how (`prooflens/plain.py`): $(a, \infty)$ for
     `Ioi a` and "$P$ is a unit" for `IsUnit P` (not for the reader learning
     Lean), $(a^{-1})^{-1}$ for `a⁻¹⁻¹`, "short exact" for `ShortExact`, a Lie
     bracket for angle brackets. And what the lines rule out is turned down
     (`prooflens/facts.py`): $[a, \infty)$ for Lean's `Ioi a`, "for all" for
     `∀ᵐ`, a product or a quotient that is not there;
   - by a second model request that is shown the sentence, its lines, what
     the lemmas named in them state, where the labelled goals of those lines
     come from, and what Lean has on record where those lines start (the
     known facts and the claim still to be proved). It
     lists every separate thing the sentence states (each formula, each
     reason, each statement of which case or which direction) and says for
     each where it is found: in a line, among the known facts, in a lemma
     statement, in the note on the labelled goals, or nowhere. One "nowhere" and the sentence fails. Without the
     known facts it turned down most correct sentences that said where a
     step happens ("in the case m < n"); given them but asked for a single
     verdict, it let too many wrong sentences through. See "Fewer lines of
     Lean for readers who do not know it".

   Fixed code also puts Lean's notation into the ordinary one where the two
   say exactly the same, for the two readers who do not know Lean: `n : ℕ` as
   membership, a sum over `range n` as a sum over `i < n`, `*` as a product
   dot, and `↑n` as `n` (but in a part where a division or a subtraction
   rounds, every arrow stays: there they tell an exact quotient from a
   rounded one).

   What is given and what is to be proved is never the model's sentence.
   Fixed code writes it from Lean's line (`prooflens/openings.py`): every
   object, every assumption and the claim, in Lean's order. The formulas are
   translated by a parser for Lean's printed notation
   (`prooflens/formula.py`), which gives up on whatever it does not know. That
   formula then stays in the sentence as Lean wrote it. The reader learning
   Lean gets the same sentence in Lean's notation throughout.

   Nor, for the Mathematician and the Undergraduate, is a step that brings in
   something new, makes an assumption or splits the proof, since version 1.8.0:
   "Let $x \in M$, and suppose that $i \le n$", "This leaves 2 parts, each to be
   proved separately". What follows is read by such a step, and it is where the
   model went wrong most often: in 79 of the 527 sentences in which it told one
   (15%), against 170 of 1,813 others (9%), over the checks described below.
   Fixed code says it (`prooflens/steps.py`), whatever the model answers. Only
   where a piece of the step cannot be made into a formula is it left to the model,
   as before. The reader learning Lean still gets the model's
   sentence, with the step quoted: of those, 11 of 340 were wrong (3%).

   Nor is the title of a part the model's, since version 1.8.0. Fixed code
   writes it from what the part proves: "Proof that $0 < t$". Where the claim is
   too long for a title, or a piece of it cannot be made into a formula, "[…]"
   stands for what is left out, as in a quotation; the sentence below has it in
   full. Where next to nothing would be left, the title names the kind of
   statement ("Proof of an equation"). What the formula does not show stands
   beside it: "Proof that $d = 1$ in $\operatorname{ZMod}(p)$". More than a quarter
   of the model's titles had been wrong (see [Long proofs](#long-proofs)).

   Every formula of a sentence has to be one of the proof. Fixed code brings
   the sentence's formulas and Lean's to one form (`prooflens/matching.py`),
   in which `a \cdot b`, `ab` and `a * b` are the same and `a / (b + c)` and
   `a / b + c` are not, and looks each of them up among the lines, the goals
   and the known facts of that part. One that is not there is reported, with
   the nearest one that is. In a sentence for the Mathematician or the
   Undergraduate a formula may not hold Lean's `fun x => e` either: of 19 such
   sentences in the checks below, 15 were called imprecise and 4 wrong. Two slips
   in words are looked for as well: an average (Lean's `⨍`) told as an integral,
   without the division, and a rewriting between a quotient and a product with an
   inverse told the wrong way round.

   A sentence that fails gets one rewrite. If that fails too, the sentence is
   dropped and the step is told by fixed code in its place, as is any line the
   model left out: in words for the Mathematician and the Undergraduate
   (`prooflens/steps.py`), and as the exact line for the reader learning Lean.
   The same happens when the model gives no usable answer at all (cut off, or
   not in the form asked for): the lines that answer was needed for are told by
   fixed code, and the rest of the proof keeps its sentences.

   What fixed code learns to do later also reaches explanations saved
   earlier, without asking a model again: when a saved explanation is
   reused, a formula such as `\cos x^2` for Lean's `cos x ^ 2` is put right
   from the lines, a composition is turned the right way round, and any line
   no saved sentence covers is told by fixed code. A saved sentence that the
   comparison with Lean's formulas now shows to be wrong gives way to the
   same words of fixed code, and a sentence a model once wrote about what is
   given or to be proved gives way to that of the fixed code.

   Each part of a proof is restated and checked for one reader at a time,
   and saved as soon as it is done. A proof can so have one reading and not
   yet the others, a run that is stopped keeps every part it finished, and
   the next run writes only what is missing.
5. **Render** (`prooflens/render.py`, `viewer.html`). One HTML page: Lean source
   on the left, explanations on the right. Clicking a sentence highlights the
   Lean it describes, and shows the exact lines it restates and the goals Lean
   reported there. **Show exact lines** puts those lines under every sentence
   at once, so a reading can be checked against Lean's record at a glance.

Only proofs Lean fully accepts are explained. Proofs with errors or `sorry` are
shown but marked and left unexplained.

A proof can also be accepted and still prove nothing yet: Lean reports no
error at a theorem that uses a lemma whose own proof failed or says `sorry`.
ProofLens asks Lean what every proof rests on. Such a proof is explained, but
its badge reads "Rests on something unproved" instead of "Checked by Lean",
and the lemma is named, on the page, in the exports and on the command line.
A proof that rests on an axiom of its own, or on running compiled code
(`native_decide`), says that too. This goes by the finished proof and not by
Lean's messages, because a file can switch those off: a `sorry` under
`set_option warn.sorry false`, or an error swallowed by `#guard_msgs`, is
marked like any other. The theorems of a `mutual` block stand on the page as
one, and one gap among them marks the block.

This badge is tested against Lean itself: 128 statements written to mislead
it (a `sorry` several lemmas deep or inside a definition or an instance,
rejected lemmas, same names in different namespaces, added axioms, silenced
messages), each compared with what `#print axioms` says. All 128 agree. The
build before these cases showed seven of them wrongly as "Checked by Lean",
doubted five wrongly, had a missing or wrong note on two, and left two
theorems of `mutual` blocks out; the cases have been fitted since, so they
guard against a relapse and do not measure what is still unknown
([tests/test_badges.py](tests/test_badges.py)). One of them comes from a real
file: Mathlib tests that a tactic fails on the false claim that every integer
is at least 0, and hides the error it expects.

So everything on the page is either a line built from Lean's goals by fixed
rules, or a model-written sentence that passed both checks against such lines.
The second kind can still be wrong, because the checking model can miss an
error; that is why each sentence shows the lines it stands for. For a proof
that matters there is a slower third check, run only when you ask for it
("Careful check…" in [the desktop app](#the-desktop-app)).

### The Exact reading

The **Exact** button shows each sub-proof as one line per step, each line being
that step's computed effect (`Node.exact` in `prooflens/model.py`):

```
Given `x y : ℝ`, `hx : |x| ≤ 1`, `hy : |y| ≤ 1`. To prove: `|x| * |y| ≤ 1 * 1`.
apply mul_le_mul hx hy
  Splits this into 2 goals, each to be proved separately: (1) case c0: replaces
  the claim `|x| * |y| ≤ 1 * 1` by `0 ≤ |y|`; (2) case b0: replaces the claim …
exact abs_nonneg y
  Case `c0`: finishes the proof of `0 ≤ |y|`.
```

No model writes, rewords or titles any of it, so it does not vary from run to
run and it appears as soon as Lean has checked the file, with or without
Ollama. What it is and is not:

- It says what each step did to the goal: what became known, how the claim
  changed, which goal was closed. It keeps Lean's names and notation.
- In two places it also says what Lean's notation means, because both were
  misread on real proofs. A line that quotes a limit says what its two
  filters state ("`Tendsto f atTop atTop` means that `f` tends to infinity
  … this is not convergence to a number"), for `atTop`, `atBot` and `𝓝 a`
  only. And `induction h …`, where `h` is a known fact such as `h : n < m`
  and not a variable, is said to be an induction over that fact. Both are
  read off the formula and the step as written, by code.
- It points out arithmetic that only looks ordinary. Lean prints `n / 3` the
  same whether `n` is a natural number (then it rounds down) or a real one,
  and `(2 * n).sqrt` is the natural-number root, not `√`. The extractor looks
  at the term behind each formula, not at its printed form, and a line that
  quotes such a formula says so once in each part: for `/` and `-` between
  natural numbers, `/` between integers, the natural-number square root and
  `pred`. It also says so where a formula divides by a literal zero: for natural,
  integer, rational and real numbers Lean gives `x / 0` the value `0`, where a reader takes it
  for undefined.
- A rewrite with a lemma that has hypotheses leaves those as goals of their
  own. They are reported as side conditions of the rewrite that remain to be
  proved, not as what the claim was replaced by.
- Where a step turns an equivalence into one goal that assumes one side and
  asks for the other (`refine ⟨proof, fun h => ?_⟩`), the line says which
  direction is left and that the step itself proved the other.
- A step that names the theorem being proved is said to use the theorem
  itself on other values (a recursive use). Told without that, such a step
  reads as an appeal to some unrelated fact.
- A variable a step introduces is given with its type ("introduces `k : ℤ`",
  "introduces `R : NNReal := …`"). Whether a new `k` is a natural number, an
  integer or a real decides how the formulas it appears in are to be read,
  and the formulas do not say.
- A line lists the known facts its step refers to by name, each as it stands
  at that point: "the step names the known fact `hnm : m ! < m !`". A fact
  may have been rewritten since it was introduced, and a reader (or a model)
  who goes by its first form tells the step wrongly. The line says only that
  the step names the fact, since the goals do not show how it is used.
- Where tactic steps are written inside a step's own text, the line says what
  they prove when that is not the step's own goal: in
  `have : t < 3 := Nat.mod_lt _ (by decide)` the `decide` proves `0 < 3`, a
  condition of the lemma, and not `t < 3`.
- It does not say why a step works or why the author chose it, and for
  automation (`simp`, `linarith`, …) it says only what was proved.
- Its rules are deliberately cautious. A hypothesis that disappears is reported
  as "no longer available", since the goals do not show whether it was used or
  cleared; a step that leaves the goals alone is reported as closing nothing.
- It is only shown for proofs Lean fully accepted.
- "Exact" means every line is derived from Lean's goals by code, not that the
  code is proven correct. It has been audited line by line against Lean's raw
  goals by a separate model, twice: on the twelve sample proofs (83 lines, no
  false or misleading line), and on 24 real proofs from Mathlib (306 lines, no
  false line, four imprecise ones, three of which led to fixes; see "Tried on
  real proofs"). What was added to it later was audited as it was added: the
  259 lines of the proofs concerned, in three rounds, with no false line and
  one loose phrase, since tightened. Then, with the facts a step names and
  the other additions in it, the whole of it was audited once more: all 389
  lines of the 36 proofs, no false line, three imprecise ones (two were a
  case's own variable passing for an earlier one of the same name, now
  announced; one a named fact left out, now listed). The 88 lines of the
  proofs those fixes changed were audited again: no false line. Last, with
  the types of what a step introduces and the note on division by zero in
  it, the whole of it was audited again: all 389 lines of the 36 proofs, no
  false line and no imprecise one. All of that was on proofs the rules had
  been written against. On 13 proofs taken afterwards from files ProofLens
  had never read, the same audit found 2 false lines and 7 imprecise ones in
  244; after fixes, none of either in 243. On 18 further proofs it found 3
  false lines and 13 imprecise ones in 373, and on 60 proofs drawn at random
  18 false lines (all inside `conv` blocks) and 4 imprecise ones in 502;
  after fixes none in either. On 44 proofs chosen to cover every kind of
  step not yet read, 5 false lines and 13 imprecise ones in 683; after
  fixes none false and 5 imprecise. On a second random sample of 60, drawn
  after all those fixes, no step was told wrongly in 411 lines; one proof's
  formulas were misquoted (see "Tried on proofs it was not tuned for").
  So expect about one line in a hundred to be wrong
  on a kind of proof the rules have not met, until it is reported and fixed.
- Lean quietly re-creates hypotheses it did not really change, so hypotheses
  are matched by Lean's identity for them first and by name and type second.
  A variable that a case brings in under the name and type of one that has
  just gone away (the `n` of `| mul m n hm hn`, the `xs` of
  `| cons x xs ih`) would pass for the old one by that rule. The names a
  case brings in are therefore read off its pattern in the source, and such
  a variable is announced: "The `xs` here is a new variable, brought in by
  this case; it is not the earlier `xs`." A name brought in some other way
  under an old name and type (by `intro`, say) is still not told apart.
- What it leaves out can still surprise a reader. It says that
  `apply lemma h1 h2` names `h1` and `h2`, but not what the lemma made of
  them; it does not say that Lean renamed a bound variable, or that `Even n`
  was unfolded to `n = k + k`. It only shows the goals that resulted.

### The proof principles

Above each set of steps stands the principle by which it argues. A small proof
that every number from 2 on has a prime divisor gets these headings (its steps
are left out here):

```
Proof by strong induction on `n`
    Inductive step · Proof by cases — `Nat.Prime n`, or `¬Nat.Prime n`
        Case 1 of 2: `Nat.Prime n` · Existence proof, by construction — the witness is `n`
        Case 2 of 2: `¬Nat.Prime n` · Existence proof — the witness is `p`
```

That is how they stand in the Exact reading. The other three have the same
headings above their sentences; for the mathematician and the undergraduate the
formulas in them are in ordinary notation. The undergraduate is also told in one
sentence what the principle is, the first time it occurs in a proof; the others
see that sentence when the pointer rests on the heading. A click on a heading
marks all the steps it stands for. Copied text and exported documents have the
headings too.

What can be named:

| Heading | When |
|---|---|
| **Direct proof** | the claim is reached from what is given, with none of the principles below. Beside it stands what else is known: that it goes by extensionality or by a chain of equalities or inequalities; the witness, for a claim like `a ∣ b` that says "there is" only by its definition; which automatic tactic settles what is left; that a step has a contradiction, cases or an induction inside its own text |
| **Direct proof, in preparation**, **by reduction** | steps before the argument that has a name. They gather facts for it, or they replace the claim by another one from which it follows ("it comes down to …"), and that one is then proved |
| **Proof by contradiction** | the claim is assumed to be false, or the claim is itself a denial and what it denies is assumed |
| **Derivation of a contradiction** | the claim here is `False`: what has been assumed is to be led to something impossible |
| **Proof by contrapositive** | `¬Q → ¬P` is proved in place of `P → Q`, or `¬P ↔ ¬Q` in place of `P ↔ Q` |
| **Proof by induction**, **by strong induction**, **by structural induction**, **by well-founded induction**, **by transfinite induction**, **by rule induction** | from one number to the next, from all smaller numbers, on the way an object is built (a list, a tree), along an order, on an ordinal, over the ways in which a known fact can hold. Also with a principle of Mathlib's that has a name of its own (`Finset.induction_on`), along the definition of a recursive function (`fun_induction`), and for a theorem that uses itself for smaller values. Below it stand **Base case** and **Inductive step** |
| **Proof by compactness** | `IsCompact.induction_on`: from a neighbourhood of every point to the whole compact set |
| **Proof by cases** | with the cases, and above each of them "Case 1 of 2: …" |
| **Proof by exhaustion** | finitely many values, each checked |
| **Existence proof**, **Existence and uniqueness proof**, **Uniqueness proof** | with the witness. "By construction" is only said where the object is written out, and not where it comes from another existence statement or from a choice. Where the claim has to be restated first, it says as what |
| **Proof by counterexample** | a statement about all things is refuted by one of them |
| **Proof in two directions** | `P ↔ Q`, with **Forward direction** and **Backward direction** |
| **Proof by double inclusion**, **by two inequalities**, **by divisibility both ways**, **by antisymmetry** | two things are equal because each is contained in the other, at most the other, and so on |
| **Equivalence proof**, **Proof without loss of generality** | `tfae_finish`; `wlog`, with what is assumed |
| **Vacuous proof**, **This case cannot arise** | what is assumed contradicts itself; if an automatic tactic found that, it says which |
| **Construction** | the goal asks for an object, such as a bijection, and not for a proof |
| **Proof by calculation**, **by simplification**, **by computation**, **Automatic proof** | an automatic tactic did it all. How is not recorded, so nothing more is said |

A set of steps with a place in a larger argument is named after that place as
well: "Inductive step · Proof by cases", "Side condition" (a hypothesis of a
lemma that a step left to be proved), "Why that is enough" (after `suffices`).

A set of steps that uses the pigeonhole principle, double counting, the
inclusion–exclusion principle or Zorn's lemma, by citing a lemma that is called
so in Mathlib, says so as well, and so does one that takes the least number with
some property (the well-ordering principle).

How it is decided:

- **By what Lean built, not by the words of the proof.** `by_contra h`,
  `refine not_not.mp fun h => ?_` and `Classical.byContradiction fun h => …`
  are the same argument and get the same heading. `cases h` that only takes a
  pair apart is not called a proof by cases, and `induction` whose hypothesis
  is never used is said to be a proof by cases in fact.
- **Where the record does not settle it, there is no heading.** That is so
  after a tactic that ProofLens does not know, and in a few other places (see
  [Limits](#limits)). A proof with an error or a `sorry` gets none at all.
- **An automatic tactic is only said to be one.** Its proof terms are full of
  case distinctions and contradictions that belong to its search and not to
  the argument, so they are not counted. One thing is told of them: that a goal
  was closed because what is assumed there contradicts itself.
- A denial is proved by assuming what it denies. Logicians keep that apart from
  a proof by contradiction, which assumes that a claim is false. Most textbooks
  call both a proof by contradiction, and so does ProofLens, but it says
  which of the two it is: "the claim denies `p ∣ 1`: assume it, and derive a
  contradiction".

**How the headings were checked.** The rules were written against 44 files of
Mathlib (769 proofs, 2,265 headings). Three times they were then frozen and
tried on files that they had not been written for, drawn at random among those
with several proofs by tactics, and every heading was read against its proof:

| Files | Proofs | Headings | Name a wrong principle | Misleading or inexact | Read by |
|---|---|---|---|---|---|
| 18 of Mathlib | 235 | 666 | 3 | 4 | three AI models, a third each |
| 5 of Mathlib, 5 of its Archive | 132 | 424 | 3 | about 19, 10 of them from one automatic tactic that passed for a direct proof | the AI model that wrote the rules |
| 7 of Mathlib, 5 of its Archive and Counterexamples | 141 | 391 | 0 | 1, and 5 clumsily worded | the same |

What was wrong or misleading in one round was put right before the next, so each
row is about the rules as they stood then. The first round also found 26 places
where a heading was right but loose, and 14 that ought to have had one; most of
those are mended too. In the last two of these rounds the rules
and the judgement came from the same AI model, which may have the same blind spot
in both. So the headings of long proofs were read by separate AI reviewers, who knew
neither the rules nor what was being tested: 2 of 569 named a wrong principle, and
after repairs 1 of 110 on other proofs (see [Long proofs](#long-proofs)). They are of
the same make, so a blind spot can remain. **No mathematician has gone over the
headings yet.** Where one looks wrong to you, go by the steps under it.

### How often a sentence is wrong

**On 36 proofs ProofLens had not been tuned on, about one sentence in sixteen
was wrong (6.3%), and about one in 21 after the careful check (4.7%).** That is
version 1.3.0 as a whole. Of the sentences the *model* writes, about one in
thirteen was wrong (171 of 2,274 in three checks, 7.5%, range 6–9%), and about
one in nineteen after the careful check (113 of 2,105, 5.4%, 4–7%). Those are the
figures to go by when you read such a sentence in a proof of your own. On long proofs,
with the checks that version 1.8.0 adds, it was about one in 26 (22 of 574, 3.8%, 2–6%),
before any careful check (see [Long proofs](#long-proofs)).

The 36 proofs were drawn in December 2026 by a fixed random rule from Mathlib
files that no earlier round had used, after the program had been frozen
(`gemma4:12b` writing and checking), and run as you would run it: the readings,
then **Careful check…** on each. What would be counted, and what would count as
a success, was written down before the draw.

| Version 1.3.0, 36 proofs | Wrong as written | Range | Wrong after the careful check | Range |
|---|---|---|---|---|
| Mathematician | 31 of 386 (8.0%) | 4–12% | 21 of 357 (5.9%) | 3–9% |
| Undergraduate | 39 of 408 (9.6%) | 6–14% | 27 of 387 (7.0%) | 4–11% |
| Learning Lean | 13 of 516 (2.5%) | 1–5% | 10 of 503 (2.0%) | 1–3% |
| All three | 83 of 1,310 (6.3%) | 4–9% | 58 of 1,247 (4.7%) | 3–7% |
| *of these, written by the model* | 75 of 870 (8.6%) | 6–12% | 50 of 803 (6.2%) | 4–9% |
| *of these, written by fixed code* | 8 of 440 (1.8%) | 0–6% | 8 of 444 (1.8%) | 0–6% |

The two checks before this one, on 24 and 30 other proofs, were of the program up to
1.2.1, in which the model wrote every sentence:

| All three readings | Wrong as written | Range | Wrong after the careful check | Range |
|---|---|---|---|---|
| Third check, 24 proofs | 70 of 783 (8.9%) | 6–12% | 40 of 714 (5.6%) | 3–8% |
| Fourth check, 30 proofs, version 1.2.1 | 105 of 1,001 (10.5%) | 8–14% | 81 of 934 (8.7%) | 6–12% |
| Both, 54 proofs | 175 of 1,784 (9.8%) | 8–12% | 121 of 1,648 (7.3%) | 6–9% |
| Fifth check, 36 proofs, version 1.3.0 | 83 of 1,310 (6.3%) | 4–9% | 58 of 1,247 (4.7%) | 3–7% |

**The share of wrong sentences fell, and it is the first time a check has shown
that**: by 3.5 points as written (range 0.3 to 6.7) and by 2.7 after the careful
check (0.1 to 5.2). By the rule set beforehand that counts as a gain, but only just, and
three things belong with it:

- *All of it comes from the sentences fixed code writes now.* The model got 79 of 380
  such sentences wrong (21%), fixed code 8 of 440. The model's other sentences are no
  better than before: 8.6% against 6.8%, which is within luck.
- *Part of it is that there are more of those sentences.* They are a third of all now, a
  fifth before. Counted by the proof, there were 2.3 wrong sentences where there had been
  3.2 (1.6 against 2.2 after the careful check), and that difference could still be luck.
- *More sentences are imprecise*: 21% against 16%, nearly always because
  something stayed in Lean's notation. That is the price of the fixed sentences.

#### The sentences that open a part

**In the third and fourth check the sentence to distrust was the first one of a
part**, the one that says what is given and what is to be proved. It was wrong in
61 of 283 cases (22%, range 15–29%), every other sentence in 114 of 1,501 (7.6%,
6–10%), and it was so in both checks (21% and 22%). It left out an assumption, or
called a thing something it is not. Counting every sentence that speaks only of
what is given or to be proved, wherever it stands, the model got 79 of 380
wrong (21%).

**Since version 1.3.0 no model writes them.** Fixed code does, and it was put to
a test of its own. 60 proofs were drawn at random from Mathlib files not used
before; the first 30 were read to find faults and put them right; then the code
was frozen and the other 30 gave 119 different sentences. Each was read by two
of three AI judges, who worked apart, and ten errors were planted among them.
The judges caught all ten.

| 119 sentences, 30 new proofs | Both judges | At least one |
|---|---|---|
| Wrong | 6 (5%) | 7 (6%) |
| Right or merely imprecise | 112 (94%) | 113 (95%) |

The seven come from four proofs, three of them from one. In six, a letter meant two
things at once (`R[X]` for polynomials in a proof that has another `X`; an
`r` of ProofLens's own beside the proof's `r`); one of these and the seventh also
left out how something was defined. All seven were put right. None left
out an assumption. Another 41 of the 119 (34%) were called imprecise, nearly all because a formula
stayed in Lean's notation. That is what this costs: such a formula is right, but
a reader who does not know Lean cannot read it. The sentences are also stiffer
than the model's were.

**The fifth check measured them again, after those repairs: 8 of 440 wrong
(1.8%).** The eight are one fault in one proof: a letter that stands for a
construction on types (`t : Type u → Type u`) was called a set. The
other 35 proofs had none. Version 1.3.1 calls it "an assignment of a set to each set",
and `P : Type u → Prop` "a property of sets"; of the 10,147 lines about goals in the
proofs of all the checks, that changed 13, and nothing else changed. It has not been
measured on new proofs, so the figure stays as it is. Imprecise were 168 of the 440 (38%): none of those for
someone learning Lean, 81 of 144 for the mathematician and 87 of 148 for the
undergraduate, nearly always because something stayed in Lean's notation.

The grouping of the formulas was compared with that of Lean's own parser, on
the 16,500 different formulas with something to group in 369 recorded proofs. It showed two notations
read wrongly, which now stay in Lean's words. In the rest no difference was
left but in universe levels, which are not shown, and in notation that Lean itself
reads in two ways; three formulas Lean would not read back.

**Version 1.4.0 reads more of Lean's notation.** Half of the lines about goals that still showed
Lean's own text no longer do: 1,662 of 10,147 (16%) instead of 3,289 (32%). It now
knows matrices, infinite sums, conditions under a `⋃` or `∃`, more kinds of maps, the
signs of categories, and some hundreds of properties and structures by their names
(`prooflens/words.py`). What it cannot read for certain stays as Lean has it, as before; that is
mostly structures with several parts, notation with a setting in brackets
(`UniqueMDiffAt[s]`), and two sides that differ in Lean and would look alike in a formula.

- The grouping was compared with Lean's parser again: 15,786 of 15,813 formulas agree. The other
  27 are universe levels and notation that Lean reads in two ways.
- Of the 4,565 lines that changed, a part was read against Lean's text, not all: every line where only the way
  of writing changed, most with new notation, about a fifth of the rest. The mistakes found
  that way were put right. One was old: a sum or composition beside a `⊗` could get
  its bracket in the wrong place.

**Measured on 30 new proofs, December 28, 2026: none of 89 different sentences was found wrong.** The proofs
were drawn at random from Mathlib files not used before, and the code was frozen before the draw. Each sentence was read by two of three AI
judges who worked apart; all ten planted errors were caught. One judge called one sentence wrong, the
other judge and a third called it imprecise: `s • t ⊗ₜ f` stood there as s · t ⊗ f, without the bracket that
shows what Lean multiplies first (both readings are the same element there). That was new in 1.4.0; since then
such a bracket is written. No error in 89 does not mean there are none: a rate of about 3 in 100 could
still give this result by luck, and somewhat more since sentences of one proof are alike.

| The same 89 sentences | 1.3.1 | 1.4.0 |
|---|---|---|
| Show some of Lean's own text | 25 (28%) | 16 (18%) |

Imprecise in 1.4.0 were 23 of the 89 (26%): those 16 and seven others. Only sentences written by fixed
code were checked. The model's own sentences have not changed since the fifth check.

#### Whether the mathematics is right

Version 1.5.0 is the result of an audit of everything in ProofLens that says something about mathematics
by a fixed rule, since a mistake there is repeated in every proof it touches: the
wordings (`prooflens/words.py`, 977 entries), the signs (`prooflens/formula.py`), and the
claims in this file. AI reviewers read them against Mathlib's definitions. Eight errors
were planted among the wordings and all eight were found. About 40 wordings were wrong, too loose or doubtful, 15 signs
said something else on paper than in Lean, and 21 could mislead. The confirmed ones were put right, among them:

- `Ioi a` was written $(a, \infty)$ for every kind of number. In $[0, \infty]$ it contains $\infty$, so it is now
  {t | t > a} unless the numbers are known to be real or rational.
- `fun x y => …` was written as a function of a pair, `f '' s` as a value of `f`, the support of a function as if it were
  closed, and `X⟦1⟧` (a shift) as power series.
- A ring that need not commute was called Noetherian where Mathlib means left Noetherian.

A second reviewer then read 260 of the corrected formulas, the notes described next and all changed wordings,
with five more errors planted, and found all five. It also found one more wrong kind of
formula (`(fun x => …)⁻¹`, which is $1/f$ and not the inverse function) and 18 faults in the new
notes and wordings; those are put right too, but no third reviewer has read the result.

**What Lean's formulas say where a formula on paper says nothing.** Every function in Lean has a value
everywhere: a derivative that does not exist is 0, and so are a divergent sum, a quotient by 0 and $\sqrt{-1}$ in the
real numbers. A theorem can therefore say less than it seems to. ProofLens now lists, above a
proof, the conventions its own formulas can meet (`prooflens/conventions.py`, 46 notes, by fixed code; three
proofs in four need none). The core of the notes is proved in Lean from Mathlib
(`tests/Conventions.lean`); that their English says the same is a matter of reading.

Two further checks were made by program, on the formulas of all the recorded proofs:

- *Grouping*: of 15,811 formulas, Lean's own parser disagrees about 17, all with signs Lean reads in two ways,
  and about 215 with universe levels, which are not shown.
- *Different formulas that look alike*: 15,795 were written out. Where two of Lean's texts gave the same formula (97 cases), they mean
  the same (`¬a = b` and `a ≠ b`, say), or the two can be confused only between different proofs (`f'` for a derivative
  and for a function of that name).

Running these twice showed one more fault: a letter that is a real number in one step and something else in the
next was given whichever type came first, by chance. Such a formula now stays in Lean's text unless its own line says what the letter is.

The price of all this is that some more lines keep some of Lean's text: 1,776 of 10,147 (17.5%) instead of 1,662 (16.4%).
**None of this shows that every sentence is right.** The audit covers what fixed code says. The sentences the model
writes are as they were, about one in thirteen wrong, and no mathematician has reviewed any of it. For
a claim that has to be right, go by the Lean statement, which stands above every reading.

**Measured on 30 new proofs, December 29, 2026: 1 of 92 different sentences was wrong (1.1%).** Version 1.5.0 was
tested the same way as 1.4.0: proofs from files never used before, code frozen before the draw, each
sentence read by two of three AI judges, and all ten planted errors caught. If the proofs were drawn again, the
figure would lie between 0 and about 4%, so no difference from the 0 of 89 before it can be claimed. Only the sentences written by fixed
code were checked.

- *The wrong one*: Pépin's test for Fermat numbers was given as "$3^{(F_n - 1)/2} = -1$". In Lean that equation is
  about the integers modulo $F_n$; of ordinary numbers it is never true. Lean does not print the difference,
  and earlier versions had the same fault.
- *Called wrong by one of three judges*: "there are U, V …" did not say that U and V have to be both open and closed.
- *Imprecise*: 35 of the 92 (38%), 28 of them because some of Lean's own text is left in the sentence (26 in 1.4.0).
- *The notes on conventions*: 12 of the 30 proofs had one, 17 notes in all. The AI that wrote the
  program read each against its proof: all 17 were true and in place, and two more were missing.

**Version 1.5.1 puts these right.** Lean's record now says which numbers such an equation is about, and what a letter after "there is"
ranges over. So the reading adds "is a statement about elements of $\operatorname{ZMod}(n)$, the integers modulo $n$, not about
ordinary numbers", and says "$\exists \theta \in \mathbb{R}$" instead of "$\exists \theta$". Where the range cannot be told for certain, it is left out as before. There are four new notes, on suprema in
ordered sets, conditional expectations, and the order on topologies and on complex numbers, each proved in Lean.
On 90 files read again, 148 of 2,551 lines changed. The different kinds of change were read, and the two faults
found that way put right. That is not a measurement: the figure above is for 1.5.0.

**Version 1.8.0 corrects a wording that was false in some sentences.** Lean's `Disjoint` means two things. Two sets are disjoint
when they have no element in common; two subspaces (or subgroups, ideals, …) when they share nothing but 0 (or 1), since both always contain that.
Versions 1.5.0 to 1.7.0 mixed the two up in some sentences. Of an ideal and a multiplicative set, both taken as sets, they said
"intersect only trivially", where Lean says that nothing at all lies in both; and of a supremum of subspaces and another subspace, the other way
round, "are disjoint". Now the kind of thing that Lean compares decides.

#### Long proofs

The proofs in the checks above have 6 to 30 steps. On December 30 and 31, 2026, ProofLens was tried on long ones. Mathlib, its
Archive and its Counterexamples hold 1,467 proofs by tactics of 30 lines or more in files that no earlier check had used. The files
were put in a random order, and one such proof was taken from each. The first 24 served to find faults. Those were repaired, the
program was frozen, and the next 24 were judged, together with 16 chosen by hand: well-known theorems, several of them from
theoretical computer science (Ackermann's function, Rice's theorem, the sensitivity conjecture). What that test found was repaired
too, the program was frozen again, and the 24 after those were judged. The drawn ones have 17 to 106 steps, half of them 38 or more.

| Wrong, as written | First test, 24 + 16 proofs | After the repairs, 23 other proofs |
|---|---|---|
| **The model's own sentences** | 63 of 787 (8.0%, range 6–11%) | 22 of 574 (3.8%, 2–6%) |
| Mathematician | 23 of 195 (11.8%) | 5 of 125 (4.0%) |
| Undergraduate | 24 of 255 (9.4%) | 15 of 185 (8.1%) |
| Learning Lean | 16 of 337 (4.7%) | 2 of 264 (0.8%) |
| **Fixed code**: what is given and to be proved | 22 of 505 (4.4%) | 0 of 320 |
| Steps | 1 of 236 | 0 of 271 |
| Principle headings | 2 of 569 | 1 of 110 |
| Notes on Lean's conventions | 3 of 53 | 1 of 19 |

The model's sentences come from two parts of each of the 24 (then 23) drawn proofs, in all three readings, before any careful check.
"Steps" means lines of the Exact reading in the first test, and in the second the words that stand in for the model.

- *Long proofs are not harder for the model than short ones*: before the repairs it got 8.0% wrong, on short proofs 7.5%.
- *Afterwards about half as many of its sentences were wrong*: 4.2 points fewer (range 1.0 to 7.6). Two things are new. Every formula
  of a sentence is compared with those of the proof, and where the model fails, fixed code says in words what the step does. That was
  so for 38% of the lines about steps. Before, 32% of them had to be shown as Lean's exact line.
- *The Undergraduate's reading hardly gained.* 13 of its 15 wrong sentences are wrong in their words and not in a formula ("the kernel
  of the quotient map" for the kernel of that map after another one), and the comparison sees only formulas.
- *That fixed code did better on goals can be luck*: its 22 wrong sentences in the first test came from only 4 of the 40 proofs.
- *Imprecise*, in the second test: 7.7% of the model's sentences, 84 of the 320 about goals and 42 of the 271 about steps, mostly because
  something stayed in Lean's notation.
- *The Exact reading*: a program that believes only what the Exact lines say, step after step, was compared with Lean's goals. In the
  last 23 files (483 theorems, 6,990 lines) it found 30 places where version 1.7.0 left something out or told it otherwise, and none after
  the repairs.
- *One of the last 24 files could not be read at all*, because a line of a comment in it began with the word "import". That is repaired.
  The proof was then read as a whole: of 89 sentences, headings and notes none was wrong and 8 were imprecise.

Everything was read by AI reviewers who did not know what was being tested, with 90 errors planted among the sentences. They found
all 90. What one of them called wrong went to a second who was not told so, and to a third where the two differed. **No mathematician has
read any of it.**

**What the second test found is repaired as well, and those repairs were read only in samples.** Of 127 sentences that they
changed, 5 were wrong, two of them because of a repair. The causes were put right, and of 51 more changed sentences 1 was wrong. It
came from a recording that an older version of ProofLens had made; recorded anew, as the app does by itself, it is right. The last
changes were compared by program only, old sentence with new.

The careful check was tried on 123 of the model's sentences from the first of these tests: it turned down 24 of 62 that were wrong
and 3 of 54 that were right. It took 55 seconds a sentence, against 29 on short proofs.

**The titles above the parts had never been tested, and more than a quarter of them were wrong.** The model wrote them in every version
up to 1.7.0. They were left out of all the checks on this page, these included, until it was noticed. Then the titles of the same 94 parts
were read in the same way, together with those that fixed code gives them (all 20 planted errors found):

| Titles of 94 parts of long proofs | Wrong | Imprecise |
|---|---|---|
| **The model**, all three readings | 81 of 282 (29%, range 21–37%) | 74 |
| Mathematician | 31 of 94 | 20 |
| Learning Lean | 25 of 94 | 27 |
| Undergraduate | 25 of 94 | 27 |
| **Fixed code** | 0 of 94 | 20 |

A wrong title named a theorem or a notion that the part does not treat, said the opposite, or claimed for one case what only the whole proof
shows. In 45 of the 94 parts at least one of the three was wrong. **Since version 1.8.0 fixed code writes the titles**, also above readings that were saved earlier.
Its 20 imprecise titles only said too little: "Proof of an equation", "Part of the proof", mostly where the claim was too long or could not be
made into a formula. Such a title now shows the claim with "[…]" for what is left out, if enough of it remains.

- *Titles that this changed, read by two other reviewers*: 52, most of them drawn at random. None was wrong. 12 were imprecise, mostly
  because the point of the claim was in what is left out. All 10 planted errors were found.
- *What was repaired after that*, and has been compared by program and read by the AI that wrote it, but by no other reviewer: Lean prints
  `↑d = 1` for "d is 1 modulo p", and the title was "Proof that $d = 1$", which is false. The sentence below it had a note on that. The title now says
  "$d = 1$ in $\operatorname{ZMod}(p)$" (13 of the 8,375 titles in the recorded proofs), and has a word beside it where division rounds down
  or subtraction stops at 0.

**The steps at which the model failed most often are now said by fixed code, and that was tested on 24 further proofs.** Over the
checks on this page the model told 527 times, for the Mathematician or the Undergraduate, a step that brings in something new, makes an
assumption or splits the proof; 79 of those sentences were wrong (15%), against 170 of its 1,813 others (9%). On the long proofs alone it
was 26 of 203 (13%) against 40 of 557 (7%). The 24 proofs are the next ones of the same random order, 19 to 114 steps long, and were
read by nobody before the program was frozen. Up to eight such steps of each went to three reviewers, as above (all 18 planted errors found):

| A step that brings in something new, makes an assumption or splits the proof | Wrong | Imprecise |
|---|---|---|
| The model, in all checks together | 79 of 527 (15%) | |
| **Fixed code**, on 24 new long proofs | 0 of 145 | 4 |

None in 145 does not mean never: two or three in a hundred would still fit that result. Without the sentences that fixed code has taken
over, the model's count in the test after the repairs would be 14 wrong of 488 (2.9%) and not 22 of 574: Mathematician 2 of 90,
Undergraduate 10 of 134, Learning Lean 2 of 264. That is the old test counted again, not a new one.

- *Two of the four imprecise ones are repaired*: `homEquivRight.trans e` was shown as a function called "homEquivRight.trans", and a new
  structure was given a name that came up nowhere else. In the same go a relation is shown by its sign, where Lean prints
  `fun x1 x2 => x1 ≤ x2` for ≤ itself. This changed 1,009 of 86,068 recorded sentences about steps and 548 of 27,573 about goals. They were
  compared by program, old with new, and 60 of the changed ones went to two more reviewers: none was wrong, 17 were imprecise, and all 8
  planted errors were found.
- *Of those 17*, five have Lean's text in them, three do not say what a letter ranges over because Lean does not print it, three show what a
  proof says where a function is given the proof. Four read "any two different things are related by $i \mapsto (j \mapsto A(i, j) < 0)$".
  That now reads "$A(i, j) < 0$ for all $i \ne j$": 84 sentences, compared by program and read by the AI that wrote them only.
- *The other two of the four stay*: a known fact and the claim that Lean prints alike, though they differ in something it does not print; and a point of
  a smaller space, told as if it were one of the whole space.
- *In the same 24 files* (515 theorems, 8,353 Exact lines) the program that believes only the Exact lines found 39 places where version
  1.7.0 left something out or told it otherwise, and none now. Every page and document of them could be made, and each of their
  5,879 formulas could be typeset.
- *The price is a stiffer text.* A sentence of the model that also tells such a step is asked for again without it, and does not always
  come back. In one proof of 67 steps, the descent behind question 6 of the International Mathematical Olympiad of 1988, the model has 17
  sentences in the Mathematician's reading, and fixed code speaks for 55 lines about steps.

**Other faults of earlier versions that came to light:**

- For a link of a calculation with a comment between `:= by` and its steps, the Exact reading said that the steps prove "not the link itself",
  though they do. It was so for 2 of the 549 links in the recorded proofs.
- The blue headings had the same gap: "Case 1 of 4: $n! = 0$", said of $n!$ in a field. It was so for 5 of about 5,000 formulas in the
  headings of the recorded proofs. They too say now where it holds.
- Where Lean prints both sides of a claim alike (`𝓝 0 ≤ 𝓝 0`, for two topologies on one space), nothing told the reader that they differ
  in something Lean does not print. A remark says so now.
- The LaTeX export printed some 200 signs of Mathlib's as code numbers, and used a few commands that only the page knows and LaTeX does not.
- A step that uses a definition with the same last name as the theorem was said to use "the theorem being proved itself". It was so in 4 of
  the recorded theorems.
- `explain --only NAME` wrote nothing, and did not say so, unless the name was given in full.

#### What a reading costs, and what was counted

All three readings together, in the fifth check:

| | As written | After the careful check |
|---|---|---|
| Lean's exact line shown instead of a sentence | 426 of 1,736 lines (25%) | 505 of 1,752 lines (29%) |
| Imprecise sentences | 279 of 1,310 (21%) | 267 of 1,247 (21%) |
| Time for one proof, usually | 3 minutes (1 to 9) | 10 minutes more (2 to 49) |

- "Wrong" is a false statement about the mathematics or about what a step
  does, or a statement that leaves out an assumption it needs. "Imprecise" is
  true but loose, badly displayed, or Lean notation shown to someone who does
  not know Lean. The range is where the figure would fall in 95 of 100
  repeats with other proofs drawn the same way; it is wide because errors
  come in clusters: twelve of the 36 proofs had none, and one had 15.
- **The careful check catches about one error in three.** Of the model's sentences it
  turned down 25 of 75 wrong ones (33%) and 27 of 684 correct ones (3.9%) in the
  fifth check, within the marks set for it (at least 30%, at most 5%); in the
  third, fourth and fifth together 58 of 171 (34%) and 63 of 1,780 (3.5%).
- It took 29 seconds a sentence on average, half of them 13 seconds or less, on
  the graphics card used here (RTX 4090 Laptop).
- Category theory is not harder for the model any more, as far as this shows. In its
  sentences about the steps, 21 of 337 were wrong (6.2%, 16 proofs) against 157 of 2,021
  elsewhere (7.8%). What had made it look harder (13% in the two checks before) was in
  the opening sentences.
- The judges were AI models, not people, and were not told what the test was
  for or that some sentences had been turned down. Eight read every sentence
  against Lean's record. Three others then judged again, without the first
  verdicts, everything called wrong, every opening sentence, and 60 sentences
  that had passed. In the fifth check they confirmed 94 of 103 and objected to
  none of the 60, nor to any opening sentence the first ones had not called
  wrong. Where the two differed another one decided. The author of the rules
  decided nothing.
- **Left-out assumptions may be undercounted.** Of the 24 errors planted each time,
  the first judges called all 16 false statements wrong, but of the eight left-out
  assumptions none in the third check and four in the fourth and fifth. In the
  fifth they did mark the other four, as imprecise, and the second judges called five
  of the eight wrong.
- In the fifth check fixed rules turned down another 116 sentences for good,
  most of them for Lean notation or a formula that would not display. Of these
  17 were wrong, 72 imprecise and 27 correct.
- Ollama once stopped in the middle of an answer during the fifth check; that proof was
  taken up again where it had stopped. In two sentences of one proof fixed code
  changed a sign (`*` to the right `•`) only when the saved text was opened again (since 1.3.1 it does so at once);
  they were judged as first written, and that verdict counts in both columns.
- The lower figures elsewhere on this page (0.5% to 1.7%) are **not** what to
  expect. They were counted on proofs whose errors had already been used to
  improve the rules, or on a handful of files chosen by subject. They
  show what a change did to those proofs, nothing more.
- The **Exact** reading was not part of these checks. No model writes it, and it
  has audits of its own (above). Where a sentence matters, go by it.

**Has it become better?** Five checks on new proofs, as written: 11.0%, 9.4%,
8.9%, 10.5%, 6.3%. The first four differ by no more than luck: rules made from the
errors of one sample put that sample right and do next to nothing for the next.
Two things have lowered the figure on new proofs: the careful check, each of the three
times it was tried, and fixed code writing the opening sentences.

**What was changed between the third and the fourth check, and what came of it.** Some errors of
the third check can be read straight
off Lean's own lines, and fixed code now turns them down: a closed interval
$[a, \infty)$ for an open one, a product sign where nothing is multiplied, "for
all" where Lean says "for almost every", a composition written for a multiple
by a scalar, a quotient that is not there, "a monoid" where Lean gives only a
multiplication, and "the set is non-empty" where Lean says that an injective
map exists. Conditions of a goal that has a label from Lean are now added to
the sentence when it leaves them out; before, they were skipped. **This is a
replay, not a new error rate**: on the sentences already judged the new checks
turn down 25 of the 70 wrong ones, and no correct or imprecise one, in this
sample or in the 1,211 sentences of the one before. The rules were
made from these very sentences. **On the 30 new proofs they had nothing to do**:
not one of these checks spoke up, in any attempt at any sentence. They do no
harm and stay.

Imprecise sentences were gone through as well: 360 in that sample and the one
before. The largest group has no common cause (100). Next come Lean names shown
to a reader who does not know them (87), assumptions added in Lean's words (24),
a wrong word for a structure or its strength (21) and intervals or images in
Lean's form (21). Where the lines settle what is meant, fixed code now puts the
sentence right instead of turning it down; elsewhere it stays as it was. **This
too is a replay on used sentences, not a new rate**: 96 of the 360 now read
differently, and so do 8 of the 1,544 correct ones. Two AI models that had made
neither the rules nor the sentences judged them, without being told what had
changed. They called 57 of the 96 correct, but also 6 of 16 imprecise sentences
that had not changed, so part of that is a difference between judges. Of the 8
they called 7 correct and one imprecise, for something the change had not
touched. What was wrong before is mostly still wrong: these rules change how a
sentence reads, not what it claims. On the 30 new proofs they changed 18 of the
1,001 sentences. Fewer were called imprecise there (14% against 20%), but 18
sentences cannot account for that; other proofs and other judges can.

**The check before these two**, on 30 random proofs, is where the 9.4% comes
from:

| Reading | Sentences | Wrong | Range | Imprecise | Lean's exact line shown instead |
|---|---|---|---|---|---|
| Mathematician | 279 | 38 (13.6%) | 8–20% | 63 (23%) | 141 of 420 lines (34%) |
| Undergraduate | 298 | 41 (13.8%) | 9–20% | 42 (14%) | 122 of 420 lines (29%) |
| Learning Lean | 368 | 10 (2.7%) | 1–4% | 41 (11%) | 57 of 425 lines (13%) |
| All three | 945 | 89 (9.4%) | 6–13% | 146 (15%) | 320 of 1,265 lines (25%) |
| *Category theory, 12 proofs, all three* | 355 | 44 (12.4%) | 8–19% | 62 (17%) | 176 of 531 lines (33%) |

- Of 31 errors planted among the sentences its judges called 27 wrong and the
  other four only imprecise; all four were assumptions left out. So every
  opening sentence was gone through once more for that, which made nine more
  wrong, and every "wrong" verdict was checked again, which made five of 116
  imprecise. That last check was made by the AI model that had written the
  rules.
- The run found a fault in the program: on one of the 39 proofs a check
  added just before stopped with an error, and the undergraduate's reading
  was not written. It was repaired and that one reading written again; nothing
  else was changed or rewritten.

**And compared with the first one.** The same kind of check, on 30 other proofs
and the version before that, had found this:

| | First check | Second check | Difference, with its range |
|---|---|---|---|
| All 30 proofs | 109 of 991 (11.0%) | 89 of 945 (9.4%) | 1.6 points better (4 worse to 8 better) |
| Category theory | 64 of 239 (27%), 8 proofs | 44 of 355 (12%), 12 proofs | 14 points better (3 to 23 better) |
| Everything else | 45 of 752 (6.0%) | 78 of 856 (9.1%) | 3 points worse (7 worse to 1 better) |
| Lean's exact line shown | 31% of lines | 25% of lines | |

Only the difference in category theory is larger than the luck of the draw
explains, and the earlier figure for it had been split off after seeing the
results. **Over all proofs no improvement has been shown.** The count was
also a little stricter this time: without the extra search for left-out
assumptions the overall figure would be 82 of 945 (8.7%).

What had been changed in between: four kinds of error had made up 45 of the
109, and code now compares the sentences with Lean's own formulas for them
(see step 4 of "How it stays faithful to Lean"): the order of a composition,
a new variable told under the old one's name, conditions of the theorem left
out, and an object taken for another. On the proofs those rules were made
from they left 6.6% wrong; on new ones it is 9.4%, which is why the first kind
of figure is not to be trusted. The order of a plain composition, the largest
kind before, was not found reversed in any new sentence. Left-out assumptions
still get through (11), as does "X over Y" said the wrong way round (8); the
rest have no common cause that code could test for.

**What was tried: a second look by the same model.** Most other
errors have no common cause, so the local model was asked once more about a
finished sentence, seeing only Lean's record and the sentence and saying
whether the two agree. The mark was set beforehand: catch at least 30% of the
wrong sentences and turn down at most 5% of the correct ones.

| Second look | Wrong sentences caught | Correct ones turned down | Extra time |
|---|---|---|---|
| A verdict at once | 24 of 62 (39%) | 20 of 150 (13%) | 2 s a sentence |
| Reasoning first | 8 of 19 (42%) | 1 of 49 (2%) | 47 s a sentence |
| Reasoning only where the first objects | 11 of 62 (18%) | 6 of 150 (4%) | about 12 s a sentence |

The first turns down too much and the third catches too little. The second
passes the mark, on the 80 sentences it was tried on, but would take a proof
in all three readings about 26 minutes longer (it takes 3 to 9 without), so
it is not part of writing a reading. It has since become a check you can ask
for (below).

**What was changed after the second check, and what it does to those same proofs.** The
errors of that check with a mechanical cause were then put under fixed rules:
the braces of a set lost on the way ($V = 1$ for `V = {1}`), powers of values,
unions for joins, "X over Y" turned round, conditions left out, and others
like them. Replayed on the sentences already judged:

| The same sentences | Wrong before | Wrong now | Correct ones made worse |
|---|---|---|---|
| The 30 proofs | 89 of 945 (9.4%) | 73 of 945 (7.7%) | 0 |
| Category theory, 12 proofs | 44 of 355 (12.4%) | 42 of 355 (11.8%) | 0 |

Another 59 of the 190 imprecise sentences read better: their sets have braces,
their conditions are said in words. On the 30 proofs of the check before, no
verdict changed. **This is not a new error rate.** The rules were made from
these very sentences, and the author of the rules judged which ones they put
right. On the new proofs of the third check the figure was 8.9%, not 7.7%.

**The trial of the careful check, before it was built in.** The slow
second look from the table above ("Reasoning first") was tried again on the 39
proofs of the second check. Nothing of it had been tuned on them; its prompt, its
settings, the sentences and the mark were written down before it ran. It was
asked about all 104 sentences that are wrong as the program now leaves them,
and 200 correct ones drawn at random:

| | Turned down | Range | The mark |
|---|---|---|---|
| Wrong sentences | 44 of 104 (42%) | 31–55% | at least 30% |
| Correct sentences | 1 of 200 (0.5%) | 0–2% | at most 5% |

It caught 11 of 38 wrong sentences in the mathematician's reading, 24 of 48 in
the undergraduate's and 9 of 18 in the one for learning Lean; 22 of 42 in
category theory and 22 of 62 elsewhere. At about half a minute a sentence it is
off until you press **Careful check…** on a proof (see "The desktop app"). From
this trial about 6% wrong had been worked out for a reading after the check;
measured on new proofs it was 5.6% the first time and 8.7% the second.

### Earlier measurements, on proofs used to improve the rules

Everything from here to "Fewer lines of Lean" records how the program was
developed. The rates in it are for proofs whose errors had been studied, so
they are far lower than on a new proof (see "How often a sentence is wrong").

The twelve sample proofs (five core Lean, seven Mathlib) were explained and then
audited sentence by sentence against Lean's trace by a separate, stronger model
that did not know which system wrote them. "Major" means a false statement about
the mathematics or about what the proof does; "minor" means true but imprecise,
attached to the wrong step, or Lean jargon shown to a non-Lean reader.

| Version | Proofs explained | Sentences | Major | Minor | Seconds per proof |
|---|---|---|---|---|---|
| `gemma4:12b`, before effect lines | 12 of 12 | 204 | 3 | 3 | 32 |
| `gpt-oss:20b`, before effect lines | 10 of 12 audited | 146 | 3 | 25 | 57 |
| `gemma4:12b`, with effect lines | 12 of 12 | 195 | 3 | 0 | 32 |
| `gemma4:12b`, effect lines plus the automation rule | 12 of 12 | 190 | 3 | 4 | 31 |
| `gemma4:12b`, restating the Exact reading, every sentence checked | 12 of 12 | 185 | 1 | 20 | not timed separately |
| `gemma4:12b`, the same with the rules added since | 12 of 12 | 186 | 1 | 16 | 117 (average over all 36 proofs) |
| `gemma4:12b`, with the Exact reading's later additions | 12 of 12 | 186 | 0 | 7 | 140 (average over all 36 proofs) |
| `gemma4:12b`, with the types of introduced variables (current) | 12 of 12 | 187 | 0 | 11 | not timed (the run was interrupted) |
| `claude-opus-5-5` over the Claude API, writing and checking, same Exact reading | 12 of 12 | 230 | 0 | 6 | 160 (average over all 36 proofs) |

The first four rows are the earlier design, in which the model explained each
proof from Lean's trace. What they show, and what the last row adds:

- On these twelve short samples, written for ProofLens, 98–99% of sentences
  were judged accurate, and about three per run were plainly wrong. That number did not move across four runs and three sets
  of changes, so it looked like the limit of this model, not something more
  prompt work would fix. This holds for these short proofs only: on real
  proofs from Mathlib the model did several times worse (next section).
- The last row is a fresh run of all twelve after the rules of the next
  section were added: again one wrong sentence (the direction of one
  rewrite), with the exact line shown in place of a sentence 21 times.
- The current design in its first run (the row before) had one wrong
  sentence, and showed the exact line in place of a sentence 13 times. Nine of its 20 minor findings were
  slips of form (LaTeX inside quoted Lean code, a doubled backslash, a label
  copied from the model's input), which are now put right by code, as is a
  remainder `n % 3` written in the notation of a congruence. It is
  slower, because every sentence gets its own check: the samples and the 24
  real proofs of the next section together took 71 minutes, about two
  minutes a proof.
- Which sentences are wrong changes from run to run. The injectivity proof was
  explained correctly in one run and backwards in the next.
- The larger local model was not better: the same number of major errors on
  fewer sentences, many more minor ones, and nearly twice as slow.
- Each row is a single run. The model's output varies from run to run, so
  differences of one or two errors between rows are within the noise.
- The auditor is itself an AI model. Two of its findings were checked by hand and
  were real errors; the rest were not individually verified.
- In the earlier design the model's own review step did not flag most of the
  major errors. A model check passing is weaker than it looks; the computed
  "effect" under each step is the dependable part.

To compare models yourself: `python tools/compare_models.py MODEL_A MODEL_B`.
The Claude API has been tried as writer and checker on all 36 proofs (the
last row, and "Tried on real proofs" below); as checker only, with the local
model writing, it is still untried. See "Choosing the model".

### Tried on real proofs

The samples above were written for ProofLens. `tools/realworld.py` takes
eighteen files written by other people out of the downloaded Mathlib: ten from
its Archive (IMO problems, two of the "100 theorems") and eight library files
(factorials, gcd, Bertrand's postulate, sums of four squares, coprimality,
Cauchy sequences, specific limits).

**Lean and the tree builder.** All eighteen files are checked and read: 314
proofs, of which 233 have tactic steps (1,660 steps) and 81 are pure terms.
Getting there took fixes for things no sample had: proofs written as a term
with tactic blocks inside (66 of the 233), `calc` blocks, tactics run on
several goals by `<;>`, hypotheses shadowed by `rw … at h`, and the new Lean
module syntax. As a self-check, all 53,387 hypothesis names shown for these
files equal the names Lean printed.

**The Exact reading.** For 24 of these proofs (4 to 13 steps each, two of
them terms) two auditors checked its 306 lines against Lean's raw goals. They
found no false line and four imprecise ones; three of those shared one cause
(hypotheses compared by name), since fixed.

**The model-written readings** (`gemma4:12b`) of the same 24 proofs, audited
the same way, under both designs. "Earlier" is the model explaining from
Lean's trace; "current" is the model restating the Exact reading with every
sentence checked on its own:

| Real proofs (24) | Earlier design | Current design, first run | Current design, with the fixes below |
|---|---|---|---|
| Model-written sentences | 668 | 617 | 586 |
| Plainly wrong ("major") | 51 (7.6%) | 23 (3.7%) | 3 (0.5%) |
| Imprecise ("minor") | 64 | 91 | 89 |
| Exact line shown in place of a sentence | none | 98 | 114 |
| Proofs with a wrong sentence | 9 | 11 | 3 |
| Worst proof | 12 wrong sentences | 6 wrong sentences | 1 wrong sentence |
| Proofs the model failed to explain at first | 3 | 1 | 0 |

The last column is one fresh run of all 24 proofs (and the twelve samples: 70
minutes together) after every fix described below, audited with the
instructions in `tools/audit_instructions.txt`. One proof was then explained
and audited once more, to replace a garbled symbol; its figures are counted
in place of the first ones.

What the first two columns show:

- The current design halves the plainly wrong sentences and no longer has
  whole proofs told wrongly. In the earlier design five proofs held 43 of the
  51 errors: once the model misread a proof (a case split on `k` taken for an
  induction on `n`; which of two quantities divides the other), it repeated
  the misreading for all three readers. The proof it got most wrong (12
  sentences) now has one wrong sentence.
- It does not remove them. What is left is spread thinner, over more proofs,
  and is mostly Lean read wrongly in a single line that the checking model
  then let through: `Tendsto … atTop atTop` told as "converges" and as "tends
  to 0" (four sentences), an induction on the hypothesis `n < m` told as
  induction on `n`, an induction hypothesis given a "for all" it does not
  have.
- Six of the 23 were one mistake in one proof: links of a `calc` chain of
  equivalences told as "the claim reduces to …". The Exact line for such a
  link did not say what the link proves. It now does where Lean records it,
  and a rule rejects that wording. That proof was then explained and audited
  again: 44 sentences, none wrong.
- Seven more were the two misreadings named above, in two proofs that had
  eight wrong sentences between them. The Exact
  reading now says what a limit formula means and what an induction on a
  known fact runs over, and rules reject "converges" for a function that
  tends to infinity, "induction on `n`" for an induction on `n < m`, a "for
  all" given to a fixed variable, a fact called the induction hypothesis
  that the author did not name `ih`, and `Tendsto`/`atTop` shown to readers
  who do not know Lean. Both proofs were explained and audited again: 80
  sentences, two wrong (before: 88 and eight), neither of them one of those
  misreadings, and 13 imprecise (before: 21). The two that are wrong: a
  chain of inequalities told with the wrong links, and "a sequence
  converging to 0 and a sequence converging to 1 would imply 0 = 1" for one
  sequence with two limits, which the auditor called borderline. The new
  Exact reading of these two proofs (38 lines, 16 of them with the new
  statements) was audited too: no false line, and one loose phrase ("grows
  beyond every bound"), since tightened.
- Counting both re-runs, the readings then had 11 known wrong sentences in
  611 (1.8%), still in ten proofs.
- One sentence in seven (98 of 715) was replaced by the exact line. Some of
  those replacements were unnecessary: the checking model also rejects
  correct sentences (for instance "this is the assumption" for a step that
  closes the goal with a hypothesis).
- Minor findings went up, not down. The model now stays close to the Exact
  lines and so carries Lean's notation into the readings for people who do
  not read Lean (`Tendsto`, `atTop`, `n.descFactorial k`, `False` for a
  contradiction). About a fifth of the minor findings were slips of form
  that code now puts right.
- The two term proofs were not the problem (no wrong sentence in either,
  under either design).
- One proof first failed with "the answer was cut off". A failed answer now
  costs only the sentences that needed it, not the proof.
- Each figure is one run, one model, and auditors that are themselves AI
  models; findings they marked as borderline are counted as major here. The
  two designs were audited with the same instructions, by different auditor
  runs.

What the last column shows:

- Three wrong sentences in 586, in three proofs, each called borderline by
  its auditor: the natural-number square root written with the ordinary root
  sign, so that an inequality between it and the real root reads as trivial;
  a step closed by a lemma used in reverse told as "the symmetry of the
  biconditional"; and a side condition that remains to be proved told as a
  fact from which something follows.
- Why it fell from 11 cannot be read off one run. Rules were added, the
  instructions for two of the three readers gained one sentence, and the
  model writes something else each time it is asked anyway. Auditors differ
  too: the proof that was redone was audited twice (the first auditor had
  lost its instructions and worked from this README's definitions), and one
  sentence was called imprecise by one and wrong by the other. It is
  counted as wrong.
- Lean notation for readers who do not know Lean was the aim of the last set
  of rules. The forms they reject are gone: no finding mentions `False`,
  `n.succ`-style notation, a hypothesis name, a goal label or `Tendsto`. But
  32 of the 89 minor findings are still Lean notation of other kinds, about
  as many as before (the earlier audits did not count them separately; by a
  reading of their reports, between 35 and 40):
  - names of Lean definitions kept as names (`descFactorial(n, k)`, `pred`,
    `IsCoprime`, `solutionSet`, `range`): about half. These are left alone on
    purpose. Asked for ordinary notation, the model wrote Lean's
    natural-number square root as `√`, which is a different number; a name
    it does not replace cannot be replaced wrongly.
  - cast arrows `↑`, `n : ℕ` for "a natural number n", `{n}` binders;
  - `*` for a product and `%` for a remainder, which code now rewrites
    (`·`, `mod`).
- 17 of the 89 are slips of form (a bare `^` before a bracket, `\text{in}`
  for `∈`, LaTeX inside quoted code); five kinds are now put right by code,
  in 26 sentences of the saved readings. Those corrections were not audited
  again.
- The exact line now stands in for one sentence in six (114 of 700). Five of
  those replacements came from the new rules; the rest from the checking
  model, which rejected more sentences in this run than in the first.

**A further batch of fixes** followed, each taken from a finding above or from
an auditor's note on the Exact reading: the notes on natural-number
arithmetic, the side conditions of a rewrite, the direction of an
equivalence that a step leaves, the recursive use of the theorem being
proved, and the rules that go with them (see "How it stays faithful to
Lean"). Fifteen of the 36 proofs changed and were explained again, some of
them two or three times as rules were added, and audited after each time.

- The Exact reading of those proofs was audited with the new statements in
  it (`tools/audit_instructions_exact.txt`): 221 lines, no false line and no
  misleading one.
- The model-written readings of the 24 real proofs, taking for each proof the
  audit of the reading it has now: 586 sentences, 3 wrong, 77 imprecise, and
  134 exact lines shown in place of a sentence. Three wrong is what it was
  before the batch, and one of the three is the same sentence, in a proof
  the batch did not touch. The natural-number root written as `√` is gone.
  The side condition told as a fact was written three times by the model
  and was wrong three times, differently each time. New is a variable given
  the type of the real numbers where Lean has the non-negative reals.
- On the way, audits of intermediate readings found things that rules then
  removed: two blocks of a term proof introduced by "it suffices to prove",
  and a rewrite with the theorem itself explained as a property of the gcd
  (first seen in the very first audit of that proof).
- So at this level the count of wrong sentences no longer falls with each
  fix. Each fix removes its kind of error, the model makes another kind
  elsewhere, and two auditors do not draw the line in the same place: one
  counted 15 uses of a Lean definition's name (`mersenne(k + 1)`) as
  imprecise where the others counted none.

**Then the facts a step names.** The wrong sentences that kept coming back
were about steps such as `cases lt_irrefl _ hnm`, where the line said only
"finishes the proof" and the model made up how, often from what `hnm` had
said several steps earlier. The Exact line now lists the facts a step names,
each as it stands at that point, and says what tactic steps written inside a
step prove when that is not the step's own goal. That changes most lines, so
all 36 proofs were explained again (84 minutes) and audited again, the Exact
reading and the sentences both.

- Sentences on the 24 real proofs in that run: 595, of which 7 wrong and 76
  imprecise. On the twelve samples: 185, none wrong, 6 imprecise.
- None of the 7 was of the kind aimed at: no finding in this run has a step
  explained from an outdated fact, and the side condition that had been told
  wrongly three times was told rightly. The 7 were other things: a block run
  on two goals told as proving one here and one elsewhere (twice), a changed
  fact told as a changed claim, a variable given the wrong kind of number,
  a goal still open told as secured, and two in one proof about a sum.
- Four of the 7 (the first three kinds) were then dealt with, two kinds by
  rules and one by a clearer line ("the steps of every run are set out
  together"), and the seven proofs concerned were explained and audited
  again: all four gone.
  As the readings of these 24 proofs now stand, after several rounds of rules
  written against their errors: 595 sentences, 3 wrong (0.5%), 77 imprecise,
  and 125 exact lines in place of a sentence. For the third time running
  the count is 3, and for the third time they are not the same three.

**Then the types of what a step introduces.** The Exact line now says what
kind of thing a new variable is ("introduces `k : ℤ`"), and says once per
part that Lean gives a division by `0` a value where a formula writes one.
All 36 proofs were explained again by the local model and audited again.

- The Exact reading: 389 lines, no false line and no imprecise one.
- Sentences on the 24 real proofs: 582, of which 4 wrong and 84 imprecise,
  with 134 exact lines in place of a sentence. On the twelve samples: 187,
  none wrong, 11 imprecise.
- The 4, none of a kind seen before: `exact exists_or.symm` told as "the
  symmetry of the biconditional" to two readers (the fact used is that
  "there exists" distributes over "or"; `.symm` only turns it round), a
  remaining claim `1 + k < n → True` told as `1 + k < n`, and a lemma said
  to be applied to `1 < n - 1` where the step first derives `1 < (n - 1)!`
  from it. Nothing was changed for them.

**Then the same 36 proofs with the Claude API** (`claude-opus-5-5` writing
and checking, `--backend claude`), from the same Exact lines and audited with
the same instructions by auditors who were not told which model wrote what.
On the 24 real proofs:

| | `gemma4:12b` (local) | `claude-opus-5-5` |
|---|---|---|
| Model-written sentences | 582 | 816 |
| Exact lines shown in place of a sentence | 134 | 5 |
| Wrong | 4 | 2 |
| Imprecise | 84 | 17 |
| of those: Lean notation shown to a reader who does not know Lean | 34 | 8 |
| of those: slips of form | 16 | 2 |
| of those: other | 34 | 7 |

- Claude's two wrong sentences are one slip, in two neighbouring sentences
  for the Lean learner: Lean's `cos x ^ 2`, which is (cos x)², written in
  LaTeX as `\cos x^2`, which shows the cosine of x². Its auditor called it a
  carry-over of Lean's spelling that could also be counted as imprecise; the
  local model made the same slip once, and that auditor did count it so.
  Code now puts such a formula right from the lines (`\cos^2 x`), also in
  explanations already saved, and a rule asks for brackets where a part has
  both the power of a cosine and the cosine of a power. That proof of
  Claude's was audited again as it now reads: 36 sentences, none wrong and
  none imprecise. Counting that, no sentence of Claude's on the 24 real
  proofs stands as wrong; the table keeps the figures as first audited.
- One auditor noticed a part of a sample that opened, for one reader,
  without its goal and induction hypothesis: the model may leave out a line
  that states a goal, and nothing was shown in its place. Such a line is now
  shown as it stands (35 of them in the saved readings: 33 in the local
  model's, 2 in Claude's), which adds to the exact lines counted above.
- No sentence of Claude's was found to tell a step wrongly: no wrong
  direction, case, lemma or fact, in 816 sentences here and 230 on the
  samples (none wrong, 6 imprecise).
- It also leaves far less to the fallback: 5 exact lines against 134, so its
  readings are nearly all prose, and longer (816 sentences against 582 for
  the same lines).
- What it cost: about $13.60 at list prices for the 36 proofs (1,422
  requests, 96 minutes, about 160 seconds and $0.38 a proof), most of it the
  model's thinking. The local model costs nothing per proof and took 140
  seconds a proof when last timed.
- The limits of this comparison: one run of each model; and the auditors are
  AI models of the same family as the writer here, told nothing about who
  wrote the sentences but possibly sharing its blind spots. By that measure
  and on these proofs, two wrong in 816 is about one in 400.
- Since this was measured, what the writer and the reviewer are told has
  changed (see "Fewer lines of Lean for readers who do not know it"), and
  the Exact lines of three of the 36 proofs with it. Every reading Claude
  wrote is so out of date: it is left out of a page until Claude is run
  again, and the figures in this comparison are for the instructions as
  they then were. The local model's readings were written anew. Claude has
  not been run on the second set of proofs at all.

### Tried on proofs it was not tuned for

Every figure above comes from the same 36 proofs, and every rule was written
after an audit of those proofs. To see what holds elsewhere, a second set
was taken (`python tools/realworld.py --fresh`): 13 files chosen by subject
before ProofLens had read any of them (three more IMO problems, the birthday
problem, the MIU language, lattices, Bézout's identity, the pigeonhole
principle, binomial coefficients, Fibonacci numbers, the trace of a matrix,
floors of rationals, the real logarithm), and from each file the first proof
Lean accepts that has 6 to 30 tactic steps. Lean accepted all 13 files (274
tactic proofs), and nothing was left out or swapped.

**The Exact reading** of those 13 proofs, audited as before:

| | Lines | False | Imprecise |
|---|---|---|---|
| As it was when the first set had none | 244 | 2 | 7 |
| After the fixes below | 243 | 0 | 2 |
| After the extractor was extended (the four proofs it changed audited again) | 243 | 0 | 0 |

- The two false lines. Mathlib's `lemma` is `theorem` under another keyword,
  and the extractor reports no body for it (nor for a declaration after
  `open X in`): such a tactic proof was announced as "written as a term ...
  not the whole argument". And a step that restates a hypothesis the case's
  pattern had named (`dsimp at *`, `specialize ih ...`) was told as bringing
  in a new one, "not the earlier `IH`". Both were general: the 13 files have
  46 `lemma`s. Both are fixed.
- The imprecise ones that were fixed: a contraposition told as a fact that
  "changes"; `rwa`, whose lines ended on a claim that "suffices" with nothing
  saying which known fact then closes it; a variable that a pattern
  (`rcases h with ⟨n, rfl⟩`) or a case (`| succ k ih`, after `intro k`)
  brings in under the name of the one it replaces; the first term of a calc
  chain called a link; a calc link whose inner steps prove only something it
  needs; a definition with tactic blocks inside it called "this proof"; and
  `suffices`, which now says that its inner steps prove the earlier claim
  from the new one.
- The two that remained needed something the extractor did not record: a
  goal that asks for an object (a bijection) and not a statement was called
  a "claim" to "prove", and the note on natural-number subtraction was
  missing where the subtraction stood only in a calc link Lean keeps no goal
  for. A third was filed once as imprecise and once as a remark: the note "a
  `/` between integers rounds" did not say which `/` it meant in a formula
  that also divides rationals.
- None of the fixes up to here changed a line of the first 36 proofs.
- The extractor was then extended for those three (step 1 of "How it
  works"). A goal that asks for an object now reads "To give: an element of
  `A ≃ B`" and is met by a step that "gives the element ... that is asked
  for"; a calc link justified by a term says what it states (`k ≤ f (f (n -
  1))`), and the notes on its arithmetic come with it; and where a formula
  has a `/` that rounds beside one that divides exactly, the note says that
  not every `/` is of the rounding kind. Lean checked all 31 files again;
  the lines of seven proofs changed (four of these 13, two of the first 24
  and one sample), and those 146 lines were audited: none false, none
  imprecise.

**The local model's sentences** (`gemma4:12b`) on the same 13 proofs:

| | Sentences | Wrong | Imprecise | Exact lines in place of a sentence |
|---|---|---|---|---|
| First run, on the corrected Exact lines | 388 | 6 | 91 | 177 |
| After the changes below, explained again | 389 | 9 | 69 | 162 |
| As they now stand: one proof explained once more with two further checks | 387 | 6 | 74 | 170 |

- Three of the six were of kinds a rule can catch, and now does: an integer
  division written as an ordinary fraction, a recursive use of the theorem
  told as "the theorem's hypothesis", and a `suffices` told backwards (the
  clearer Exact line above). None of the three came back.
- The other three were plain model errors (a wrong quantity in a formula),
  and the second run made new ones of that sort: nine in all, among them a
  59-digit number copied with six digits doubled and an embedding arrow `↪`
  written as a plain arrow (twice), all three in one proof. Two more checks
  were added for those, and that proof explained and audited again: 39
  sentences, none wrong. The six that stand are in four other proofs and are
  not of a kind a rule would catch.
- Slips of form went down (names with underscores inside a formula, an
  unescaped `#`, LaTeX inside quoted code are now put right by code, also in
  explanations already saved); Lean notation shown to readers who do not
  know Lean (`↑`, `Fin 23`, `Icc 1 n`) is most of what is left.
- Nearly a third of the lines fell back to the exact line, against a fifth
  on the first set. One cause was a sentence for a dozen lines at once (a
  `rw` with many rules), which no rewrite of that one sentence can put
  right; such a sentence is now asked for again in pieces of three lines,
  each checked like any other. That brought the lines lost this way from 54
  to 18.

**A third set, for the Exact reading only** (`--fresh2`), taken the same way
after all of the above: 20 more files in areas neither earlier set has (four
IMO problems, Königsberg, monotone subsequences, functions on sets, groups,
the order of an element, the intermediate value theorem, roots of
polynomials, uniform probability, cardinality of finite sets, the degree-sum
formula, mean inequalities, divisors, determinants, digits, lists, finite
cardinals). Lean accepted all 20 (1,184 tactic proofs); two have no proof of
6 to 30 steps, so 18 proofs were read. No model was involved.

| | Lines | False | Imprecise |
|---|---|---|---|
| As the reading stood after the second set | 373 | 3 | 13 |
| After the fixes below (the eight proofs they changed audited again) | 373 | 0 | 0 |

- The three false lines were one fault. A step may act on several goals (it
  is run once on each, or `exacts [...]` closes four), and the fact of one
  name need not say the same in all of them: `hx : x ∈ s₁` in two goals and
  `x ∈ s₂` in the other two. The line listed the facts the step names with
  the statements of the first goal only. It now gives each statement with
  the goals or runs it holds in: "`hσ` (`σ ∈ ofSign 1` in run 1,
  `σ ∈ ofSign (-1)` in run 2)".
- The imprecise ones, all fixed: a fact left off that list because the step
  reuses its name (`rcases f hs with hs | hs`, `have : P := g this`,
  `suffices P from g h`: what stands before `with` or after `:=` or `from`
  is the fact known before); Lean showing a hypothesis under another name
  when a new one takes its name (`head✝` becomes `head✝¹`), which was told as
  every fact about it changing and is now told as a renaming; a step run
  again and again on what it left (`iterate 6 apply Or.inr`), told as one
  change; and a part that is one step whose inner steps prove one piece of
  its goal.
- Again none of the fixes changed a line of the 49 proofs read before.

**A random sample** (`--sample`). The three sets each take from a file the
first proof of a middling length, which favours the early, simple lemmas. So
60 proofs were drawn at random, with a fixed seed, from the 1,636 tactic
proofs Lean accepted in those 51 files and no auditor had read, of any
length (from 2 lines of the reading to 63).

| | Lines | False | Imprecise |
|---|---|---|---|
| As the reading stood after the third set | 502 | 18 | 4 |
| After the fixes below (the seven proofs they changed audited again) | 498 | 0 | 0 |

- All 18 false lines were in three proofs and had one cause: `conv`. Inside a
  `conv` block Lean's goal is not a statement but the part of the claim in
  focus, which the steps rewrite; Lean prints it with `|` where a goal has
  `⊢`. The reading called it a claim "to prove" and told each rewrite of it
  as a backward step after which "it now suffices to prove" a number. It now
  says "In focus, inside `conv`: `e`", tells a step as "changes what is in
  focus from `A` to `B`", and says on the block's own line that the steps
  inside it rewrite a part of the claim and prove nothing by themselves. The
  layers of syntax Lean records for the body of a `conv` block are no longer
  shown as steps within steps.
- The other 57 proofs (464 lines) had no false line. The
  imprecise ones: a contraposition said to simplify the new fact and not the
  new claim, which it also does; and a `suffices` set out as a part of its
  own, whose first inner step worked on a goal the part had not stated.
- Two of the earlier proofs changed by a line each: the wording of a
  contraposition in the second set, and a goal now stated at the start of a
  part in the third (audited again: nothing found).

**One proof for every kind of step not yet read** (`--cover`). Each round had
found its false lines in a kind of step the reading had not been checked on.
The 1,691 proofs Lean accepted in the 51 files have 140 kinds of tactic step
between them (as Lean names its syntax); the proofs auditors had read so far
had 86. For each of the other 54 the shortest proof that has it was taken:
44 proofs, with `by_contra!`, `intros`, `nth_rw`, `convert!`, `subst`,
`wlog`, `match`, `case`, `injection`, `repeat`, `choose`, `fun_induction`,
`grind =>` blocks and the rest.

| | Lines | False | Imprecise |
|---|---|---|---|
| As the reading stood after the random sample | 683 | 5 | 13 |
| After the fixes below (the fifteen proofs they changed audited again) | 685 | 0 | 5 |

- Two of the five false lines were made by a fix of the round before: once a
  hypothesis shown under a new name (`x` as `x✝`) stopped counting as a
  change to the facts about it, a fact that binds an `x` of its own was told
  as changed "from" a statement "to" the very same one. A fact printed as
  before is now never told as changed.
- The other three: steps inside a step said to "prove only `X`" where the
  inner step ran on two goals and proved two things; `repeat`, whose last run
  fails and changes nothing, said to have finished the proof; and "the steps
  inside it prove that fact" said of the fact a `refine` adds, where they
  prove the other direction of the equivalence.
- A first fix for the first of those made a line of its own false (a stage
  of the claim that `repeat` works through was named as a side goal); the
  second audit caught it, and a third found nothing.
- Imprecise ones that were fixed: `intro k _ hnk ⟨u, hu⟩` labelled `intro k`;
  `case inl h =>` giving a fact its name without a line saying so; a `match`
  arm whose variable repeats the name of the one matched on; a note on
  natural-number `-` left standing over a formula that `zify` had moved to
  the integers; `wlog`, after which the claim reads the same and is about
  new variables; an `equals` inside `conv`, which does prove something; a
  calc link that names a fact, taken from the goal the block began with and
  not the calc step's own.
- The five left, each a kind that the printed goals do not show: a variable
  replaced under its old name earlier in the proof is listed in a later goal
  line as one "the proof started with"; `obtain rfl := Subsingleton.elim i
  j` changes an instance hidden in the claim, which prints the same (twice);
  `rintro (rfl | ⟨c, rfl⟩) <;> ...` splits off a case and closes it inside
  the one step, and the line reads as one change; and a `filter_upwards ...
  with x hx using ...` label is cut after `x`.
- No line of the proofs read in earlier rounds changed, except three `conv`
  lines of the sample, reworded and audited again.

**A second random sample** (`--sample2`), drawn after all of the above to see
whether a round would come back with nothing: 60 more proofs with a new
seed, from the 1,532 that none of the rounds had taken.

| | Lines | Steps told wrongly | Other findings |
|---|---|---|---|
| As the reading stood after the round before | 411 | 0 | 1 |
| That one proof after the fix, audited again | 11 | 0 | 0 |

- No line said anything false or imprecise about what a step did, about a
  goal, about the facts a step names or about the arithmetic: in 59 of the
  60 proofs the four auditors had no finding at all.
- The one finding was a formula, in the eleven lines of one proof. Lean
  prints a `do` block over several lines; put on one line with spaces, `do
  let b ← mb` and `f b a` read as one statement, which is another term. The
  first auditor called it imprecise, a later one false. The breaks between
  the statements of a `do` block are now kept as `;`, and an auditor who
  compared all 26 blocks of that proof with Lean's print found nothing.

### Fewer lines of Lean for readers who do not know it

Where a sentence fails its checks the page shows the exact line in its
place. That is safe, and of little use to a reader who does not know Lean:
after the rounds above the mathematician's and the undergraduate's readings
showed such a line for about one step in four. Two things caused most of
them. The reviewer saw only the lines a sentence restates, so it turned down
correct sentences that said where a step happens ("in the case m < n"). And
the writer could not say what a case is about, because Lean's label for a
goal (`succ`, `inl`) does not say it, so it guessed or was told not to.

Three changes were made, described in "How it stays faithful to Lean": the
sheet says which step made each labelled goal and from what goal; the
reviewer is given that and the facts Lean has on record where the lines
start, and must say for every separate claim of a sentence where it is
found; and fixed code puts Lean's notation into the ordinary one where the
two say exactly the same. All 49 proofs (the 12 samples and both sets of
real proofs) were then explained again and audited blind, twice:

| | Exact lines shown: mathematician | learning Lean | undergraduate | Sentences | Wrong |
|---|---|---|---|---|---|
| Before | 112 (24%) | 40 (8%) | 107 (22%) | 1,161 | see below |
| Reviewer given the known facts, asked for one verdict | 44 (10%) | 26 (5%) | 25 (5%) | 1,321 | 23 (1.7%) |
| Reviewer asked claim by claim, and told where labelled goals come from | 88 (19%) | 20 (4%) | 76 (16%) | 1,220 | 16 (1.3%) |

- The loose reviewer of the second row removed most exact lines and let
  wrong sentences through with them: 11 in 670 on the first set, where the
  audit before had found 3 in 586. The strict one of the third row is what
  ProofLens now uses. It gives back about half of what the loose one gained
  and is wrong less often.
- By set, as it now stands: the samples 189 sentences, none wrong; the
  first set of real proofs 618, 9 wrong (1.5%); the second set 413, 7 wrong
  (1.7%). Imprecise sentences on the first set went from 89 to 49, mostly
  Lean notation that is no longer shown.
- Where the wrong sentences came from was checked one by one against the
  readings before this round. Of the 16, 13 stand where the earlier reading
  had a correct, more cautious sentence, and only 2 where it showed an exact
  line. So the errors did not come in through the places the exact lines
  left: they came with the freer wording the writer is now allowed (a case
  told by what it is about, a lemma told by what it says).
- The first set's earlier figure, 3 in 586, was reached after several rounds
  of rules written against those very sentences. Explained anew under new
  instructions, the same proofs came out at 9 in 618, the level of the
  second set. On a random sample of new proofs the rate was far higher
  again: 11%, then 9%, 9% and 10% on three others (see "How often a sentence is wrong").
- Four kinds of error in that audit were ones a fixed rule can catch, and
  now does: a fact a step only uses told as "added to the known facts", an
  induction that generalizes a variable told as one "for a fixed n",
  `IsCoprime` written as gcd = 1, and a changed fact told as the claim being
  replaced. Run over all 1,220 saved sentences, the four rules reject the 5
  sentences the auditors had marked wrong for these reasons and no other.
  The four proofs those sentences are in were explained again and audited
  again: 140 sentences, 1 wrong, where the same four proofs had 6 wrong in
  145. None of the six came back. The one is new, in another sentence (a
  product taken over the set `t'` where the goal has `t`), and 5 more steps
  of these proofs are shown as exact lines (28 against 23). With those four
  proofs as they now stand the 49 proofs have 11 sentences marked wrong in
  1,215; but that is a figure for sentences the rules were written
  against, and the 16 in 1,220 is the one to go by.
- What the reviewer still misses are reasons a sentence makes up: why a
  one-line `exact` term proves its goal, or a "since A, B" between two facts
  the proof does not connect. No rule tried so far catches those without
  turning down good sentences as well.

**Time.** One part of a proof, for one reader, takes the local model about
23 seconds (a request to write, then one to check each sentence), much the
same for each of the three readers: 121 minutes for the 49 proofs, or two
and a half minutes a proof. Nothing in a part depends on another reader's
part, so the parts are now written one reader at a time and each is saved
as it is done. One reading of a proof is there in about 50 seconds, and the
app writes only the reading in view unless asked for all three (see "The
desktop app").

Where that time goes, measured with `tools/timing.py` for the mathematician's
reading:

| | five sample proofs | one proof of 83 steps in 16 parts |
|---|---|---|
| Writing and repairing | 46 s | 128 s |
| Checking each sentence | 71 s | 251 s |
| Rewriting what failed | 13 s | 74 s |
| All of it | 129 s | 457 s |
| ProofLens's own code | 0.1 s | 0.5 s |

More than half is the check, which is what the accuracy rests on, so it was
left as it is. What was cut is waste: about one answer in fifty used to fall
into repeating itself (`\textstyle \textstyle …`) until it hit the length
limit, and was then asked for again with the model loaded anew. The cause was
the grammar (see [What the pipeline adds to the
model](#what-the-pipeline-adds-to-the-model)); it is gone, and an answer that
repeats itself is now ended within a few seconds. The long proof took 576
seconds before and 457 after, a small one that had looped on one part went
from minutes to 28 seconds, and proofs where nothing had looped take as long
as they did. Each is one run of a model whose speed varies a little.

So the honest figures are these. Four times the Exact reading had false
lines on proofs of kinds its rules had not met: 2 in 244, then 3 in 373, 18
in 502 and 5 in 683, each time from a few general faults (a keyword, a step
on several goals, a whole mode of Lean, a fix that overreached), and none
after those were fixed. The fifth time, on proofs drawn at random, no step
was told wrongly in 411 lines and one proof had its formulas misquoted.
The audit of the summaries in December 2026 came upon one more false line, in
a proof not read before: where the tactic `ext` runs in the proof of a
theorem whose name ends in `.ext`, the reading said the theorem was being
used on itself. Of the 51 such remarks in the saved readings two were false
(the other took a theorem of the same short name for the one being proved);
both are corrected, and the other 49 stand as they were.
Every kind of tactic step in these 51 files has been read by an auditor in
at least one proof. Other files will have other kinds.

The local model's sentences, in the latest audit of all 49 proofs: 16 wrong
in 1,220. None of them is in the 12 sample proofs; on the real proofs it is
9 in 618 for the first set and 7 in 413 for the second, against one in 27
in the first run of all. The lower figure once given for the first set (one
in 150 to 200) held for readings that several rounds of rules had been
fitted to. Written anew under new instructions those proofs came out like
the others, and each round has shown the same: a rule removes the errors it
was written for, and a new run makes a few new ones elsewhere.

Those figures, between one and two sentences in a hundred, were taken for the
level to expect on any real proof. **They are not.** Both sets had been worked
on, and both were chosen by subject. On proofs drawn at random from files
never used, 11%, 9%, 9% and 10% of the sentences were wrong in four checks, and
31%, 25%, 34% and 28% of the lines had to be shown as Lean's exact line (all
before fixed code took over the opening sentences; see [How often a sentence is
wrong](#how-often-a-sentence-is-wrong)). Nothing on the page marks which
sentence is the wrong one. Take every figure as the result of audits by
AI models that do not always agree, on a model whose output varies: when the
mathematician's reading of the second set was audited once more, unchanged,
for the comparison under [Where ProofLens stands](#where-prooflens-stands),
the auditors marked 3 of its 118 sentences wrong, two of which had passed
before. The same reading written anew, twice, under the next round's rules
had 5 marked in 134 and 2 in 133: 7 in 267, or 2.6%, one of them beyond
doubt. That is the same rate; what improved is that Lean's exact line had to
stand in 46 times and not 68. The summaries above longer proofs can be wrong
as well: one sentence in 10 was, on 40 proofs not met before (see
[The proof in short](#the-proof-in-short)). Read
the three model-written readings as a guide to what a proof is doing, turn
on **Show exact lines** (or click a sentence) to see the lines it stands
for, and rely on the Exact reading (and the goals under each step) for what
the proof actually does.

**Since version 1.8.0 fixed code says such a step in words** for the Mathematician and
the Undergraduate (`prooflens/steps.py`): "With $a \le b$ at hand, it now suffices to
prove that …" where Lean's line stood. The reader learning Lean still gets the exact
line. What the parser cannot read stays in the sentence as Lean's text. On 23 long
proofs AI reviewers read 271 of these sentences: none was wrong, 42 were imprecise,
and 20 had some of Lean's text in them. Of 145 more, on 24 other proofs, none was
wrong either and 4 were imprecise (see [Long proofs](#long-proofs)).

### The proof in short

A reading that goes step by step does not say how the proof as a whole
goes. Two things above each proof do.

**A line counted from Lean's record**, with no model involved: "8 steps in 2
parts · 4 steps are found by an automatic tactic · names 1 lemma:
`le_or_gt`". Every proof has it.

**In short**: two to four sentences by the model on the route the proof
takes, for a proof of six steps or more (24 of the 49 proofs here; a shorter
proof's summary only said the proof twice). It is made the way the step
sentences are, and held to the same check. The model is shown the Exact
reading of the proof's top level and must cite, for each sentence, the lines
it is read off; it may leave steps out but may add nothing, name no method
the lines do not name, and must give cases as the line lists them. Each
sentence then goes to the fixed rules and to the reviewer, gets one rewrite
if it fails, and is **left out** if it fails again: there is no exact line
to put in the place of a summary. Where that happened the page says so
under the summary, since what is left can read oddly without it.

It was audited blind like everything else (`build/audit17/results.txt`), and
on those proofs it was wrong more often than the sentences about single steps:

| | Sentences kept | Dropped by the check | Wrong, per the auditors |
|---|---|---|---|
| First set and samples (15 proofs) | 95 | 33 | 3 |
| Second set (9 proofs) | 57 | 17 | 3 |
| All | 152 | 50 | 6 (3.9%) |

The six sit in 4 of the 24 proofs. A wrong formula in the
summary (the second case of `imo2001_q6` given with the first case's
divisor, for two readers; a premise of the last step of `imo1977_q6`
misquoted), cases named by the wrong thing (once), and an interpretation the
lines do not carry: `x` and `y` "monotone in opposite directions" where both
are antitone, for two readers, while the third reader's summary has it
right. The reviewer passed all six. The auditors' other common remark was
about summaries that stop early or lean on a sentence that was dropped.

A rule was tried for the first kind (a relation stated in a sentence must
stand in the lines with the same two sides) and not kept: it caught two of
the three, and would have rejected 26 of the 152 summary sentences and 226
of the 1,215 step sentences, nearly all of them correct
(`build/round17/dry_formula.py`).

**A second round on the same errors** (`build/round18/results.txt`). First,
were those sentences wrong? Five judges, each on their own, read the nine
sentences marked in the two audits of that round (six summary sentences and
three step sentences) mixed with nine unmarked ones, without being told
which was which. All five called six of the nine wrong, three of the five
called two more wrong, and none called the ninth wrong, only imprecise. The
nine unmarked ones were passed by all five. So the audits find what is
there, and about a third of what they mark is a matter of how strictly one
reads.

Then the causes: the meaning of words such as `Monovary` is now given to the
model with the lines, and fixed rules turn down the divisor of one case
stated in the other, "opposite directions" for `Monovary`, and "it suffices
to prove B, which follows". All summaries were written anew under them and
audited, and the old ones were read again under the same instructions, which
this time asked for doubtful cases as well:

| Summary sentences | Kept | Marked wrong | of these, beyond doubt |
|---|---|---|---|
| Before | 152 | 12 (8%) | 5 (3%) |
| After | 144 | 13 (9%) | 6 (4%) |

**No better.** The errors the rules were written for went, all but one that
slipped past inside a quotation of Lean code. One that no rule covers
(`f n' < f (n'+1)` where the step has `f n' < n'+1`) came back word for
word. And new ones took the place of the rest: a reason given for the step
after the one it belongs to, a hypothesis said to be "established". Three
more rules were added after that audit (a
fact quoted as Lean code under its name must be that fact; a one-way step is
not an equivalence; a summary may not "begin by showing" the theorem
itself). Among all saved sentences each objects only to marked ones, but
what they change was only audited in the round that follows.

**A third round, on proofs not seen before, and a check that was not kept**
(`build/round19/results.txt`). The figures above are for proofs the rules
had been fitted to. This time 40 proofs that no auditor had read were drawn
by a fixed seed, and what would count as success was written down first. The
summaries were written twice, by the program as it was and with a new check:
code, no model, that looks up every formula of a sentence in the proof's
record, turns down reasons that are only words ("by a property of sums"),
and compares what is said to be given or proved with what is. Seven auditors
read all 235 different sentences without being told that there were two
versions:

| 40 unseen proofs, three readers | As it is | With the new check |
|---|---|---|
| Summary sentences kept | 230 | 178 |
| Marked wrong | 23 (10%) | 12 (7%) |
| of these, beyond doubt | 19 (8%) | 11 (6%) |
| Correct sentences | 207 | 166 |
| Summaries with fewer than two sentences | 35 of 120 | 62 of 120 |

The new check removed 12 of the 23 wrong sentences and let one new one in,
which is more than luck (p = 0.002). But it cost 45 correct ones (four new
correct ones came in their place), where at most a tenth had been allowed,
and left more than half of the summaries with one sentence or none. So it
**was not kept**. On the proofs it was tuned on it had turned down 5 correct
sentences in 209; on new ones it met notation it could not match to Lean's
(`e^x`, `x ∈ R`, an image `f''(s)`) and turned down correct sentences for
that. Asking the local model instead, pointedly or for a yes or no with its
own certainty, did not work either: it could not tell the known wrong
sentences from correct ones well enough to be of use.

The first column is the figure to go by: **one summary sentence in 10 marked
wrong** on a proof the program has not met, nearly all of them beyond doubt,
in 15 of the 40 proofs. That is more than the earlier audits found on the
proofs the rules were made with. Common kinds: a formula of the wrong thing
(`C(n, n/2)` for `C(2n, n)`, a set where its size is meant), a goal still to
be proved told as a rewriting that was done, and a reason credited to the
wrong step.

So the summary is shown closed, under the heading "In short · the model's
summary of the whole proof; it can be wrong, so check it against the steps
below", and opens with a click; the page's note on what to trust gives the figure. Read it to
find your way into a long proof, and check it against the steps before
relying on it. Writing it costs about 20 seconds per proof and reader with
the local model. It is saved under its own hash, so adding it did not cause
any reading to be written again.

**A fourth round: Claude as the writer of the summaries alone**
(`build/round21/results.txt`). The same 40 unseen proofs, the same program
and instructions, with `claude-opus-5-5` writing and checking the summaries in place
of the local model. What would count as better was written down before it
wrote anything. A spending limit of $8 was reached after 37 of the 40
proofs, taken in an order drawn beforehand. Eight auditors read the
sentences of both writers mixed together, without being told that there were
two:

| 37 unseen proofs, three readers | Local model | Claude |
|---|---|---|
| Summary sentences kept | 213 | 392 |
| Marked wrong | 15 (7%) | 0 |
| Marked imprecise | 48 (23%) | 31 (8%) |
| Dropped by the program's check | 86 | 0 |
| Summaries with fewer than two sentences | 33 of 111 | none |
| Cost of a summary | free | 7 cents on average, 28 at most |

That is far more than luck (p = 0.0002), so Claude is offered for the
summaries, as a choice. The local model stays the default: it is free and
nothing leaves the computer. Two cautions. It is one run, and the auditors
are Claude models too, which may overlook what the writer overlooked. And
the audits differ: these auditors marked 7% of the local model's sentences
wrong where the round before marked 10% of nearly the same ones, so the
page keeps the higher figure.

In the app, choose **Summaries: Claude** in the toolbar; on the command
line, `--summaries claude`. The steps are still explained by the local
model. A summary already saved is not replaced because the option is on
(**Write again**, or `--force`, does that), and one that Claude wrote is
kept when the option is turned off or the local model is changed. If Claude
cannot be reached, the steps are written all the same and the page says why
the summary is missing.

Two things keep the bill from surprising you:

- **It asks before a batch.** Whenever more than one summary would be paid
  for (opening a file, "Explain all", "Explain again", another reader, all
  three readers), the app says how many and roughly what they cost, and you
  choose: Claude, the local model, or no summaries this time. Until then
  none is paid for, and the steps are written meanwhile. The question comes
  again when the file is opened again. It does not ask about a single
  summary, nor about one proof you ask for by itself (with all three readings
  switched on, that is three summaries).
- **A spending limit**, $1 unless you change it in the toolbar, for all that
  is spent from starting the app to closing it. The most a request can cost
  is set aside before it is sent, and a summary is begun only if the dearest
  one seen so far (28 cents) would still fit, so summaries stop somewhat
  below the limit. The steps go on, and the page says which summaries are
  missing for it. On the command line it is `--spending-limit 2.50` (or
  `none`), for one run. The limit goes by list prices; what Anthropic bills
  is on your account's page there.

The page and the exported documents name who wrote a
summary.

## Where ProofLens stands

Other programs that put Lean proofs into words, as their own pages and
papers describe them (looked up in December 2026; none of them was run here):

| Program | What it reads | Who writes the text | How the text is checked | Published figures |
|---|---|---|---|---|
| Miller and Massot's informalizer (talks, 2023 to 2025) | Lean's elaborated proof, proof terms included | fixed rules, no model | by construction | none; the program is not public |
| Hattori, Matsuzaki and Fujiwara (INLG 2025) | each tactic with the goals before and after | templates per tactic, then GPT-4.1-mini | not checked by the program | 1,242 steps of 38 proofs scored by one rater, an author, not blind: 89% correct, 5% misinformation; 53% correct without the templates |
| `lean-explain` (2026) | the goal before each tactic | any hosted or local model | each step must cite source lines; leaked Lean names cause one repair; optional review pass | a model as judge, on 15 statements |
| `lean_proof_explainer` (2026) | goals before and after | a model | a second model rebuilds the proof from the explanation and Lean compiles that | none yet |
| LeanExplain (VS Code, 2026) | the proof state in the editor | a hosted model | not checked | none |
| Herald, FormL4, TheoremLlama (2024, 2025) | Mathlib proofs, to make training data | a model | FormL4: 60 samples checked by hand, 72% right | as stated |
| Informath (2026) | Lean, Agda and Rocq through Dedukti | grammars, no model | by construction | statements and definitions; proofs not yet |
| **ProofLens** | every tactic with all goals before and after, the lemmas used, and what Lean elaborated where the notation hides it | fixed rules for the Exact reading; a local model restates it for three readers | every sentence against the exact lines it cites, by fixed rules and by a second model pass; a sentence that fails twice gives way to what fixed code says of the step | on 54 new proofs, 7% of the sentences the model still writes were wrong, 5% after the careful check; on 23 long ones, with the checks of version 1.8.0, 4%; of those fixed code writes about the goals, 1 of 92 on 30 new proofs and 0 of 320 on the long ones (see "How often a sentence is wrong") |

What ProofLens does that none of these describes: it keeps a complete
reading that no model wrote, has the model restate that reading rather than
explain the proof, checks each sentence against the very lines it claims to
restate, and puts what fixed code says of the step in place of a sentence that
does not pass.
The nearest is `lean-explain`, which checks that each step cites source
lines and repairs leaked identifiers. None of the others says it runs on
Windows; ProofLens is a Windows program with an installer, and by default
nothing leaves the computer.

What the others do that ProofLens does not: Miller and Massot's informalizer
works from proof terms as well as tactics and writes fluent prose with no
model at all, where ProofLens has no steps for a proof written as a term and
its model-free reading is stiff; Hattori and others summarize long
proofs recursively and compare the result with a textbook's key points;
`lean_proof_explainer` tests an explanation by rebuilding the proof from it,
a check of completeness that ProofLens has no equivalent of; Informath
writes in four languages.

On figures: there is no shared benchmark for the faithfulness of proofs put
into words, so the numbers in the table are not comparable with one another
or with ProofLens's. The closest in kind to the audits here is Hattori's
step scoring. The audits here are stricter in one way (the auditor does not
know what the program is or how the text was made, and reads every sentence
against Lean's raw goals) and weaker in another: the auditors are AI models,
not people, they do not always agree with one another, and nobody outside
this project has repeated them.

### What the pipeline adds to the model

The question a table of other programs cannot answer is what ProofLens adds
to its own model. So the same local model (`gemma4:12b`) was given the same
thirteen proofs (the second set, of proofs ProofLens was not tuned for), with
the Lean source alone and the instruction to explain the proof faithfully,
step by step, for the mathematician: no record of the goals, no exact
reading to restate, no checks (`build/round17/baseline.py`). Its 120
sentences and the 118 of ProofLens's own mathematician reading of those
proofs were then audited the same day, by the same kind of auditor under the
same instructions, against Lean's raw goals. The auditors were not told
which text came from where.

| | Sentences | Wrong | |
|---|---|---|---|
| The model on the Lean source alone | 120 | 35 | 29% |
| ProofLens, same model | 118 | 3 | 2.5% |

Nine of the baseline's 35 are in one proof and are not the model's
mathematics: it wrote LaTeX with single backslashes inside JSON, and the
constrained output then turned `\in` into `\notin`, `\le` into `\neq` and
`\sum` into `\bigcup` throughout. Leaving that proof out of both columns:
26 wrong in 105 against 2 in 108. (ProofLens's writer worked under the same
constraint then, and the fixed rules and the reviewer read what came out. It
has since been cured at the source: the grammar the local model writes under
no longer allows a lone backslash.)

The rest is what one would fear from a model explaining a proof it has only
read: for `imo1977_q6` a passage of nine sentences that keeps restarting
the argument, denies the inequality the proof rests on and argues
from an invented one; for `Nat.xgcdAux_P` a wrong definition of the property
being proved, a wrong recursion and algebra that is in no step ("essentially
unrelated to the actual proof", as the auditor put it); a `≤` link told as
strict where equality can hold; the reason "because `d ≤ a`" given for a
step that needs `d ≤ b`. Eight of the thirteen baseline explanations have a
wrong sentence, and five have three or more; of ProofLens's thirteen, three
have one each.

What this costs: ProofLens shows 49 of those proofs' steps as Lean's exact
line, where no sentence passed, and the baseline shows prose everywhere; and
the baseline takes seconds per proof where ProofLens takes a minute or more.
These thirteen proofs were chosen by subject; on a random sample of new ones
ProofLens, before version 1.3.0, was wrong in 10% of its sentences (see [How often a sentence is
wrong](#how-often-a-sentence-is-wrong)), and the model alone was not run there.
What the comparison is not: thirteen proofs, one reader, one run of a model
whose output varies, audited by AI models. Two of ProofLens's three wrong
sentences here had passed the audit of the round before, and both auditors
said they could be read as merely loose; the audits do not agree with one
another to better than that. The difference between the two columns is far
larger than that disagreement.

## Setup

**The desktop app.** Run `ProofLens-Setup.exe`. It installs ProofLens for you
alone, in `%LOCALAPPDATA%\Programs\ProofLens`, with a Start-menu shortcut (and
one on the desktop if you leave the box ticked); it needs no administrator
rights, and ProofLens can be removed again under Settings, Apps, Installed
apps. Removing it keeps the readings it saved. If you would rather not run an
installer, `ProofLens-win64.zip` is the same program as a folder: unpack it
anywhere and start `ProofLens.exe`. Both files are made by
`packaging\build.ps1` and land in `dist\`; those of published versions are on
the [releases page](https://github.com/chromechris/ProofLens/releases). They are not signed, so
Windows may ask before it runs one that a browser has downloaded.

**Updates.** From version 1.6.0 on, ProofLens looks for a newer version as it opens. If
there is one, a line at the top says so: **Update now** downloads it, closes
ProofLens, replaces it and opens it again; **What is new** shows its page on
GitHub; **Not now** puts it off until the next start. Nothing is downloaded or
installed unless you ask. What ProofLens saved, its settings and your shortcuts stay as
they are.

- Looking is one request to GitHub for the latest release of this repository.
  It carries nothing about you, your computer or your files, though GitHub sees your
  internet address, as with any page. Untick **Check when ProofLens opens** on the first
  screen to switch it off; **Check for updates** beside it looks at once.
  Without the internet nothing is said, and everything else works.
- The setup program is run only if it comes from this repository's releases and
  is, to the byte, the file whose SHA-256 GitHub gives for it. That guards
  against a damaged or exchanged download, and not against someone who has got hold of the
  GitHub account itself.
- If the update fails, the version you had is still there. If another
  ProofLens window is open, the update waits until you close it.
- An unpacked `ProofLens-win64.zip` updates itself in its folder. Run from
  source, ProofLens does not look: use git.
- Versions before 1.6.0 do not look for updates. Install 1.6.0 over them once,
  by hand.

You can also run a newer `ProofLens-Setup.exe` yourself. It looks for the ProofLens that is
installed, by its entry under Installed apps and in the usual folder, and says
what it found before it does anything:

| Installed is | The window offers |
|---|---|
| an older version | **Update**: the old one is uninstalled and the new one put where it was |
| the same version | **Reinstall** or **Uninstall** |
| a newer version | **Replace with** the older one, if you want that |

**Close** changes nothing. What ProofLens saved and its settings are kept in
every case, and so are files of yours in its folder. The new copy is unpacked
and checked before the old one goes, so a failure on the way leaves the old one
working. If the computer goes down in the instant between the two, running the
setup program again puts it right. ProofLens has to be closed meanwhile; the
window says so if it is open. `--quiet` does the same without a window and
refuses to replace a newer version. The version number is in
`prooflens/__init__.py` and nowhere else; the app's first screen shows it.

The first screen lists, under **On this computer**, what ProofLens needs and
whether it is there, with a button for whatever is missing:

| Needed | If it is missing |
|---|---|
| Lean | **Install Lean** downloads Lean's own installer (`elan`, from `elan.lean-lang.org`) and runs it for your user account. About a minute. |
| Ollama, which runs the model | **Get Ollama** opens its download page: Ollama has its own installer, with terms of its own to accept, so that step is yours. If Ollama is installed and only not running, **Start Ollama** starts it, and it closes with ProofLens. |
| The model (`gemma4:12b`, about 8 GB) | **Download the model** fetches it through Ollama and shows how far it is; it can be stopped and taken up again. |
| Mathlib (optional, several GB) | **Download Mathlib**, needed only for files that import it. |

The Exact reading needs Lean alone, so ProofLens is of use before the model
has arrived.

**The command line** needs the same two things, installed by hand from
PowerShell:

1. Lean (the `elan` version manager):

   ```powershell
   curl.exe -sSfL -o "$env:TEMP\elan-init.ps1" https://elan.lean-lang.org/elan-init.ps1; powershell -ExecutionPolicy Bypass -Command "& '$env:TEMP\elan-init.ps1' -NoPrompt 1"
   ```

2. [Ollama](https://ollama.com), and the model (about 8 GB):

   ```powershell
   ollama pull gemma4:12b
   ```

## Mathlib and Lake projects

ProofLens decides how to check a file from where it lives and what it imports:

| The file… | is checked with… |
|---|---|
| sits inside a Lake project (a folder with a `lakefile`) | that project's own Lean version, packages and options, as Lake reports them for the file. Build the project first (`lake exe cache get` if it uses Mathlib, then `lake build`). |
| is a loose file that imports Mathlib | a copy of Mathlib that ProofLens downloads once. |
| is a loose file using only core Lean | nothing extra. |

The Mathlib download is several gigabytes. The app offers it the first time a
file needs it; from the command line run `python -m prooflens setup-mathlib`.
It goes into `%LOCALAPPDATA%\ProofLens\mathlib` unless you set
`PROOFLENS_MATHLIB_DIR`, or `"mathlibDir"` in
`%LOCALAPPDATA%\ProofLens\settings.json`.

The downloaded Mathlib is release `v4.36.0`, the one built for Lean 4.36.
A project on another Lean version gets its own build of ProofLens's extractor
for that version; versions far from 4.36 may fail to build it. It was tried
with Lean 4.37.1, on small files, and with no other.

For a file in a project, ProofLens asks Lake what the file is to be checked
with (`lake setup-file`, the same question an editor asks) and checks it that
way, so a proof is accepted or rejected as the project's own build would:

- The project's options apply. A project that sets `autoImplicit = false`
  rejects `theorem t (xs : List α) …`, and so does ProofLens; goals are printed
  the way the project prints them (`fun x ↦ …` under `pp.unicode.fun`).
- ProofLens builds nothing. If a module the file imports is not built, or its
  source has changed since it was built, ProofLens stops and says which and
  what to run, instead of reading the file against a stale module. (A project
  can take hours to build; that is left to you to start.)
- If an import cannot be loaded at all, ProofLens says so and stops. Lean
  would otherwise go on in an empty environment and report errors that only
  follow from the missing import.
- A file lying in the project's folder without belonging to one of its
  libraries is checked with the project's packages and options too.

Tried on three projects, all on Lean 4.36: Batteries, as written by its
authors and copied out to stand alone (two files, 345 proofs, no errors); a
file of Mathlib's Archive read where it lies inside a project that depends on
Mathlib; and a small project made for the purpose, with one module importing
another, in the states built, not built, changed since built, importing a
module that does not exist, and breaking a project option.

## The desktop app

ProofLens is a normal Windows program: open a `.lean`
file, or paste Lean code, and read the result. Lean's own steps and goals
appear within seconds, and the explanations then arrive part by part, in the
page as it stands: what you have open stays open.

- **Open Lean file…** picks a file; recent files are listed on the start screen.
  `ProofLens.exe path\to\File.lean` opens one directly.
- **Paste Lean code…** takes theorems with their proofs straight from the
  clipboard, with no file to make first. Code that has no `import` line can
  be given `import Mathlib` with one tick.
- **Mathematician / Learning Lean / Undergraduate / Exact** at the top right
  switch the reading. Exact is ready as soon as Lean has checked the file.
- **The reading you are looking at is the one that gets written.** With the
  default local model one reading of one proof takes about 50 seconds, and
  all three take three times that, so the app writes the reading in view
  and leaves the other two until you look at them: switch to one and it is
  written then, for the same proofs. **Write: all three readings** goes on
  to the other two unasked, the reading in view still first.
- **A file with more than eight proofs is not explained whole unasked.**
  Its Exact reading is there at once, the list at the top of the page jumps
  to any proof, and **Explain this proof** on a proof has it explained
  next. **Explain all** does what it says, and tells you first how long the
  model will need. A file opened again starts from the proofs you chose
  before.
- The bar under the toolbar says which proof and reading is being written,
  how many parts are left and roughly how long they will take. **Stop**
  keeps every part written so far; **Continue** goes on from there. It
  answers at once, also while Lean is still checking the file. To open
  another file while one is being written, press **Stop** first. Before the
  first sentence the model has to be loaded into memory, which the bar says:
  about three minutes the first time after the computer starts (measured
  once, with a graphics card busy with other work), seconds after that.
- **Lean is asked once.** With Mathlib most of the first wait is Lean
  loading the library (about 35 seconds for a five-line file). The result is
  kept, so opening a file that has not changed takes a second or two. It is
  checked anew when the file, the Lean version, Mathlib or ProofLens's
  extractor changes, on **Explain again**, and always for a file inside a
  Lake project, where another file may have changed.
- **Mathlib is loaded before you need it.** If Mathlib is there, the app has a
  Lean load it in the background as soon as it opens, and again after every
  check, so that the next file is checked at once. It loads what the last
  file imported; Lean itself compares that with the new file's header, and
  if they differ, if one of Mathlib's compiled files has changed since, or anything else is not as expected, the file is checked
  in the ordinary way. A three-line Mathlib proof is then checked in 1.5
  seconds instead of 33 to 42; a file opened in the first 40 seconds or so
  still waits for the loading (measured on December 23, 2026, on one
  computer, twice each, with other programs at work). Each such Lean reads one file and ends. While it waits
  it holds about 400 MB (Mathlib's own files, which Windows may take back at
  any time, not counted) and has 8 GB set aside on paper, so it is only
  begun with 6 GB of memory free and 18 GB still to be promised, and let go
  when memory runs short, after half an hour without a file, and when the
  window closes. The records of 24 files, among them 18 from Mathlib and its
  Archive and four with errors, gaps or a header that cannot be loaded, were
  compared with those of the version before: the same to the last byte.
- Every part of a proof stands on the page, one below the other. Only the
  raw tactics with their goals fold away, under **Lean steps**.
- **The headings in a proof name its proof principles**: "Proof by cases",
  "Case 1 of 2: …", "Uniqueness proof". A click on one marks every step it
  stands for, in the source and in the list of steps; the pointer resting on
  one says what the principle is (see
  [The proof principles](#the-proof-principles)). They come from the check by
  Lean, so a file read by an earlier version is checked once more.
- Under each proof's statement a line says how large the proof is, counted
  from Lean's record with no model involved: how many steps, in how many
  parts, how many of them automatic searches, and which lemmas it names. A
  proof of six steps or more also gets **In short**, two to four sentences on
  how the whole argument goes. It is closed until you click it, because it
  can be wrong and has no exact line behind it (see
  [The proof in short](#the-proof-in-short)).
- **Careful check…** on a proof has the model reason at length about every
  sentence it wrote in the reading in view, one at a time, against what Lean recorded.
  A sentence it finds wrong gives way to what Lean recorded. It is off until
  you ask for it, and it says first how long it will take: about half a
  minute a sentence. **Cancel** keeps what has been checked, and asking again
  goes on from there. On new proofs it took the wrong ones among these sentences
  from 6.8% to 4.8%, and turned down 3% of the correct ones, so it makes a reading
  better and not certain (see
  [How often a sentence is wrong](#how-often-a-sentence-is-wrong)).
- **Show exact lines** puts under every sentence the lines of the Exact
  reading it restates. **Copy this reading** copies one reading of one proof
  as text, formulas in `$…$`, to paste into notes or a document.
- **Export…** saves the reading in view, for every proof of the file that
  has it, as one document: a PDF, a web page (one file, formulas typeset),
  LaTeX or Markdown. The document says how it was made and by which model,
  marks every line that is Lean's record standing in for a sentence that did
  not pass its check, and ends each proof with its Lean source. The Exact
  reading can be exported as well, and needs no model.
- **Model** lists the models Ollama has downloaded. Choosing another does
  not rewrite what is saved; **Explain again** (for the whole file) and
  **Write again** (on one proof) do, for the reading in view.
- If Lean, Ollama or the model is missing, the app says so, on the first
  screen and above an open page, with the button that puts it in place
  (see [Setup](#setup)). Once **Start Ollama** or **Download the model** is
  done, the open file's explanations are begun by themselves.
- An `example` has no name in Lean, so it is listed by its line
  ("example, line 12").
- A file that imports other files of its own project can only be checked
  inside that project's folder. Elsewhere the app says so, and which import
  it is.

The app does not carry Lean, Ollama or the model inside it: they are large,
they have their own installers and updates, and the app fetches or points to
each. Its own Lean extractor comes compiled for Lean 4.36, and is compiled on
your computer for any other version, or if the one it came with does not run.
It keeps its settings, saved explanations and the extractor
in `%LOCALAPPDATA%\ProofLens`. Your proofs do not leave the machine: the app
works with Lean and Ollama on this computer, and works offline. As it opens it
asks GitHub whether there is a newer version, which can be switched off (see
[Setup](#setup)); and what is missing is downloaded when you ask for it. The one
exception is yours to make: with **Summaries: Claude** the proofs whose
summaries are written go to Anthropic (see [The Claude API](#the-claude-api)).

A PDF is printed by Edge or Chrome, whichever is installed, without opening
a window; on a computer with neither, export the web page and print that.
The LaTeX file is written for pdfLaTeX with `amsmath`, `amssymb` and `alltt`.

To rebuild the app, its zip and the installer after changing the code:

```powershell
.\packaging\build.ps1
```

This writes `dist\ProofLens\` (the app as a folder; move or copy it as one
piece), `dist\ProofLens-win64.zip` (the same, zipped) and
`dist\ProofLens-Setup.exe` (the installer, which carries the zip). The
installer is `packaging\setup_app.py`: a small program of our own, so that
building it needs nothing beyond what builds the app.

To publish that build as a release, which is what every ProofLens looks for: raise the
version in `prooflens/__init__.py`, build, commit and push, write what is new
into a file, and run

```powershell
.venv\Scripts\python packaging\release.py notes.md --publish
```

Without `--publish` it only looks. It refuses a version that is not newer than
the published one, code that is not on GitHub, a build older than the code, and a setup
program that installs another version than it should. It needs GitHub's `gh`, signed in.

To run the app from source instead: `.venv\Scripts\python -m prooflens.app`.

### When something is interrupted

ProofLens may be closed or ended, or the computer may go down, at any moment:

- What it saves is written beside the old file first and then put in its place,
  so a file is either as it was or whole. If a file of explanations is damaged
  all the same, it is kept under another name, the window says so, and the
  explanations are written again.
- If the preparation of its Lean reader was cut short, or a loss of power left
  the reader damaged, it is cleared away and prepared again when a file is
  opened. Lean and the browser that prints PDFs end together with ProofLens.
- So does Ollama if ProofLens started it, with the last ProofLens window. An
  Ollama that was running already is left running, since other programs may
  use it; closing ProofLens takes the model out of its memory.
- An older explanation, summary or exported document stays until its
  replacement is finished.
- A file can be open in one ProofLens window at a time; a second window says
  where it is open. Different files can be open side by side.
- A file that is saved while Lean reads it is read again, so that Lean's record
  never stands beside another text. If the open file changes or disappears
  later, the window says so and offers to open it again.

## The command line

```powershell
python -m prooflens run examples/Basics.lean
```

This writes `build/Basics.html`, a single file you can send to someone (it
loads its maths renderer from the internet). A file inside a Lake project is
named after the project and its place in it (`build/demo.Demo.Basic.html`),
so that the many files called `Basic.lean` do not share an output. Other
commands:

| Command | Does |
|---|---|
| `run FILE --no-explain` | Lean's trace and the page with the Exact reading only, no model |
| `extract FILE` | only run Lean and save the trace |
| `show FILE` | print each sub-proof exactly as the model is shown it |
| `explain FILE` | only write explanations (`--force` to redo unchanged proofs, `--only NAME` for one theorem; the end of its name is enough where no other ends so) |
| `render FILE` | only rebuild the page |
| `export FILE --as pdf` | save one reading as a document: `pdf`, `html`, `tex` or `md`. `--reader` picks the reading (`exact` needs no model), `-o` the file |

`--reader mathematician`, `--reader lean_learner` or `--reader undergraduate`
(with `run` or `explain`) writes only that reading, in a third of the time;
it can be given more than once, and a later run adds the readings a page
does not have yet without writing the others again.

Explanations are cached per theorem and per reader, and saved after every
part, so re-running only writes what is missing or whose trace, model or
prompts changed.

### Choosing the model

| Option | Meaning |
|---|---|
| `--model NAME` | another Ollama model, e.g. `--model gpt-oss:20b` |
| `--think` | experimental: let the local model reason before answering. With `gemma4:12b` it took minutes per proof and failed ("the answer was cut off") on a Mathlib sample |
| `--backend claude` | have the Claude API write and check the sentences, in place of the local model |
| `--checker claude` | keep the local model as the writer and have the Claude API check each sentence against its lines. `--checker claude:claude-sonnet-5-5` names the model |
| `--summaries claude` | keep the local model for the steps and have the Claude API write and check the summaries ("In short") of longer proofs: about 7 cents each. See [The proof in short](#the-proof-in-short) |
| `--spending-limit 2.50` | the most one run may spend on Claude, in dollars, all of its uses together. $1 by default for `--summaries`; no limit by default for `--backend` and `--checker`; `none` for no limit |

The environment variables `PROOFLENS_BACKEND`, `PROOFLENS_MODEL`,
`PROOFLENS_CHECKER`, `PROOFLENS_SUMMARIES` and `PROOFLENS_SPENDING_LIMIT` set
the defaults. `PROOFLENS_NUM_GPU=0` keeps a local model
on the processor, for when the graphics card is busy; it is many times slower.

#### The Claude API

It has been run on all 36 proofs measured here, as writer and checker; the
result is under "Tried on real proofs". Its tests use a stand-in for the API.

- Install the package (`pip install anthropic`) and set `ANTHROPIC_API_KEY` to
  your key, in the environment and not in any file of the project. Without a
  key ProofLens says so before it sends anything.
- It is paid per use. The command line prints what a run used when it ends,
  also when it stopped half-way: requests, tokens, and for the models whose
  list price it knows an approximate cost.
- The default model is `claude-opus-5-5`; `--model` names another. The model
  thinks before it answers; `PROOFLENS_CLAUDE_EFFORT` (`low`, `medium`,
  `high`, ...) sets how much, with `high` the default. Most of the cost is
  that thinking.
- Measured: `--backend claude` with `claude-opus-5-5` on the 36 proofs took
  1,422 requests and about $13.60 at list prices ($0.19 for one short proof
  run on its own). That is well under the
  estimate made before it was tried ($29 to $91). `--checker claude` and
  `claude-sonnet-5-5` have not been run; by the same proportion the earlier
  estimates for them ($12 to $36, and half that with Sonnet) are probably
  too high as well.
- What repeats from request to request (the instructions, then the part of the
  proof) is sent first and marked for caching, which the API bills at a
  fraction of the price.
- In the desktop app only the summaries can be written by Claude, and only
  if you choose it there; it reads the key from the same environment variable
  (set it, then start the app again) and shows what was spent since it was
  started. The app brings the package with it.
- What is sent: for each summary, the proof's statement, Lean steps and
  goals, as the Exact reading has them, and the sentences to be checked.
- `tools/realworld.py` takes the same environment variables. Set
  `PROOFLENS_RUN_TAG` (say to `opus`) with them and the readings go to files
  of their own (`<name>.opus.explanations.json`, `audit-opus/`), so that the
  local model's readings are kept for comparison.

## Tests

```powershell
.venv\Scripts\python -m pytest tests
```

They run without Lean or a model: the tree builder is checked against saved
real traces (the two sample files, one proof from Mathlib's Archive, and
`tests/fixtures/Patterns.lean`, forty small proofs with the steps that
were read wrongly or loosely on the later sets of proofs,
`tests/fixtures/Names.lean`, fifteen more about names, and
`tests/fixtures/Principles.lean`, 290 small proofs with the headings each is to
get, among them many that look like a principle and are not one) and
a few small proofs written out by hand (`tests/handmade.py`), and
the fixed words for what is given and to be proved, those for the steps and the titles, the parser for Lean's
formulas and the comparison of a sentence's formulas with them (`tests/test_openings.py`, `tests/test_steps.py`,
`tests/test_titles.py`, `tests/test_formula.py`, `tests/test_matching.py`), the audit rules, the overview, the app's job runner and its local server
against scripted stand-ins, the careful check with its Cancel among them; the exported documents, the model download
(against a stand-in for Ollama) and the installer (into temporary folders,
with a made-up program, in `tests/test_setup.py`) are checked as well, and so are
updates (against a stand-in for GitHub, in `tests/test_updates.py`). One test prints a PDF with the
browser and is skipped where neither Edge nor Chrome is installed. The Claude backend is tested against a stand-in for the API, so no
key is needed; four of those tests are skipped where the `anthropic` package
is not installed.

`python tools/realworld.py` runs the model-free stages over eighteen files
from Mathlib and its Archive (it needs the downloaded Mathlib) and reports
what Lean, the tree builder and the Exact reading make of them. With
`--fresh` it does the same for the second set of thirteen files (and with
`--fresh2` for the third, of twenty; `--sample`, `--cover` and `--sample2`
write the audit bundles for the two random samples and for one proof per
kind of step), kept apart
in `build/fresh/`.

## Limits

- About one model-written sentence in thirteen was wrong on proofs ProofLens had
  not been tuned on, about one in nineteen after the careful check; on long
  proofs, with the checks of version 1.8.0, about one in 26. Of the
  sentences that fixed code writes about what is given and to be proved, 22 of 505
  were wrong on long proofs, and after repairs 0 of 320 on others; 59 of those 320
  still had some of Lean's text in them for a mathematician or an undergraduate
  (see [How often a sentence is wrong](#how-often-a-sentence-is-wrong)). The page
  and every exported document say that a sentence can be wrong.
- A loose file is checked with Lean's default options. Only a file inside a
  Lake project gets that project's options; a loose file that imports Mathlib
  does not get the options Mathlib sets for its own files.
- Proofs written as a single term (no tactics) are listed but have no steps,
  and so no headings.
- With Lean versions older than the one ProofLens was built for, asking what
  imported lemmas rest on can be slow; it is given up after ten seconds, and
  a gap inside an imported file may then go unmentioned.
- A proof written as a term with tactic blocks inside it (`fun x => by …`,
  `⟨by simp, by omega⟩`, a term-mode `calc`) is shown block by block, each
  with its own goal, and marked as not being the whole argument: Lean records
  no goals for the term that combines the blocks. About a quarter of the real
  Mathlib proofs tried are of this kind.
- Lean prints less than it knows. Where both sides of a claim are printed alike, a remark
  says that they differ in something hidden; where a known fact and the claim are,
  nothing says so. Nor can ProofLens tell that an order is reversed: `⊥`, the least
  element, is then what one would call the greatest (as in Mathlib's correspondence
  between the fields of a Galois extension and the subgroups).
- In a `calc` chain, only the links justified by tactics (`:= by …`) have goals
  recorded. For those the Exact reading states the relation the link proves
  (a link written `_ ↔ t = 0` does not say what stands on its left); a link
  justified by a bare lemma name is shown as the author wrote it.
- Automation (`simp`, `omega`, ...) is described by what it proved, not how:
  Lean does not record its internal reasoning in a readable form.
- The headings name the principles in the table [above](#the-proof-principles),
  and no others: a density argument, a diagonal argument or an infinite descent
  is called by the form it has in Lean (direct, by contradiction, by
  induction). An argument inside a term, such as
  `exact ⟨fun h => …, fun h => …⟩`, has no headings of its own; the step it
  stands in is named, or it is said that the step argues by contradiction, by
  cases or by induction inside its term.
- The app's own window has been driven through whole sessions, by an AI
  model on one computer: the first screen, Start Ollama, a file opened
  through the dialog, code pasted, Stop while Lean checks and while the
  model writes, the careful check started, cancelled and taken up again, all
  the readings, a sentence clicked, the four kinds of
  document saved through the dialog, the window closed and opened again. It
  was also taken from an empty settings folder through ten files it had not
  met (a one-line proof, a long one, one with an error, one with `sorry`, one
  whose import is missing, an empty one, one with 122 theorems and others),
  which is where several of the messages above come from. The
  layout was looked at at 100%, 150% and 200%. No person who had not seen it
  before has been watched using it.
- Windows only. The installer's real window was gone through, by keystrokes
  sent to it, in a folder set aside for that, with shortcuts and an entry of
  its own there: nothing installed, an older, the same and a newer version, a
  copy in another folder, two copies, and ProofLens open. It was also ended 26
  times midway through a replacement, and a whole ProofLens was there each
  time. Not tried: the Start menu itself, and removing ProofLens from
  Settings, Apps; the script that this starts was run by itself. The installer
  is not signed, so Windows will ask before running it.
- **Install Lean** in the app was tried against a folder set aside for it
  (Lean's installer ran in 12 seconds and the tools were there afterwards),
  not on a computer that had no Lean. **Start Ollama** was tried on this
  computer; **Get Ollama** only opens a web page.
- The exported LaTeX has not been compiled: no TeX is installed where
  ProofLens was developed. That of 702 recorded files (the Exact reading, the
  titles, and what is given and to be proved) was
  checked for what can be checked by reading it (braces and environments
  balance, every `$` has its partner, every command is one of LaTeX's or of the
  packages that the document loads, no symbol of Lean's is left outside
  the table that typesets it). A symbol the table does not know is printed
  as its code point in angle brackets, never dropped.
- The model writes in English only.

## License

Copyright 2026 Chris Avila. ProofLens is released under the Apache License,
Version 2.0; the full text is in [LICENSE](LICENSE). It comes without any
warranty.

In the source, two parts were made by others and keep their own notices:

- [KaTeX](https://katex.org), in `prooflens/vendor/katex`, which draws the
  formulas: MIT License, text in
  [its folder](prooflens/vendor/katex/LICENSE).
- `tests/fixtures/Imo1964Q1.lean`, by Kevin Buzzard, from
  [Mathlib](https://github.com/leanprover-community/mathlib4): Apache License,
  Version 2.0.

The packaged app also contains Python, Lean's runtime and the libraries it uses. Their
license texts are in its folder, under `_internal\licenses`.
