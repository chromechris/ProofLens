# ProofLens

Turns a Lean 4 proof into explanations a person can read, for three readers:

- **Mathematician**: paper-style prose, no Lean vocabulary.
- **Learning Lean**: what each tactic does to the goal and why.
- **Undergraduate**: small steps, techniques explained.

A fourth reading, **Exact**, involves no model at all: it reads the proof out
step by step from Lean's goals by fixed rules. It is stiff, but it is the one
to trust when the other three disagree with it.

It works one way only: Lean to natural language. By default everything runs on
this machine: Lean checks the proof and a local model (through Ollama) writes
the prose. No account or API key is needed, and the Exact reading needs no
model either.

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
   relation Lean elaborated it to, with the `_` filled in. This trace is
   Lean's own output.
2. **Structure** (`prooflens/model.py`). The trace is arranged into proofs,
   sub-proofs (multi-step cases, `have` blocks and the like) and steps. For
   every step an "effect" is computed from Lean's goals by fixed rules, with no
   model involved: which facts it added, how the claim changed, whether it
   finished the goal, and whether it worked backwards ("it now suffices to
   prove…"). Put in order, these effects are the Exact reading of a sub-proof
   (next section): one line per step, with no model involved.
3. **Restate** (`prooflens/explain.py`). The model does not explain the proof
   from Lean's trace. It is given the lines of the Exact reading of one
   sub-proof and asked to restate them for one reader, saying for each
   sentence which lines it restates. (Asked to explain real proofs from the
   raw trace, the model misread the structure of arguments and was wrong in
   one sentence in thirteen; see "Tried on real proofs".)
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
     all"; no number appears that the sub-proof does not contain; a variable
     Lean keeps apart (`n✝` beside `n`) is not merged; formulas are valid;
     and for readers who do not know Lean: no Lean jargon or limit notation,
     no `False` for a contradiction, no `n.succ` or `xs.length`, no names of
     hypotheses (`hn`) or of goals (`inl`), no natural-number division
     written as an ordinary fraction and no natural-number square root
     written as `√`; and for the reader learning Lean: a step is quoted as it
     is written, and a rule of a rewrite is not called a tactic;
   - by a second model request that is shown only the sentence and its lines
     and reports anything the lines do not say.

   A sentence that fails gets one rewrite. If that fails too, the sentence is
   dropped and the exact line is shown in its place, as is any line the model
   left out. That includes the lines that state a goal, which the model is
   allowed to leave out: a part that opens without its goal uses facts the
   reader was never given. The same happens when the model gives no usable
   answer at all (cut off, or not in the form asked for): the lines that
   answer was needed for are shown exactly, and the rest of the proof keeps
   its sentences.

   What fixed code learns to do later also reaches explanations saved
   earlier, without asking a model again: when a saved explanation is
   reused, a formula such as `\cos x^2` for Lean's `cos x ^ 2` is put right
   from the lines, and any line no saved sentence covers is added as it
   stands.
5. **Render** (`prooflens/render.py`, `viewer.html`). One HTML page: Lean source
   on the left, explanations on the right. Clicking a sentence highlights the
   Lean it describes, and shows the exact lines it restates and the goals Lean
   reported there.

Only proofs Lean fully accepts are explained. Proofs with errors or `sorry` are
shown but marked and left unexplained.

So everything on the page is either a line built from Lean's goals by fixed
rules, or a model-written sentence that passed both checks against such lines.
The second kind can still be wrong, because the checking model can miss an
error; that is why each sentence shows the lines it stands for.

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
  `pred`. It also says so where a formula divides by a literal zero: Lean
  gives `x / 0` the value `0`, where a reader takes it for undefined.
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

### Measured accuracy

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

- Roughly 98–99% of sentences were judged accurate, and about three per run
  were plainly wrong. That number did not move across four runs and three sets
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
  As the readings now stand: 595 sentences, 3 wrong (0.5%), 77 imprecise,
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
- Since this was measured the Exact lines of three of the 36 proofs have
  changed (`abs_mul_le_one`, `imo1964_q1a`, `bertrand_main_inequality`: what
  their calc links state, and a note on division). Claude's readings of
  those three are out of date and are left out of a page until it is run on
  them again; the local model's were written anew. Claude has not been run
  on the second set of proofs at all.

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

So the honest figures are these. Four times the Exact reading had false
lines on proofs of kinds its rules had not met: 2 in 244, then 3 in 373, 18
in 502 and 5 in 683, each time from a few general faults (a keyword, a step
on several goals, a whole mode of Lean, a fix that overreached), and none
after those were fixed. The fifth time, on proofs drawn at random, no step
was told wrongly in 411 lines and one proof had its formulas misquoted.
Every kind of tactic step in these 51 files has been read by an auditor in
at least one proof. Other files will have other kinds. The local
model was wrong in about one sentence in 50 on proofs it had not been tuned
for, three times its rate on the first set, and rules did not bring that
down: each run trades the errors a rule removes for new ones elsewhere.

So for real proofs with the local model, as things stand: on the proofs the
rules were written against, about one model-written sentence in 150 to 200
was found wrong in the latest audits, against one in 27 in the first run; on
other proofs, about one in 50. Nothing on the page marks which. With this
model and this design that looks like the level to expect, not one more fix
away from zero. Take it as the result of audits by AI models that do not
always agree, on a model whose output varies. Read the three
model-written readings as a guide to what a proof is doing, click a sentence
to see the exact lines it stands for, and rely on the Exact reading (and the
goals under each step) for what the proof actually does.

## Setup

1. Install Lean (the `elan` version manager), from PowerShell:

   ```powershell
   curl.exe -sSfL -o "$env:TEMP\elan-init.ps1" https://raw.githubusercontent.com/leanprover/elan/master/elan-init.ps1; powershell -ExecutionPolicy Bypass -Command "& '$env:TEMP\elan-init.ps1' -NoPrompt 1"
   ```

2. Install [Ollama](https://ollama.com) and download the model (about 8 GB):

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
for that version; versions far from 4.36 may fail to build it. This has not
been tried: only Lean 4.36 is installed where ProofLens was developed.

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

`dist\ProofLens\ProofLens.exe` is a normal Windows program: open a `.lean`
file and read the result. Lean's own steps and goals appear within seconds, and
the explanations then arrive proof by proof.

- **Open Lean file…** picks a file; recent files are listed on the start screen.
  `ProofLens.exe path\to\File.lean` opens one directly.
- **Mathematician / Learning Lean / Undergraduate / Exact** at the top right
  switch the reading. Exact is ready as soon as Lean has checked the file.
- **Model** lists the models Ollama has downloaded.
- **Explain again** rewrites the explanations from scratch. Otherwise an
  unchanged proof reuses its saved explanation, with no model needed.
- If Lean, Ollama or the model is missing, the app says so and shows the
  command that fixes it.

The app needs Lean and Ollama installed (see Setup); it does not bundle them.
It keeps its settings, saved explanations and its own build of the Lean
extractor in `%LOCALAPPDATA%\ProofLens`. Nothing leaves the machine: the app
talks only to Lean and to Ollama on this computer, and works offline.

To rebuild the exe after changing the code:

```powershell
.\packaging\build.ps1
```

The whole `dist\ProofLens` folder is the app; move or copy it as one piece.
To run the app from source instead: `.venv\Scripts\python -m prooflens.app`.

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
| `explain FILE` | only write explanations (`--force` to redo unchanged proofs, `--only NAME` for one theorem) |
| `render FILE` | only rebuild the page |

Explanations are cached per theorem, so re-running only redoes proofs whose
trace, model or prompts changed.

### Choosing the model

| Option | Meaning |
|---|---|
| `--model NAME` | another Ollama model, e.g. `--model gpt-oss:20b` |
| `--think` | experimental: let the local model reason before answering. With `gemma4:12b` it took minutes per proof and failed ("the answer was cut off") on a Mathlib sample |
| `--backend claude` | have the Claude API write and check the sentences, in place of the local model |
| `--checker claude` | keep the local model as the writer and have the Claude API check each sentence against its lines. `--checker claude:claude-sonnet-5-5` names the model |

The environment variables `PROOFLENS_BACKEND`, `PROOFLENS_MODEL` and
`PROOFLENS_CHECKER` set the defaults. `PROOFLENS_NUM_GPU=0` keeps a local model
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
- The desktop app uses the local model only; the Claude API is for the
  command line.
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
`tests/fixtures/Patterns.lean`, twenty-five small proofs with the steps that
were read wrongly or loosely on the later sets of proofs) and
a few small proofs written out by hand (`tests/handmade.py`), and
the audit rules, the app's job runner and its local server against scripted
stand-ins. The Claude backend is tested against a stand-in for the API, so no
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

- A loose file is checked with Lean's default options. Only a file inside a
  Lake project gets that project's options; a loose file that imports Mathlib
  does not get the options Mathlib sets for its own files.
- Proofs written as a single term (no tactics) are listed but have no steps.
- A proof written as a term with tactic blocks inside it (`fun x => by …`,
  `⟨by simp, by omega⟩`, a term-mode `calc`) is shown block by block, each
  with its own goal, and marked as not being the whole argument: Lean records
  no goals for the term that combines the blocks. About a quarter of the real
  Mathlib proofs tried are of this kind.
- In a `calc` chain, only the links justified by tactics (`:= by …`) have goals
  recorded. For those the Exact reading states the relation the link proves
  (a link written `_ ↔ t = 0` does not say what stands on its left); a link
  justified by a bare lemma name is shown as the author wrote it.
- Automation (`simp`, `omega`, ...) is described by what it proved, not how:
  Lean does not record its internal reasoning in a readable form.
