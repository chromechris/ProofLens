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
   ended up in the proof term. This trace is Lean's own output.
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
     not told as an established fact; no number appears that the sub-proof
     does not contain; a variable Lean keeps apart (`n✝` beside `n`) is not
     merged; formulas are valid; no Lean jargon for readers who do not know
     Lean;
   - by a second model request that is shown only the sentence and its lines
     and reports anything the lines do not say.

   A sentence that fails gets one rewrite. If that fails too, the sentence is
   dropped and the exact line is shown in its place, as is any line the model
   left out.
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
  real proofs"). A tactic the rules have not met could still be described
  clumsily or incompletely.
- One known imprecision remains. Lean quietly re-creates hypotheses it did not
  really change, so hypotheses are matched by Lean's identity for them first
  and by name and type second. A genuinely new variable that takes the name
  and type of one that has just gone away (the `n` of an induction case
  `| mul m n hm hn` replacing the theorem's `n`) is therefore not announced
  as new.
- What it leaves out can still surprise a reader. It does not say that
  `apply lemma h1 h2` used `h1` and `h2`, that Lean renamed a bound variable,
  or that `Even n` was unfolded to `n = k + k`; it only shows the goals that
  resulted.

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
| `gemma4:12b`, effect lines plus the automation rule (current) | 12 of 12 | 190 | 3 | 4 | 31 |

What this does and does not show:

- Roughly 98–99% of sentences were judged accurate, and about three per run
  were plainly wrong. That number did not move across four runs and three sets
  of changes, so it looks like the limit of this model, not something more
  prompt work will fix. This holds for these short proofs only: on real
  proofs from Mathlib the model does several times worse (next section).
- Which sentences are wrong changes from run to run. The injectivity proof was
  explained correctly in one run and backwards in the next.
- The larger local model was not better: the same number of major errors on
  fewer sentences, many more minor ones, and nearly twice as slow.
- Each row is a single run. The model's output varies from run to run, so
  differences of one or two errors between rows are within the noise.
- The auditor is itself an AI model. Two of its findings were checked by hand and
  were real errors; the rest were not individually verified.
- The model's own review step did not flag most of the major errors. Treat a
  flag as "check this against the goals", and the absence of a flag as weaker
  than it looks. The computed "effect" under each step is the dependable part.

To compare models yourself: `python tools/compare_models.py MODEL_A MODEL_B`.
`--backend claude` (the Claude API) is the untried option for higher accuracy.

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

**The model-written readings** (`gemma4:12b`) of the same 24 proofs, 668
sentences, audited the same way by three auditors:

| | Sample proofs (12) | Real proofs (24) |
|---|---|---|
| Sentences | 190 | 668 |
| Plainly wrong ("major") | 3 (1.6%) | 51 (7.6%) |
| Imprecise ("minor") | 4 | 64 |
| Proofs with a wrong sentence | 2 | 9 |
| Proofs the model failed to explain at first | 0 | 3 |

What this shows:

- On real proofs the local model is wrong about five times as often as on the
  samples. The errors come in clusters: five proofs hold 43 of the 51. Once
  the model misreads a proof (a case split on `k` taken for an induction on
  `n`; which of two quantities divides the other; "tends to infinity" read as
  "tends to 0"), it repeats the misreading for all three readers.
- Fifteen of the 24 proofs had no wrong sentence.
- The page's own flags caught 9 of the 51. A sentence without a flag is not
  thereby checked.
- The two term proofs were not the problem (no wrong sentence in either).
- Three proofs first failed with "the answer was cut off": the model fell
  into a runaway answer and the retry repeated it exactly. Retries now differ
  from the first attempt, and all three then went through.
- Each figure is one run, one model, and auditors that are themselves AI
  models; the eight or so findings they marked as borderline are counted as
  major here.

So for real proofs, as things stand: read the three model-written readings as
a guide to what a proof is doing, and the Exact reading (and the goals under
each step) for what it actually does.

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
| sits inside a Lake project (a folder with a `lakefile`) | that project's own Lean version and packages. Build the project first (`lake exe cache get`, `lake build`). |
| is a loose file that imports Mathlib | a copy of Mathlib that ProofLens downloads once. |
| is a loose file using only core Lean | nothing extra. |

The Mathlib download is several gigabytes. The app offers it the first time a
file needs it; from the command line run `python -m prooflens setup-mathlib`.
It goes into `%LOCALAPPDATA%\ProofLens\mathlib` unless you set
`PROOFLENS_MATHLIB_DIR`, or `"mathlibDir"` in
`%LOCALAPPDATA%\ProofLens\settings.json`.

The downloaded Mathlib is release `v4.36.0`, the one built for Lean 4.36.
A project on another Lean version gets its own build of ProofLens's extractor
for that version; versions far from 4.36 may fail to build it.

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
loads its maths renderer from the internet). Other commands:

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
| `--backend claude` | use the Claude API instead (`pip install anthropic`, set `ANTHROPIC_API_KEY`); more accurate, paid per use |

The environment variables `PROOFLENS_BACKEND` and `PROOFLENS_MODEL` set the defaults.
`PROOFLENS_NUM_GPU=0` keeps a local model on the processor, for when the
graphics card is busy; it is many times slower.

## Tests

```powershell
.venv\Scripts\python -m pytest tests
```

They run without Lean or a model: the tree builder is checked against saved
real traces (the two sample files and one proof from Mathlib's Archive), and
the audit rules, the app's job runner and its local server against scripted
stand-ins.

`python tools/realworld.py` runs the model-free stages over eighteen files
from Mathlib and its Archive (it needs the downloaded Mathlib) and reports
what Lean, the tree builder and the Exact reading make of them.

## Limits

- A file is checked with Lean's default options, not the options a project
  sets in its lakefile (for example Mathlib's own `autoImplicit false`).
- Proofs written as a single term (no tactics) are listed but have no steps.
- A proof written as a term with tactic blocks inside it (`fun x => by …`,
  `⟨by simp, by omega⟩`, a term-mode `calc`) is shown block by block, each
  with its own goal, and marked as not being the whole argument: Lean records
  no goals for the term that combines the blocks. About a quarter of the real
  Mathlib proofs tried are of this kind.
- In a `calc` chain, only the steps justified by tactics (`:= by …`) have goals
  recorded; a step justified by a bare lemma name is shown as text.
- Automation (`simp`, `omega`, ...) is described by what it proved, not how:
  Lean does not record its internal reasoning in a readable form.
