# Day 03 — Mathlib project setup + MIL ch. 1

**Goal:** turn `lean/` from a folder of standalone files into a real Lake + Mathlib project that builds from cache, and replay the first *Mathematics in Lean* proof against the real library.
**Time budget:** ~90 minutes (30 project setup + cache download, 30 reading MIL ch. 1, 30 first proof + `#check` tour).
**Resources:** [*Mathematics in Lean*](https://leanprover-community.github.io/mathematics_in_lean/) ch. 1 (v4.34.0, Oct 28, 2026) · [Mathlib docs](https://leanprover-community.github.io/mathlib4_docs/) · `resources.md` §1.1.
**Deliverable:** `lean/` is a `lake` project (Lean 4.36.0, Mathlib v4.36.0) whose `lake build` passes with cache; the first `import Mathlib` proof lives in `lean/Ai4math/Day03.lean` (kernel-accepted, zero `sorry`).

## Outline

1. Why Mathlib changes the game — the library as the environment
2. Creating the project: `lake init ai4math math`
3. The cache: `lake exe cache get` and the 9,117 files you never compile
4. MIL ch. 1: Getting Started + Overview
5. The first proof: `Even (m * n)`, two ways (from MIL §1.2)
6. `ℕ` is back, plus a `#check` tour
7. Exercises (3, with hints)
8. What "done" looks like + tomorrow

## Flowchart

```mermaid
flowchart TD
    A[lake init ai4math math in lean/] --> B[lake update: Mathlib v4.36.0 + deps fetched]
    B --> C[lake exe cache get: 9117 prebuilt oleans]
    C --> D{cache complete?}
    D -->|no| E[Re-run cache get; never build Mathlib from source]
    E --> C
    D -->|yes| F[Read MIL ch. 1: setup + proof terms vs tactics]
    F --> G[Write Ai4math/Day03.lean: Even example, two versions]
    G --> H[lake build]
    H --> I{build passes, zero sorry?}
    I -->|no| J[Read the error, fix, repeat]
    J --> G
    I -->|yes| K[Day 3 done: Mathlib project builds, first import Mathlib proof]
    K --> L[Day 4: logic & propositions as types, MIL ch. 2-3]
```

## 1. Why Mathlib changes the game — the library as the environment

Days 1–2 were core Lean only: the kernel, a handful of tactics, and `Nat` built from scratch. That was the right order — you now know what a proof *is* before the library starts handing you lemmas — but it is not how real formalization works. Real formalization happens inside a library, and in Lean 4 that library is Mathlib: tens of thousands of definitions and theorems, plus the tactics (`ring`, `simp`, `linarith`, `aesop`) that are themselves part of the package.

Three things change the moment you `import Mathlib`:

- **Notation and definitions arrive.** `ℕ`, `Even`, `Set.image`, `Continuous`, `Tendsto` — none of these exist in core Lean. Day 2's note recorded that `ℕ` is unknown without Mathlib; today that stops being a gotcha and starts being the normal state of affairs. The library *is* the mathematical environment.
- **Tactics arrive.** `ring` closed the Day 3 proof below; `norm_num` discharges `(2 : ℕ) + 2 = 4`. These are not core tactics — they are Mathlib tactics, proved correct by the same kernel.
- **The build gets heavy.** Importing all of Mathlib means loading thousands of compiled modules. That is what §3 is about: you download the compiled library instead of compiling it.

The mental model that matters for this whole series: the kernel is the verifier, Mathlib is the *world* the verifier reasons about, and a prover (Phase 2) is a search procedure over that world. Today you build the world.

## 2. Creating the project: `lake init ai4math math`

The project lives in `lean/`, so it was initialized in place rather than in a fresh directory:

```bash
cd lean
lake init ai4math math
```

`lake init <name> <template>` creates a package in the current directory; the `math` template is the full Mathlib template (the lighter `math-lax` template skips the linting/workflow extras). What it produced:

- `lakefile.toml` — package `ai4math`, Mathlib pinned to `v4.36.0`, plus the `math`-template `leanOptions` (`pp.unicode.fun`, `relaxedAutoImplicit = false`, the Mathlib linter set, `maxSynthPendingDepth = 3`).
- `lean-toolchain` — `leanprover/lean4:v4.36.0`, matching the elan toolchain already installed on Day 1.
- `lake-manifest.json` — the resolved dependency tree, with exact revisions (Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`).
- `Ai4math.lean` / `Ai4math/Basic.lean` — the library root and its first module (the template's placeholder `def hello := "world"`).
- The template also generated `.github/` CI workflows, but they assume the lake project is at the repo root — this repo keeps it in `lean/`, so they were removed rather than shipped broken. CI is a later job (see Day 25); until then `lake build` is the check.

`lake init` also ran `lake update` as part of setup, fetching Mathlib and its transitive dependencies into `.lake/packages/`: `plausible`, `LeanSearchClient`, `importGraph`, `proofwidgets`, `aesop`, `Qq`, `batteries`, `Cli`. The dependency sources alone are several hundred megabytes; `.lake/` is git-ignored (see the repo-root `.gitignore`), so none of that is committed — only `lakefile.toml`, `lean-toolchain`, and `lake-manifest.json` pin the exact tree.

Two files were replaced by hand after init: the template's `lean/README.md` (GitHub Pages boilerplate) now describes the project layout, and `Ai4math.lean` now also imports `Ai4math.Day03`.

## 3. The cache: `lake exe cache get` and the 9,117 files you never compile

Mathlib is far too large to compile from source on a first setup — building it takes hours even on a fast machine. The project therefore downloads prebuilt `.olean` files (Lean's compiled-module format) from the community cache:

```bash
lake exe cache get
```

This run downloaded **9,117 files** from `https://cache.mathlib.org/mathlib4-master`. The download is the slow part of the day (many small files; on this VM it took ~15 minutes) and it is a one-time cost: the cache is keyed to the exact Mathlib revision in `lake-manifest.json`, so it stays valid until the revision changes. The rule for the rest of the series: if `lake build` ever starts compiling Mathlib modules instead of loading them, the cache is missing or stale — re-run `lake exe cache get` before anything else, and never sit through a from-source Mathlib build.

Note the asymmetry this creates, and why it matters for Phase 2: *using* Mathlib is cheap (download once, load oleans), *building* Mathlib is expensive. A prover's iteration loop lives entirely on the cheap side — it loads the library and checks candidate proofs against it. The day a workflow needs a Mathlib change, the cost model flips, and that is a real constraint on prover design (Day 25 returns to this).

One more number from this run, because it sets expectations for every build after this one: the first `lake build` took **~21 minutes of wall time** (19s CPU, 2.5 min sys) to elaborate the one Day 3 file — the VM re-read ~63 GB from disk loading the 6.2 GB olean tree, the page cache being smaller than the tree. Subsequent builds are incremental (only changed files re-elaborate), but any clean rebuild pays this again.

## 4. MIL ch. 1: Getting Started + Overview

*Mathematics in Lean* ch. 1 has two sections, and both are short because the chapter is a ramp, not a reference:

- **§1.1 Getting Started.** Install Lean 4 + VS Code, fetch the MIL repository through VS Code (the `∀` symbol → Open Project → Download Project → Mathematics in Lean), and work in a *copy* of the `MIL` folder so `git pull` + `lake exe cache get` can update the originals. Every section has a Lean file with examples and exercises; the solutions live in a `solutions` folder per section. The advice that carries over to this series: do the exercises, don't just read — "Lean is about *doing* mathematics interactively, not just reading about it."
- **§1.2 Overview.** Lean builds expressions in dependent type theory; `#check` prints a type. Some expressions have types like `ℕ` or `ℕ → ℕ` (mathematical objects); some have type `Prop` (mathematical statements); some have a type `P` where `P : Prop` — those *are proofs* of `P`. The chapter's running example is the statement that a multiple of an even number is even, proved three ways: as a proof term, as a tactic proof, and as a one-line `simp` call. The chapter's real thesis is in that comparison — tactics are instructions for *constructing* proof terms, and the InfoView's incremental goal state is what makes tactic proofs faster to write than terms. MIL is built on Mathlib where *Theorem Proving in Lean 4* is built on core Lean only; MIL is the "hit start and figure out the potscrubber later" book, and this series follows it.

The one line to carry forward: a proof is an expression of a given type, and the kernel accepts it or it doesn't. Everything else — tactics, automation, the library — is a way of producing such expressions faster.

## 5. The first proof: `Even (m * n)`, two ways

The file is `lean/Ai4math/Day03.lean`, imported from the library root `Ai4math.lean`. Both proofs are MIL ch. 1 §1.2's example, replayed against real Mathlib — the only change from the book is `ℕ` in place of `Nat`, which is itself the point of the day.

Tactic-style first, following MIL's script (named binders with `obtain` in place of MIL's `rintro`):

```lean
theorem even_mul_left (m n : ℕ) (h : Even n) : Even (m * n) := by
  obtain ⟨k, hk⟩ := h
  use m * k
  rw [hk]
  ring
```

Reading it: `Even n` unfolds to `∃ k, n = k + k`, so `obtain` gives the witness `k` and the equation `hk : n = k + k`. `use m * k` declares that `m * n` is even because it equals `(m * k) + (m * k)`. `rw [hk]` rewrites `n` to `k + k`, and `ring` closes `m * (k + k) = m * k + m * k`. Two notes: `use` is doing the existential-witness work that a bare `refine ⟨?_, ?_⟩` would do by hand, and `ring` — a Mathlib tactic — is what makes the last step one word instead of a manual associativity/commutativity rewrite chain.

Then the same theorem as a proof term:

```lean
theorem even_mul_left_term : ∀ m n : ℕ, Even n → Even (m * n) :=
  fun m n ⟨k, (hk : n = k + k)⟩ ↦
    have hmn : m * n = m * k + m * k := by rw [hk, mul_add]
    show ∃ l, m * n = l + l from ⟨_, hmn⟩
```

The term version is denser and, for most people, harder to write — the anonymous-constructor `⟨_, hmn⟩` has to guess the witness `m * k` from `hmn`'s type, and the `show` has to state the unfolded form of `Even` by hand. That is the chapter's lesson in miniature: tactic proofs and proof terms construct the same object, but the tactic script carries the goal state with it, so you can see what remains at each step. The `by rw [hk, mul_add]` inside the term is the hybrid the chapter flags — a tactic block embedded in a term — and you will use that hybrid constantly.

## 6. `ℕ` is back, plus a `#check` tour

Day 2's gotcha is gone: with `import Mathlib`, `ℕ` works, and so does the automation that comes with it:

```lean
example : (2 : ℕ) + 2 = 4 := by norm_num
```

`norm_num` is a Mathlib tactic that evaluates numeric goals; in core Lean this goal needed `rfl` (it computes) or manual rewriting. The difference between `rfl` and `norm_num` here is the difference between "true by computation" and "true by a decision procedure" — the latter is what a verifier calls when computation alone doesn't finish the job.

The file ends with a `#check` tour — the fastest way to learn what the library actually contains:

```lean
#check @Nat.add_comm
#check @Even
#check @Set.image
#check @Continuous
#check @Filter.Tendsto
```

`#check @Name` prints the full type with all implicit arguments made explicit. Two of these are load-bearing for the rest of Phase 1: `Continuous` and `Filter.Tendsto` are the Day 6 / Day 8 targets, and seeing their types now — `Continuous : (α → β) → Prop` with topology arguments, `Tendsto` with its filter arguments — tells you what those days will have to unpack. Note the qualification: `Tendsto` is `Filter.Tendsto`, and the unqualified name is not in scope — most Mathlib names live in a namespace, and the first fix for an `Unknown identifier` is usually the full name. The habit to build: when a definition is unfamiliar, `#check` it before reading its docs; the type is the definition's contract.

## 7. Exercises

1. Prove `Even (n + n)` from `Even n`, twice: once with the tactic style of `even_mul_left`, once as a proof term in the style of `even_mul_left_term`. *Hint: the witness is `k + k`.*
2. Use `#check` to find the type of `Nat.mul_comm`, then prove `Even (n * m)` from `Even m` by reducing it to `even_mul_left`. *Hint: one `rw` with the commutativity lemma, then apply.*
3. Run `lake env lean --version` and `lake exe cache get` a second time and note what each prints. The second cache run should report the files already decompressed — explain in one sentence why re-running it is cheap.
   *Hint: the cache is keyed to the Mathlib revision in `lake-manifest.json`.*

Solutions go in `lean/Ai4math/Day03.lean`, below the Day 3 proofs, before you commit. If an exercise resists for more than 15 minutes, write down the goal state Lean shows you — that goal state *is* the question.

## 8. What "done" looks like

- `lake init ai4math math` created the project in `lean/`; `lake exe cache get` downloaded all 9,117 prebuilt Mathlib oleans.
- `lake build` passes with no errors and no `sorry` anywhere in `Ai4math/` (search the files for `sorry` — it must return nothing).
- You can explain, in one sentence each: why `import Mathlib` makes `ℕ` work when core Lean doesn't have it; what `lake exe cache get` downloads and why you never build Mathlib from source; and what the tactic version of `even_mul_left` does that the proof-term version makes you do by hand.

**Tomorrow (Day 4):** Logic & propositions as types — MIL ch. 2–3, *Theorem Proving in Lean 4* ch. 1–3. Proofs of `∧` / `∨` / `→` / `¬` basics as terms *and* tactics, and the Curry–Howard note.

## Troubleshooting

| Symptom | Fix |
|---|---|
| `Unknown identifier 'ℕ'` | You are in a core-Lean file: `import Mathlib` at the top, or build through the lake project. |
| `lake build` starts compiling hundreds of Mathlib modules | Cache missing/stale: run `lake exe cache get` first, then rebuild. |
| `lake exe cache get` fails or stalls | Check network, re-run — it resumes; the second run reports already-decompressed files. |
| `lake init` in a non-empty directory complains | It doesn't, as long as no `lakefile.*` exists yet; it only adds files. |
| `rw [hk]` leaves `m * (k + k) = m * k + m * k` | That is the expected state — finish with `ring`, not more rewriting. |
| `/--` doc comment before `#check` → "unexpected token '#check'; expected 'lemma'" | Doc comments only precede declarations; `#check` is a command. Use a plain `--` comment above it. |
| `Unknown identifier 'Tendsto'` | It is `Filter.Tendsto` — most Mathlib names are namespaced; use the full name or `open Filter`. |
| `Copyright too short!` linter warning | The `math` template's header linter wants a Mathlib-format copyright block; disabled project-wide in `lakefile.toml` (`weak.linter.style.header = false` — the plain form is rejected for library-defined options) because this repo has no LICENSE file yet. |
| `imports 'Mathlib' ... consider adding 'module'` warning | Harmless: Lean 4.36 suggests the new module system. Don't add `module` — the classic project root `Ai4math.lean` doesn't use it. |
| Build is slow the first time | The first `import Mathlib` elaboration loads thousands of oleans; subsequent builds are incremental and fast. |
