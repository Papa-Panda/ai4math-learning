# Day 01 — Lean 4 setup + first proofs

**Goal:** a working Lean 4 toolchain on your machine and your first proofs that the kernel accepts.
**Time budget:** ~90 minutes (30 setup, 30 first proofs, 30 exercises).
**Resources:** [Lean project page](https://leanprover.github.io/) · [*A Glimpse of Lean*](https://github.com/PatrickMassot/GlimpseOfLean) (skim the intro) · [*Mathematics in Lean*](https://leanprover-community.github.io/mathematics_in_lean/) ch. 1 (skim).
**Deliverable:** a Lean project that builds, containing the five proofs below with zero errors and zero `sorry`.

## Outline

1. Why start here — the kernel as a verifier
2. Install the toolchain (`elan`, `lake`, `lean`)
3. Create a first project (core Lean only — no Mathlib yet)
4. Open it in VS Code with the Lean extension
5. First proofs: `rfl`, named lemmas, tactics, functions as proofs
6. `#check` / `#eval`: interrogating the environment
7. Exercises (3, with hints)
8. What "done" looks like + tomorrow

## Flowchart

```mermaid
flowchart TD
    A[Install elan] --> B[elan / lake / lean --version]
    B --> C[lake new lean-playground]
    C --> D[Open in VS Code + lean4 extension]
    D --> E[Write Basic.lean]
    E --> F{Lean reports errors?}
    F -->|yes| G[Read the goal state, fix, repeat]
    G --> E
    F -->|no errors, no sorry| H[Day 1 done: 5 proofs accepted by the kernel]
    H --> I[Day 2: Natural Number Game + Glimpse of Lean]
```

## 1. Why start here — the kernel as a verifier

Everything downstream in this 90-day plan treats the Lean kernel as a **zero-noise verifier**: a proof either type-checks or it doesn't. That is the same role a rule-based verifier plays in RLVR — except here the verifier is the *definition* of correctness, not an approximation of it. Today is only about getting that verifier running locally and feeling what "accepted" means. Mathlib comes on Day 3; today is core Lean only, so the build is fast.

## 2. Install the toolchain

```bash
curl https://elan.lean-lang.org -sSf | sh
```

Accept the defaults. Then restart your shell (or `source ~/.elan/env`) and check:

```bash
elan --version
lake --version
lean --version
```

- `elan` manages Lean toolchains (like `rustup`).
- `lake` builds Lean packages (like `cargo`).
- `lean` is the compiler / kernel itself.

If `elan` isn't on your `PATH` after install, the installer prints the line to add — usually `export PATH="$HOME/.elan/bin:$PATH"`.

## 3. Create a first project (core Lean only)

```bash
lake new lean-playground
cd lean-playground
lake build
```

This creates a bare project with no Mathlib dependency — deliberately. The first build takes seconds, and you get the feedback loop immediately. (Day 3 adds Mathlib, whose first build is the slow one.)

Project layout you should see:

```
lean-playground/
├── lakefile.toml
├── lean-toolchain
└── LeanPlayground/
    └── Basic.lean
```

## 4. Open it in VS Code

Install the **lean4** extension (publisher: `leanprover`) in VS Code, then open the `lean-playground` folder. Open `LeanPlayground/Basic.lean`. You should see no errors and a Lean infoview panel. If the extension reports "no Lean toolchain", run `elan default stable` once and reload the window.

## 5. First proofs

Replace the contents of `LeanPlayground/Basic.lean` with the following. Each `example` is a complete proof the kernel must accept.

```lean
/-- Day 1: first proofs. Every `example` below must compile
    with zero errors and no admitted goals. -/

-- 1. `rfl`: definitional equality. 2 + 2 *is* 4 by computation.
example : 2 + 2 = 4 := rfl

-- 2. Named lemmas are just terms. `Nat.add_zero` is the proof
--    that n + 0 = n; applying it *is* proving.
example (n : ℕ) : n + 0 = n := Nat.add_zero n

-- 3. Commutativity, same idea.
example (a b : ℕ) : a + b = b + a := Nat.add_comm a b

-- 4. The same proof, written as a tactic block. `rw` rewrites
--    the goal using the named lemma, closing it.
example (a b : ℕ) : a + b = b + a := by
  rw [Nat.add_comm]

-- 5. Propositions as types: a proof of `p ∧ q` is a pair of
--    proofs. `⟨hp, hq⟩` is the anonymous-constructor notation.
example (p q : Prop) (hp : p) (hq : q) : p ∧ q := ⟨hp, hq⟩

-- 6. Implication is a function: to prove `p → q → p ∧ q`,
--    take the two arguments and return the pair.
example (p q : Prop) : p → q → p ∧ q :=
  fun hp hq => ⟨hp, hq⟩

-- 7. `simp` closes goals by simplification. `0 + n` reduces to `n`.
example (n : ℕ) : 0 + n = n := by simp
```

Two things to notice, because they recur for the next 90 days:

- **A proof is a term of the proposition's type.** Examples 2, 3, 5, 6 don't "run tactics" — they *are* the proof. Tactics (example 4, 7) are just a convenient way to build such terms.
- **The kernel doesn't care how clever the proof is.** `rfl` and a 200-line tactic proof are equal citizens once accepted. That is exactly why Lean is a good verifier: acceptance is binary and ungameable.

## 6. `#check` / `#eval`: interrogating the environment

Add these lines (they print output, they prove nothing) and read what Lean tells you:

```lean
#check @Nat.add_comm
#check @Nat.add_zero
#eval 2 + 2
```

`#check` shows the *type* of a name — i.e. the statement it proves. Reading types is the fastest way to learn what Mathlib already has, and it is the skill Day 3's Mathlib navigation depends on.

## 7. Exercises

1. Prove `example (n : ℕ) : n + 1 = 1 + n := ?` — two ways: once with a named lemma, once with `by rw`.
   *Hint: the lemma you want is the same one as example 3.*
2. Prove `example (p q : Prop) : p ∧ q → q ∧ p := ?` — first as a term (`fun h => ...`), then as a tactic proof.
   *Hint: `h.1` and `h.2` project the two components of a proof of `p ∧ q`.*
3. Prove `example (n : ℕ) : n + n = 2 * n := ?`.
   *Hint: `Nat.two_mul n : 2 * n = n + n` — so the proof is that lemma read backwards. In Lean, `.symm` reverses an equality proof.*

Solutions go in the same file, below the examples, before you commit. If you get stuck for more than 15 minutes on one exercise, write down the goal state Lean shows you and move on — the goal state *is* the question, and learning to read it is the actual skill.

## 8. What "done" looks like

- `lake build` succeeds with no errors.
- `Basic.lean` contains examples 1–7 plus your three exercise proofs, with no `sorry` anywhere (search the file for `sorry` — it must return nothing).
- You can explain, in one sentence each: what `rfl` does, what `rw` does, and why `⟨hp, hq⟩` proves `p ∧ q`.

**Tomorrow (Day 2):** Natural Number Game + *A Glimpse of Lean* — tactics and induction, still no Mathlib.

## Troubleshooting

| Symptom | Fix |
|---|---|
| `elan: command not found` | Restart the shell, or `source ~/.elan/env`; check `~/.elan/bin` is on `PATH`. |
| VS Code shows "no Lean toolchain" | Run `elan default stable` in a terminal, then reload the VS Code window. |
| `lake build` fails on `lean-toolchain` | The toolchain file pins a Lean version; `elan` should fetch it automatically. If offline, `elan toolchain install leanprover/lean4:stable` while online first. |
| Error mentions `unknown constant` | The name is misspelled or needs an import — core `Nat` lemmas need no import; Mathlib names do (Day 3). |
