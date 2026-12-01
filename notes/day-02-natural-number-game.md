# Day 02 — Tactics & induction: the Natural Number Game

**Goal:** learn the `induction` tactic by proving the arithmetic of `ℕ` from the Peano axioms — and understand exactly what induction gives you that `cases` does not.
**Time budget:** ~90 minutes (45 playing the game, 30 replaying the proofs in core Lean, 15 on the `induction` vs `cases` notes).
**Resources:** [Natural Number Game](https://adam.math.hhu.de/#/g/leanprover-community/nng4) (browser, zero-install) · [*A Glimpse of Lean*](https://github.com/PatrickMassot/GlimpseOfLean) (short track: `Introduction.lean`, then `Shorter.lean`) · `resources.md` §1.1.
**Deliverable:** NNG played through the Addition and Multiplication worlds, the same proofs replayed in `lean/day02_induction.lean` (kernel-accepted, zero `sorry`), and the `induction` vs `cases` notes in §4 below.

## Outline

1. What the game is — and why it rebuilds `ℕ` from scratch
2. Tutorial world: `rfl`, `rw`, and the two axioms of addition
3. Addition world: the first induction proof (`zero_add`)
4. `induction` vs `cases` — the whole point of today
5. Multiplication world: the same pattern, one level deeper
6. *A Glimpse of Lean*: the short track
7. Exercises (3, with hints)
8. What "done" looks like + tomorrow

## Flowchart

```mermaid
flowchart TD
    A[Open NNG in the browser] --> B[Tutorial world: rfl, rw, add_zero, add_succ]
    B --> C[Addition world L01: zero_add]
    C --> D{Can you prove it with cases?}
    D -->|stuck, no hypothesis| E[Switch to induction: base + step with hd]
    E --> F[Addition world L02–L05: succ_add, add_comm, add_assoc, add_right_comm]
    F --> G[Multiplication world L01–L09: mul_one … mul_assoc]
    G --> H[Replay all 14 proofs in lean/day02_induction.lean]
    H --> I{lean accepts, zero sorry?}
    I -->|yes| J[Day 2 done: induction understood as Nat.rec]
    I -->|no| K[Read the goal state, fix, repeat]
    K --> H
    J --> L[Day 3: Mathlib project + MIL ch. 1]
```

## 1. What the game is — and why it rebuilds `ℕ` from scratch

The Natural Number Game (NNG4, source: [leanprover-community/NNG4](https://github.com/leanprover-community/NNG4)) is a browser game that teaches Lean tactics by proving facts about the natural numbers starting from the Peano axioms. The crucial design decision: the game does **not** use Lean's built-in `Nat`. It defines its own type `MyNat` with constructors `0` and `succ`, and defines addition by exactly two axioms:

- `add_zero : n + 0 = n`
- `add_succ : n + succ m = succ (n + m)`

Everything else — commutativity, associativity, all of multiplication — has to be *earned* from those two. That is the whole pedagogical point, and it is also the point of this series: in the game, as in a verifier, there is no appealing to "well-known" facts. A lemma exists only once it has been proved, and every later proof can only use what is already in the inventory.

The mapping to core Lean: in real Lean, `Nat.add` is *defined* by recursion on its second argument, so `add_zero` and `add_succ` hold by computation — they are `rfl`, not axioms. The file `lean/day02_induction.lean` replays every game proof below against core `Nat`, so the tactic scripts are identical and the kernel has checked them. Where core Lean and the game differ (notably the numeral `1` in `mul_one`), §5 calls it out.

## 2. Tutorial world: `rfl`, `rw`, and the two axioms of addition

The Tutorial world (8 levels: `rfl`, `rw`, `two_eq_ss0`, `rw` backwards, `add_zero`, `add_zero2`, `add_succ`, `twoaddtwo`) teaches the two moves everything else is built from:

- **`rfl`** closes a goal `X = X` — more precisely, a goal whose two sides are *definitionally* equal, i.e. equal by computation. `2 + 2 = 4` is `rfl`; `n + 0 = n` is `rfl` (in core Lean); `0 + n = n` is **not** `rfl` for an unknown `n`, because `+` recurses on its second argument and there is nothing to compute on. That asymmetry — `n + 0` computes, `0 + n` doesn't — is the reason the Addition world exists at all.
- **`rw [h]`** rewrites the goal using an equation `h : X = Y`, replacing `X` by `Y`. `rw [h]` backwards, `rw [← h]`, replaces `Y` by `X`. The Tutorial world's `rw` backwards level is where you learn that rewriting is directional, and that the direction you choose is a real decision, not bookkeeping.

The last two Tutorial levels hand you the two axioms as usable lemmas: `add_zero` and `add_succ`. From here on, every proof is a combination of `rfl`, `rw`, and — starting now — `induction`.

## 3. Addition world: the first induction proof (`zero_add`)

The Addition world has 5 levels: `zero_add`, `succ_add`, `add_comm`, `add_assoc`, `add_right_comm`. The first one is the day's key proof. The goal is:

$$0 + n = n$$

for an *unknown* `n`. There is no formula for `0 + n` in general — the only tools are `add_zero` and `add_succ`, and neither applies until you know whether `n` is `0` or a successor. The game's own hint says it plainly: "The `induction` tactic splits into these two cases." The proof, exactly as the game teaches it:

```lean
theorem zero_add (n : Nat) : 0 + n = n := by
  induction n with
  | zero => rfl
  | succ d hd => rw [add_succ', hd]
```

Reading the tactic script as a proof: `induction n with d hd` produces two goals. The base case is `0 + 0 = 0`, closed by `add_zero` then `rfl`. The successor case comes with a new hypothesis, the induction hypothesis `hd : 0 + d = d`, and the goal `0 + succ d = succ d`; `rw [add_succ']` turns the goal into `succ (0 + d) = succ d`, and `rw [hd]` rewrites `0 + d` to `d`, leaving `succ d = succ d`, closed by `rfl`.

The remaining four levels are the same move applied repeatedly, each one using the lemmas proved before it:

```lean
theorem succ_add (n m : Nat) : succ n + m = succ (n + m) := by
  induction m with
  | zero => rfl
  | succ d hd => rw [add_succ', add_succ', hd]

theorem add_comm (n m : Nat) : n + m = m + n := by
  induction m with
  | zero => rw [add_zero', zero_add]
  | succ d hd => rw [add_succ', succ_add, hd]

theorem add_assoc (a b c : Nat) : a + b + c = a + (b + c) := by
  induction c with
  | zero => rfl
  | succ d hd => rw [add_succ', add_succ', add_succ', hd]

theorem add_right_comm (a b c : Nat) : a + b + c = a + c + b := by
  rw [add_assoc, add_comm b c, ← add_assoc]
```

Two things to notice. First, `add_comm` is proved by induction on the *second* argument `m`, not the first — because `+` recurses on the second argument, induction on `m` is the direction in which the definitions unfold. Inducting on the wrong variable is the single most common beginner mistake in this world, and the symptom is always the same: the goal doesn't simplify in either case. Second, `add_right_comm` needs no induction at all — it is pure rewriting with the two lemmas above. Knowing when induction is needed and when rewriting suffices is the judgment this world is training.

## 4. `induction` vs `cases` — the whole point of today

`cases` and `induction` look almost identical: both split a natural number into `0` and `succ d`. The difference is one hypothesis.

- **`cases n`** gives two goals: `P 0` and `P (succ d)`, for a fresh `d`. No induction hypothesis. It is the eliminator for "every natural is `0` or a successor" — a *case split*, nothing more.
- **`induction n with d hd`** gives the same two goals, but the second comes with `hd : P d` — the statement you are proving, assumed for the predecessor `d`. It is the eliminator for "every natural is `0` or a successor, *and* the property passes from `d` to `succ d`" — the induction principle.

Concretely, try to prove `zero_add` with `cases`:

```lean
example (n : Nat) : 0 + n = n := by
  cases n with
  | zero => rfl
  | succ d => rw [add_succ']  -- goal is now succ (0 + d) = succ d. Stuck.
```

After `rw [add_succ']` the goal is `succ (0 + d) = succ d`, and there is nothing left to rewrite with: `0 + d` is not `d` until you have already proved it for `d`. That is exactly what `hd` supplies. `cases` cannot prove `zero_add`, not because you haven't found the right tactic, but because the information isn't there — the successor case genuinely depends on the predecessor case. That dependence is the content of induction.

Under the hood, `induction n` applies the recursor `Nat.rec`, whose type is the induction principle itself:

$$P(0) \to (\forall d, P(d) \to P(\mathrm{succ}\, d)) \to \forall n, P(n)$$

while `cases n` applies the non-recursive eliminator `Nat.casesOn`, which only asks for `P 0` and `∀ d, P (succ d)`. So `induction` vs `cases` is not a style choice: it is the difference between assuming the property for the predecessor and not assuming it. Whenever a proof needs the result for a smaller input, it is induction; when the goal for `succ d` follows from the definitions alone, `cases` is enough (and the shorter, more honest tool).

One more distinction that matters later: `induction` generalizes the goal over `n` before applying the recursor. If the goal mentions `n` only through hypotheses that depend on it, Lean will complain or silently fail to generalize — the fix is usually `induction n generalizing <hypothesis>` or to `revert` the hypothesis first. You will meet this in the Multiplication world if you induct on the wrong variable, and again on Day 13 when proofs get longer. For today: induct on the variable the definition recurses on (here, the second argument of `+` and `*`), and the goal states will do what you expect.

## 5. Multiplication world: the same pattern, one level deeper

The Multiplication world has 9 levels: `mul_one`, `zero_mul`, `succ_mul`, `mul_comm`, `one_mul`, `two_mul`, `mul_add`, `add_mul`, `mul_assoc`. Multiplication is defined by recursion on its second argument too:

- `mul_zero : n * 0 = 0`
- `mul_succ : n * succ m = n * m + n`

so the pattern of the Addition world repeats: facts with the unknown on the left (`zero_mul`) need induction, facts with the unknown on the right compute. All nine replayed proofs are in `lean/day02_induction.lean`; the three worth reading here:

```lean
theorem zero_mul (n : Nat) : 0 * n = 0 := by
  induction n with
  | zero => rfl
  | succ d hd => rw [Nat.mul_succ, hd, Nat.add_zero]

theorem mul_comm (n m : Nat) : n * m = m * n := by
  induction m with
  | zero => rw [Nat.mul_zero, zero_mul]
  | succ d hd => rw [Nat.mul_succ, hd, succ_mul]

theorem mul_add (a b c : Nat) : a * (b + c) = a * b + a * c := by
  induction c with
  | zero => rw [Nat.add_zero, Nat.mul_zero, Nat.add_zero]
  | succ d hd => rw [Nat.add_succ, Nat.mul_succ, hd, Nat.mul_succ, ← Nat.add_assoc]
```

`mul_comm` is the payoff of the whole day: commutativity of multiplication needs commutativity of addition nowhere — it needs `succ_mul`, which needs `add_assoc` and one `add_comm` step, which needs `zero_add` and `succ_add`. The dependency chain from two axioms to `mul_assoc` is 14 lemmas long and every link is a two-line induction. That is what a formal library feels like from the inside, and it is the same shape Mathlib has at scale (Day 3).

Two core-Lean gotchas, both recorded in the file:

- **`mul_one` and the numeral `1`.** In the game, `1` *is* `succ 0` by definition, so `rw [mul_succ]` works directly. In core Lean, `1` is `OfNat.ofNat 1`, and `rw [Nat.mul_succ]` fails to find the pattern `?n * Nat.succ ?m`. The file works around it with `show n * Nat.succ 0 = n` first — a restatement the kernel accepts because the two are definitionally equal. This is a first sighting of a theme that will recur: numerals are not constructor forms, and rewriting is syntactic.
- **`ℕ` is not core Lean.** In Lean 4.36 without Mathlib, the `ℕ` notation is unknown — it arrives with Mathlib (Day 3). The file therefore writes `Nat` everywhere and opens `Nat` so bare `succ` works. If you paste these proofs into a bare `lean` file and `ℕ` is rejected, that is the reason, not a typo.

## 6. *A Glimpse of Lean*: the short track

*Glimpse of Lean* is the "theorem proving for the impatient" companion to the game: real theorems within a couple of hours. It has two tracks, both starting from `Introduction.lean`: the short track continues in `Shorter.lean` (rewriting, logic, then a real proof fast), and the longer track works through `Basics` (`01Rewriting`, `02Iff`, `03Forall`, `04Exists`) and then one file from `Topics` — `SequenceLimits` for analysis, `RingTheory`, `Probability`, or the logic files. Today: read `Introduction.lean` and `Shorter.lean` on the [live.lean-lang.org](https://live.lean-lang.org) links from the repo README (no install needed), and keep the `tactics.pdf` cheatsheet open while doing the NNG levels. The `Basics` track is the fallback if any tactic in the game feels unexplained — `01Rewriting` is the one to read first.

## 7. Exercises

1. Prove `add_left_comm : a + (b + c) = b + (a + c)` using only `add_assoc` and `add_comm` — no induction.
   *Hint: rewrite the left side with `← add_assoc` twice, then commute once in the middle.*
2. Prove `n * 2 = n + n` (the mirror of `two_mul` in the file). *Hint: `2 = succ 1`, so `Nat.mul_succ` and `mul_one` do it — or reuse `mul_comm` and `two_mul`.*
3. Re-do `zero_add` with `cases` instead of `induction`, and write down the exact goal state where it gets stuck. Then explain in one sentence why no sequence of `rw` steps can finish it from there.
   *Hint: the stuck goal is `succ (0 + d) = succ d` with no hypothesis mentioning `0 + d`.*

Solutions go in `lean/day02_induction.lean`, below the game proofs, before you commit. If an exercise resists for more than 15 minutes, write down the goal state Lean shows you — that goal state *is* the question.

## 8. What "done" looks like

- NNG Tutorial, Addition, and Multiplication worlds complete in the browser (14 game proofs + 8 tutorial levels).
- `lean lean/day02_induction.lean` succeeds with no errors and no `sorry` anywhere (search the file for `sorry` — it must return nothing).
- You can explain, in one sentence each: why `0 + n = n` needs induction while `n + 0 = n` doesn't; what `hd` is in `induction n with d hd`; and why `cases` can't prove `zero_add`.

**Tomorrow (Day 3):** Mathlib project setup + *Mathematics in Lean* ch. 1 — `lake new … mathlib`, first `import Mathlib` proof, and the `ℕ` notation comes back.

## Troubleshooting

| Symptom | Fix |
|---|---|
| `Unknown identifier 'ℕ'` in a bare `lean` file | Core Lean 4.36 has no `ℕ` notation — write `Nat`, or wait for Day 3's Mathlib import. |
| `rw [Nat.mul_succ]` fails on `n * 1` | `1` is not syntactically `succ 0`; `show n * Nat.succ 0 = n` first (see `mul_one` in the file). |
| Induction leaves a goal that doesn't simplify | You inducted on the wrong variable — induct on the one the definition recurses on (second argument of `+` / `*`). |
| `cases` leaves a goal you can't close | That is the signal you need `induction`: the successor case needs the result for the predecessor. Check §4. |
| NNG page doesn't load | The game runs on the Lean Game Server at `adam.math.hhu.de`; retry, or read the level files directly at [leanprover-community/NNG4](https://github.com/leanprover-community/NNG4) (`Game/Levels/Addition`, `Game/Levels/Multiplication`). |
