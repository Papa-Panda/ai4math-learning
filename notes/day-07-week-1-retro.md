# Day 07 — Week 1 retro

**Goal:** one page on what was slow, what was fast, and what changes for Week 2 — grounded in the six days actually done, not in the plan as imagined.
**Time budget:** ~45 minutes (re-read the six notes, write the retro, adjust the plan).
**Resources:** the six notes in this repo: [Day 01](day-01-lean-setup.md) · [Day 02](day-02-natural-number-game.md) · [Day 03](day-03-mathlib-setup.md) · [Day 04](day-04-logic-propositions.md) · [Day 05](day-05-sets-functions-relations.md) · [Day 06](day-06-topology-mathlib.md). No new paper today.
**Deliverable:** this retro, plus two dated decisions in §5 below (pace kept; checkpoint rule for Phase 1).

## Outline

1. The scoreboard: six days, six commits, zero `sorry`
2. What was slow — the formalization detail tax, itemized
3. What was fast — where the library pays the tax back
4. The pattern underneath: the tax is definitional, not mathematical
5. Pace adjustments for Week 2 (and the Day 14 trigger)
6. What "done" looks like + tomorrow

## Flowchart

```mermaid
flowchart TD
    A[Re-read Days 01-06 + git log] --> B[Scoreboard: 6/6 on schedule, zero sorry]
    B --> C[Itemize the slow parts: tax ledger]
    C --> D[Itemize the fast parts: what the library gave back]
    D --> E{Is the tax binding yet?}
    E -->|no: proofs still short, builds incremental| F[Keep pace; no extra week]
    E -->|yes| G[Cut a week from Phase 4, add to Phase 1]
    F --> H[Write the Day 14 trigger rule]
    H --> I[Day 7 done: retro + two decisions recorded]
    I --> J[Day 8: sequences, limits, filters]
```

## 1. The scoreboard: six days, six commits, zero `sorry`

One commit per day, Nov 30 – Dec 5, each on its scheduled date:

| Day | Unit | What landed |
|-----|------|-------------|
| 01 | Lean 4 setup + first proofs | Core-Lean project; 7 proofs, zero `sorry` |
| 02 | Natural Number Game | 14 game proofs replayed in `lean/day02_induction.lean`, zero `sorry` |
| 03 | Mathlib project setup + MIL ch. 1 | `lean/` is a lake + Mathlib project (v4.36.0); 9,117 cached oleans; first `import Mathlib` proof |
| 04 | Logic & propositions as types | `Day04.lean`: `∧` / `∨` / `→` / `¬` / `↔` in term *and* tactic style; classical boundary marked |
| 05 | Sets, functions, relations | `Day05.lean`: image/preimage calculus, Galois connection, Cantor's theorem |
| 06 | Topology in Mathlib | `Day06.lean`: continuity by combinators, open/closed basics, five-layer map |

Every stated deliverable from the curriculum was met, on the day it was scheduled. `grep sorry` over `lean/` returns nothing. That is the baseline the rest of this retro is measured against: the plan's daily budget is ~60–120 minutes, and nothing so far has blown it except the one-time setup cost on Day 3 (see §2).

## 2. What was slow — the formalization detail tax, itemized

The tax is real, and it is worth listing concretely, because each item is a *kind* of slowness, and kinds repeat:

- **Setup cost, paid once (Day 3).** `lake exe cache get` downloaded 9,117 prebuilt oleans (~15 minutes), and the first `lake build` took ~21 minutes of wall time re-reading the 6.2 GB olean tree. Subsequent builds are incremental and fast — but the first build is the day's budget, and it is not a proof problem at all.
- **Rewrite direction and unfolding (Days 2, 5, 6).** `rw [Nat.mul_succ]` fails on `n * 1` because `1` is not syntactically `succ 0`; `▸` fails when it cannot see through `f ⁻¹' v`; `IsClosed.isOpen_compl` gives `IsOpen sᶜ` while the goal wants `{x | 0 < x}` — the complement is not *definitionally* that set, so an `ext` + `simp` set-equality step has to come first. In each case the mathematics was already clear; the time went to making Lean see the same term you see.
- **Nesting and namespacing (Days 4, 5, 6).** Anonymous constructors are right-nested, so `⟨xs, xnt, xnu⟩` and `⟨⟨xs, xnt⟩, xnu⟩` are different proofs and the error message does not say which nesting you got wrong. `Tendsto` is `Filter.Tendsto`, `𝓝` needs `open Topology`, `ℕ` does not exist in core Lean at all. The fix is always `#check` the goal state — but the fix is found by reading, not by thinking.
- **Inducting on the wrong variable (Day 2).** Induct on the variable the definition recurses on (the second argument of `+` / `*`); the symptom — a goal that does not simplify in either case — is silent about the cause. The `cases` vs `induction` stuck goal (`succ (0 + d) = succ d` with no hypothesis mentioning `0 + d`) is the same shape: the information is not there, and no sequence of `rw` steps can conjure it.
- **Linter and template friction (Day 3).** A doc comment before `#check` is a syntax error; the `math` template's header linter wants a Mathlib-format copyright block (disabled project-wide); Lean 4.36 suggests the new module system for a project that does not use it. None of these is mathematics. All of them cost minutes.
- **A stale plan (Day 4).** The curriculum said "MIL ch. 2–3"; the live textbook has Logic in ch. 3 and Basics in ch. 2. Caught by checking the book, not by trusting the plan — the correction is recorded in the Day 4 note.

None of these is a single big blocker. That is the point: the tax is a *rate*, a steady drip of five-minute corrections, not a wall. It is also, so far, entirely front-loaded in the proof-writing step — reading the mathematics was never the slow part.

## 3. What was fast — where the library pays the tax back

- **Combinators beat ε–δ (Day 6).** `Continuous fun x : ℝ => x ^ 2` is `continuous_id.pow 2` — one line, no analysis. Every continuity proof in Mathlib is a tree of `continuous_id` / `continuous_const` / `.add` / `.mul` / `.pow`. The library's investment in combinators is exactly what makes the Day 6 deliverable a 35-minute job instead of a day.
- **Preimage is free (Day 5).** `f ⁻¹' (v ∩ w) = f ⁻¹' v ∩ f ⁻¹' w` is `rfl`, because preimage is composition. The image/preimage calculus — the day's core content — is mostly definitional unfolding plus one existential. The Galois connection is four lines. When the definitions are aligned, the proof writes itself.
- **The game taught induction in an afternoon (Day 2).** The Natural Number Game's constraint — no appealing to "well-known" facts, every lemma earned — made the `induction` vs `cases` distinction concrete in a way reading about `Nat.rec` would not have. Fourteen lemmas from two axioms, each a two-line induction.
- **The kernel feedback loop works (all days).** Every day's deliverable is a file the kernel either accepts or rejects, with the goal state on screen. There was no day where "is this right?" stayed open overnight — the check is binary and immediate. That is the same property the whole series is betting on for Phase 2.
- **The note template pays off.** Outline + mermaid flowchart + body, with a troubleshooting table, is now a habit: each day's note reuses the shape, and the troubleshooting rows are the tax ledger in miniature. Writing the note is the cheapest part of the day.

## 4. The pattern underneath: the tax is definitional, not mathematical

Across all six days, not one slowdown was a mathematical difficulty. The induction principle, the Galois connection, the diagonal argument, the filter unification of limits — all of these were understood on first reading. Every slowdown was about the *distance between the mathematical object and the Lean term*: a numeral that is not a constructor form, a set that is not definitionally its complement's complement, a namespace that hides a name, a rewrite that goes the wrong way.

That distinction matters for the rest of the series, because it predicts where the tax will bite next:

- Days 8–11 (filters, measure, differentiation, probability) are definition-heavy — new objects (`Tendsto`, `Measurable`, `IsProbabilityMeasure`) whose definitions you apply directly. Expect the same drip: unfolding, namespacing, `show` to expose a definition before rewriting. The Day 5 habit — "when `▸` fails, make the goal state explicit" — is the countermeasure, and it is already written down.
- Day 12 (tactics deep dive: `simp` / `ring` / `linarith` / `aesop` on the same 5 goals) is where the automation that *pays* the tax gets studied. It is the most load-bearing day in Phase 1, and it should not be skipped or shortened.
- Day 13 (`have` / `calc` / `obtain`) is where proof *structure* becomes the skill — the tax shifts from "make Lean see it" to "make the next reader see it". That is a different tax, and the Day 4 term-vs-tactic comparison is the preparation for it.

The other prediction: the tax does not compound. Each day's gotchas were *that day's* definitions, not accumulated debt — Day 6's `𝓝` notation problem did not depend on Day 2's `ℕ` problem. The library is large, but each day only touches the corner it needs.

## 5. Pace adjustments for Week 2 (and the Day 14 trigger)

Two decisions, dated 2026-12-06:

1. **Pace kept: no extra week for Phase 1.** The curriculum allows swapping a week from Phase 4 into Phase 1 if the formalization detail tax is the binding constraint. It is not binding yet — every deliverable landed on schedule, proofs stay short, builds are incremental. Week 2 proceeds as written: Days 8–14 (sequences/limits/filters, measure theory, differentiation/integration, probability-flavoured formalization, tactics deep dive, proof structuring, Phase 1 checkpoint). The weekend rule holds: today (Sunday) is the retro slot, the other weekend slot genuinely off.
2. **Day 14 is the trigger, not today.** The Phase 1 checkpoint (Day 14: formalize one undergraduate analysis theorem end-to-end) is the real test of whether the tax is binding. If the checkpoint theorem takes more than two days, add a week to Phase 1 and cut a week from Phase 4, and record the swap at the top of `curriculum.md` as the pacing notes require. If it lands on schedule, Phase 1 closes as planned and the question is settled by evidence, not by today's feeling.

Two smaller adjustments, also dated:

- **Keep the 15-minute rule.** "If an exercise resists for more than 15 minutes, write down the goal state and move on" — it appears in every day's note, and it is the single most effective tax-reduction tool so far. It stays in every note.
- **Day 8 starts from Day 6, not from scratch.** The `Tendsto` material (Day 6 §1, §7) is already half-written: one `Tendsto` replacing 64 kinds of limit, `ContinuousAt` as `Tendsto` through `𝓝`. Day 8's note should cite Day 6 rather than re-deriving it.

## 6. What "done" looks like

- This retro exists, names the tax in concrete items (each traceable to a day-note section), and records two dated decisions instead of a vague "keep going".
- You can state, in one sentence each: what the formalization detail tax is (the distance between the mathematical object and the Lean term, paid in five-minute corrections); what was fast (combinators, definitional unfolding, the kernel feedback loop); and what would trigger a pace change (the Day 14 checkpoint taking more than two days).
- The README progress table marks Day 07 done and Day 08 planned.

**Tomorrow (Day 8):** Sequences, limits, filters — MIL Analysis (sequences/limits). `Tendsto` proofs; a note on filters as the unifying abstraction. Start from Day 6 §1 and §7, not from scratch.
