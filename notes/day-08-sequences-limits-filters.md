# Day 08 — Sequences, limits, filters

**Goal:** learn the one fact that makes all of Mathlib's limits legible — every limit statement is `Tendsto f l₁ l₂`, with the source and target filters doing the work that ε–δ, one-sided limits, and "for all sufficiently large `n`" used to do separately — and use it to prove the model sequence limits (`(1/2) ^ n → 0`, `1 / (n + 1) → 0`, `n / (n + 1) → 1`) by the algebra of limits, never by hand-rolled ε–N arguments.
**Time budget:** ~90 minutes (25 reading MIL §3.6 + §11.1, 40 writing `Day08.lean`, 25 note + `#check` tour).
**Resources:** [*Mathematics in Lean*](https://leanprover-community.github.io/mathematics_in_lean/C03_Logic.html#sequences-and-convergence) §3.6 (Sequences and Convergence) · MIL [ch. 11 §11.1 (Filters)](https://leanprover-community.github.io/mathematics_in_lean/C11_Topology.html) · [Mathlib phrasebook: Limit statements — `Tendsto` and `∀ᶠ`](https://leanprover-community.github.io/mathlib-phrasebook/Filters/Limit-statements___--Tendsto--and--______/) · `resources.md` §1.1 · Mathlib API docs for `Filter.Tendsto`, `atTop`, `Metric.tendsto_atTop`.
**Deliverable:** `lean/Ai4math/Day08.lean` compiles with `lake build`, zero `sorry`; `Tendsto` proofs for the constant sequence, `(1/2) ^ n`, `1 / (n + 1)`, `n / (n + 1)`, a squeeze-theorem proof, the ε–N characterization `Metric.tendsto_atTop`, and the one-paragraph map of filters as the unifying abstraction.

> **Curriculum correction (2026-12-07):** the curriculum says "MIL Analysis (sequences/limits)", but MIL v4.34.0 has no chapter called Analysis — the sequences material is §3.6 (Sequences and Convergence, inside the Logic chapter) and the filter machinery is ch. 11 §11.1; differential calculus is ch. 12 and is Day 10's unit. The note cites the chapters as they actually exist.

## Outline

1. The ε–N definition, and why it is a filter statement in disguise
2. The two model limits: `(1/2) ^ n → 0` and `1 / (n + 1) → 0`
3. The algebra of limits: sums, differences, and `n / (n + 1) → 1`
4. Divergence: `n → +∞`, and comparison with `atTop`
5. The squeeze theorem: `|sin n| / (n + 1) → 0`
6. `∀ᶠ`: "eventually" is the filter's quantifier
7. Uniqueness of limits, again — the same lemma as Day 6
8. One notion, four limits: source and target filters are the only moving parts
9. `#check` tour of the limits API
10. Exercises (3, with hints)
11. What "done" looks like + tomorrow

## Flowchart

```mermaid
flowchart TD
    A[Read MIL §3.6: ConvergesTo as ε–N] --> B[Read MIL §11.1: Tendsto is map f F ≤ G]
    B --> C[Internalize: ε–N is Tendsto u atTop 𝓝 a, unpacked]
    C --> D[Write constant + geometric limits: tendsto_const_nhds, tendsto_pow_atTop_nhds_zero_of_lt_one]
    D --> E[Write 1/(n+1) → 0: tendsto_one_div_add_atTop_nhds_zero_nat]
    E --> F[Write algebra: .add / .sub give n/(n+1) → 1 via 1 - 1/(n+1)]
    F --> G[Write divergence: tendsto_natCast_atTop_atTop + tendsto_atTop_mono]
    G --> H[Write squeeze: squeeze_zero with |sin n| ≤ 1]
    H --> I[Write Metric.tendsto_atTop iff + ∀ᶠ examples]
    I --> J[lake build Ai4math.Day08]
    J --> K{build passes, zero sorry?}
    K -->|no| L[Read the error: usually a filter name or a cast in the function]
    L --> D
    K -->|yes| M[Write the note: filters as the unifying abstraction]
    M --> N[Day 8 done: limits by algebra, ε–N on demand]
    N --> O[Day 9: Measure theory in Mathlib]
```

## 1. The ε–N definition, and why it is a filter statement in disguise

MIL §3.6 defines convergence of a sequence `s : ℕ → ℝ` to `a` exactly as an analyst would:

$$ \mathrm{ConvergesTo}\ s\ a := \forall \varepsilon > 0,\ \exists N,\ \forall n \ge N,\ |s_n - a| < \varepsilon $$

and then proves the constant sequence converges, sums of convergent sequences converge, and products of convergent sequences converge — all by hand, with `max Ns Nt` and the triangle inequality. It is honest work, and it is exactly the work Mathlib refuses to repeat. The filter version of the same definition is one line, and it is the line the whole library is built on:

$$ \mathrm{Tendsto}\ u\ \mathrm{atTop}\ (\mathcal{N}\ a) $$

The two are the same statement, and Mathlib proves it — `Metric.tendsto_atTop` is the ε–N characterization, not a new definition:

```lean
example {u : ℕ → ℝ} {a : ℝ} :
    Tendsto u atTop (𝓝 a) ↔ ∀ ε > 0, ∃ N, ∀ n ≥ N, dist (u n) a < ε :=
  Metric.tendsto_atTop
```

The `|u n - a|` form follows by `Real.dist_eq`, which is the bridge between the metric and the analyst's absolute value:

```lean
example {u : ℕ → ℝ} {a : ℝ} :
    Tendsto u atTop (𝓝 a) ↔ ∀ ε > 0, ∃ N, ∀ n ≥ N, |u n - a| < ε := by
  rw [Metric.tendsto_atTop]
  constructor
  · intro h ε hε
    obtain ⟨N, hN⟩ := h ε hε
    exact ⟨N, fun n hn => by
      have := hN n hn
      rwa [Real.dist_eq] at this⟩
  · intro h ε hε
    obtain ⟨N, hN⟩ := h ε hε
    exact ⟨N, fun n hn => by
      have := hN n hn
      rwa [Real.dist_eq]⟩
```

The point to internalize is not the proof of the equivalence — it is that after today, the ε–N form is something you *unpack to* when you need it, not something you *prove with*. The `Tendsto` form is the working form: it composes (`Tendsto.comp`), it has an algebra (`.add`, `.sub`, `.mul`), and it is the same statement for sequences, functions, one-sided limits, and limits at infinity. MIL §3.6 closes by observing that its proofs only ever used that `ℕ` is a linear order with `min` and `max` — the first hint that the domain is not the point. Day 6's §11.1 is the second hint, made explicit: abstract over the domain, the codomain, *and* the type of convergence, and what remains is a filter.

## 2. The two model limits: `(1/2) ^ n → 0` and `1 / (n + 1) → 0`

The constant sequence is the base case, and it is already a filter lemma:

```lean
theorem tendsto_const_seq (a : ℝ) :
    Tendsto (fun _ : ℕ => a) atTop (𝓝 a) :=
  tendsto_const_nhds
```

The two model null sequences are also library lemmas, not exercises. A geometric sequence with ratio in `[0, 1)` tends to `0`:

```lean
theorem tendsto_half_pow :
    Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
```

and `1 / (n + 1) → 0` is `tendsto_one_div_add_atTop_nhds_zero_nat`:

```lean
theorem tendsto_one_div_succ :
    Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat
```

Two things to notice. First, the `+ 1` in the denominator is load-bearing: `1 / n` is undefined at `n = 0`, and the `+ 1` version is the one the library states, because a sequence that is undefined at one point is not a sequence. Second, neither proof mentions ε. The ε–N work happened once, inside Mathlib, when these lemmas were proved; the rest of the library — and the rest of this series — consumes them as black boxes. This is the same division of labor as Day 6's continuity combinators: the library does the ε–δ once, you assemble combinators forever.

## 3. The algebra of limits: sums, differences, and `n / (n + 1) → 1`

MIL §3.6 proves `convergesTo_add` by hand: split ε in half, take `max Ns Nt`, triangle inequality. In Mathlib the same theorem is `Filter.Tendsto.add`, and the Day 8 version of the exercise is one application:

```lean
theorem tendsto_add_null :
    Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n + 1 / ((n : ℝ) + 1)) atTop (𝓝 0) := by
  simpa using tendsto_half_pow.add tendsto_one_div_succ
```

`.add` proves convergence to `0 + 0`, and the goal states `0`, so the goal has to be massaged into the shape the lemma produces — here `simpa` does it by simplifying `0 + 0` to `0`. The same pattern — massage the goal into the lemma's conclusion shape, then apply — recurs in every algebra-of-limits proof; it is the filter analogue of Day 6's "make the goal state explicit before rewriting" note. (A plain `rw` with `0 = 0 + 0` would also work here, but `rw` with `1 = 1 - 0` in the next proof would rewrite *every* `1` in the goal, including the ones inside the function — `simpa using` is the robust habit.)

The showcase is `n / (n + 1) → 1`. The direct route (divide numerator and denominator by `n`) is an ε–N argument in disguise. The filter route rewrites the sequence as `1 - 1 / (n + 1)` and lets `.sub` do the work:

```lean
theorem tendsto_div_succ :
    Tendsto (fun n : ℕ => (n : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 1) := by
  have hfun : (fun n : ℕ => (n : ℝ) / ((n : ℝ) + 1)) =
      fun n : ℕ => 1 - 1 / ((n : ℝ) + 1) := by
    funext n
    have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
    rw [eq_sub_iff_add_eq, ← add_div, div_self hn]
  rw [hfun]
  simpa using tendsto_const_nhds.sub tendsto_one_div_succ
```

The function equality is proved by moving the subtraction across (`eq_sub_iff_add_eq`), combining the two fractions over their common denominator (`← add_div`), and cancelling (`div_self hn`) — no `field_simp`, no leftover side goals. The `positivity` step discharges the side condition `(n : ℝ) + 1 ≠ 0`, a cast of a natural plus one. The lesson generalizes: when a limit looks like it needs division, rewrite first (here, `n / (n + 1) = 1 - 1 / (n + 1)`), and the limit algebra handles the rest. The same trick proves `n / (n + k) → 1` for any fixed `k`, and it is the shape of argument that will recur whenever a rational function appears in a limit.

## 4. Divergence: `n → +∞`, and comparison with `atTop`

Limits do not have to be finite. The identity sequence diverges to `+∞`, which is itself a `Tendsto` statement — the target filter is `atTop` instead of `𝓝 a`:

```lean
theorem tendsto_natCast_atTop :
    Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop
```

And `n ^ 2 + 3 * n → +∞` follows by comparison: it dominates `n`, and `tendsto_atTop_mono` lifts divergence along a pointwise inequality:

```lean
theorem tendsto_sq_add_atTop :
    Tendsto (fun n : ℕ => (n : ℝ) ^ 2 + 3 * n) atTop atTop := by
  apply tendsto_atTop_mono (fun n => ?_) tendsto_natCast_atTop
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  nlinarith [hn]
```

This is the filter version of the comparison test, and it is worth comparing with the `Tendsto.add` route: adding two divergent sequences is *not* a lemma (the sum of two things tending to `+∞` does tend to `+∞`, but only in an ordered additive monoid with the right lemmas — `Filter.Tendsto.atTop_add` exists, but the monotone comparison is the more robust habit, because it works for any dominating function, not just sums). The `nlinarith` call is doing `n ≤ n ^ 2 + 3 * n` from `0 ≤ n` — one line of arithmetic, not analysis.

## 5. The squeeze theorem: `|sin n| / (n + 1) → 0`

The squeeze theorem is `squeeze_zero`: if `0 ≤ f t` and `f t ≤ g t` pointwise, and `g → 0`, then `f → 0`. The example is `|sin n| / (n + 1)`, squeezed against the model null sequence `1 / (n + 1)` using `|sin n| ≤ 1`:

```lean
theorem tendsto_abs_sin_div_succ :
    Tendsto (fun n : ℕ => |Real.sin n| / ((n : ℝ) + 1)) atTop (𝓝 0) := by
  apply squeeze_zero (fun n => by positivity)
    (fun n => by
      have hn : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
      exact div_le_div_of_nonneg_right (Real.abs_sin_le_one n) hn)
    tendsto_one_div_succ
```

The only analysis in the proof is `Real.abs_sin_le_one`; everything else is order and division monotonicity. Note the shape of the argument: the hard analytic fact (`|sin| ≤ 1`) is a *bound*, and the limit machinery consumes bounds. This is the pattern that will matter most for the RLVR work in Phase 3: verifiers consume bounds, and the squeeze theorem is the formal version of "bounded times null is null". Keep it in mind when a reward needs to be shown to vanish.

## 6. `∀ᶠ`: "eventually" is the filter's quantifier

A filter is a family of "large" sets, and `∀ᶠ x in l, p x` says the set where `p` holds is large. Along `atTop`, "eventually" means "for all sufficiently large `n`":

```lean
example : ∀ᶠ n : ℕ in atTop, (0 : ℝ) < n :=
  (eventually_gt_atTop (0 : ℕ)).mono fun n hn => Nat.cast_pos.mpr hn
```

Note the type discipline here: `eventually_gt_atTop (0 : ℕ)` is a fact about `atTop` on `ℕ`, and the cast to `ℝ` has to be done explicitly with `Nat.cast_pos` — writing `eventually_gt_atTop 0` against the `ℝ`-valued goal fails, because the `atTop` in the goal is on `ℕ` while the `0 < ·` is on `ℝ`, and Lean will not guess the cast across the filter.

The bridge from `Tendsto` to `∀ᶠ` is `Metric.tendsto_atTop` again: a convergent sequence is eventually within `1` of its limit:

```lean
example {u : ℕ → ℝ} {a : ℝ} (h : Tendsto u atTop (𝓝 a)) :
    ∀ᶠ n in atTop, |u n - a| < 1 := by
  rw [Metric.tendsto_atTop] at h
  obtain ⟨N, hN⟩ := h 1 one_pos
  exact (eventually_ge_atTop N).mono fun n hn => by
    have := hN n hn
    rwa [Real.dist_eq] at this
```

`eventually_ge_atTop N` is the fact `{n | n ≥ N} ∈ atTop`, and `.mono` is monotonicity of "eventually" under implication — the filter analogue of "if `p` implies `q` eventually, and `p` holds eventually, then `q` holds eventually". The three notations — `∀ᶠ`, `∃ N, ∀ n ≥ N`, and `Tendsto` — are one idea in three costumes, and the proofs above translate between them freely. Day 9's measure theory will add a fourth costume, `μ.ae` ("almost everywhere"), which is the same quantifier with a different filter.

## 7. Uniqueness of limits, again — the same lemma as Day 6

Day 6 proved uniqueness via `tendsto_nhds_unique` for functions; the sequence version is the same lemma, the same line:

```lean
example {u : ℕ → ℝ} {a b : ℝ} (ha : Tendsto u atTop (𝓝 a))
    (hb : Tendsto u atTop (𝓝 b)) : a = b :=
  tendsto_nhds_unique ha hb
```

This is the payoff of the unification, stated as a fact rather than a slogan: one lemma, proved once for `Tendsto` into a `T2Space`, covers sequences, functions, one-sided limits, and every other instantiation. MIL §3.6's `convergesTo_unique` is a twenty-line ε–N argument; here it is an application. The `[T2Space ℝ]` hypothesis is doing the mathematical work — without Hausdorff, a sequence can converge to two points — and it is found by instance search, not passed by hand.

## 8. One notion, four limits: source and target filters are the only moving parts

The phrasebook's table, in four lines:

```lean
example (u : ℕ → ℝ) (x : ℝ) : Prop := Tendsto u atTop (𝓝 x)
example (f : ℝ → ℝ) (a L : ℝ) : Prop := Tendsto f (𝓝 a) (𝓝 L)
example (f : ℝ → ℝ) : Prop := Tendsto f atTop atTop
example (f : ℝ → ℝ) (a L : ℝ) : Prop := Tendsto f (𝓝[>] a) (𝓝 L)
```

Sequence convergence, function limit at a point, divergence to infinity, right-hand limit — four statements that in a textbook are four definitions, here four instantiations of one definition. The punctured limit `𝓝[≠] a` is the one that needs care: `Tendsto f (𝓝 a) (𝓝 L)` forces `f a = L`, because `𝓝 a` includes the point itself; the punctured filter `𝓝[≠] a` excludes it. Continuity at `a` is the unpunctured version, so it implies the punctured one by monotonicity in the source filter:

```lean
example (a : ℝ) : Tendsto (fun x : ℝ => x ^ 2) (𝓝[≠] a) (𝓝 (a ^ 2)) :=
  ((continuous_id.pow 2).tendsto a).mono_left nhdsWithin_le_nhds
```

`nhdsWithin_le_nhds : 𝓝[s] a ≤ 𝓝 a` is the filter inequality that says "the punctured neighborhood filter is finer than the neighborhood filter", and `.mono_left` is monotonicity of `Tendsto` in its source. The filter order `≤` is doing the work that "if it holds on a neighborhood it holds on a punctured neighborhood" does in prose. This is the last piece of Day 6's five-layer map to click into place: filters are not just a way to state limits, they are an order, and limit theorems are inequalities in that order.

## 9. `#check` tour of the limits API

The tail of `Day08.lean` prints the types behind the day's work. The ones to remember by name:

```lean
#check @Filter.Tendsto
#check @tendsto_const_nhds
#check @tendsto_pow_atTop_nhds_zero_of_lt_one
#check @tendsto_one_div_add_atTop_nhds_zero_nat
#check @Filter.Tendsto.add
#check @Filter.Tendsto.sub
#check @Filter.Tendsto.mul
#check @tendsto_natCast_atTop_atTop
#check @tendsto_atTop_mono
#check @squeeze_zero
#check @Metric.tendsto_atTop
#check @Real.dist_eq
#check @eventually_gt_atTop
#check @eventually_ge_atTop
#check @Filter.Eventually.mono
#check @tendsto_nhds_unique
#check @nhdsWithin_le_nhds
#check @Filter.Tendsto.mono_left
#check @Filter.Tendsto.comp
#check @tendsto_add_atTop_nat
#check @Filter.tendsto_def
```

Notes on the tour:

- `Filter.Tendsto` is the definition (`map f F ≤ G`); `Filter.tendsto_def` is its unfolding (`∀ s ∈ G, f ⁻¹' s ∈ F`) — the preimage characterization, the same shape as `continuous_def`.
- `tendsto_const_nhds` / `tendsto_pow_atTop_nhds_zero_of_lt_one` / `tendsto_one_div_add_atTop_nhds_zero_nat` are the model limits: consume them, don't reprove them.
- `Filter.Tendsto.add` / `.sub` / `.mul` are the algebra of limits; `.comp` is composition, and it is one lemma because `map` respects composition — the 512-lemma collapse from Day 6.
- `Metric.tendsto_atTop` is the ε–N unpacking; `Real.dist_eq` converts `dist` to `|· - ·|`.
- `eventually_gt_atTop` / `eventually_ge_atTop` are the `atTop` facts that make "for all sufficiently large `n`" a one-liner; `Filter.Eventually.mono` is implication under "eventually".
- `nhdsWithin_le_nhds` + `Filter.Tendsto.mono_left` is how a limit at `a` becomes a punctured limit at `a`.
- `tendsto_add_atTop_nat` is the shift lemma (`n ↦ n + k` tends to `atTop`): the tool for reindexing a sequence, and the reason `1 / (n + 1) → 0` could also have been proved by composing `1 / n → 0` with the shift.

## 10. Exercises

1. Prove `Tendsto (fun n : ℕ => (n : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 1)` by the same rewrite trick as `tendsto_div_succ` (`n / (n + 2) = 1 - 2 / (n + 2)`), using `tendsto_const_nhds.sub` and a `2 / (n + 2) → 0` lemma proved from `tendsto_one_div_succ` by `.const_mul` or by rewriting `2 / (n + 2) = 2 * (1 / (n + 2))`. *Hint: `Filter.Tendsto.const_mul` exists; the constant is `2`.*
2. Prove the squeeze theorem's other direction by hand: if `Tendsto u atTop (𝓝 0)` and `Tendsto v atTop (𝓝 0)` and `u n ≤ w n ≤ v n` for all `n`, then `Tendsto w atTop (𝓝 0)`. Do it once via `Metric.tendsto_atTop` and the ε–N definition (the MIL §3.6 way), and once via `tendsto_of_tendsto_of_tendsto_of_le_of_le` — then say in one sentence which proof you would actually use and why. *Hint: `tendsto_of_tendsto_of_tendsto_of_le_of_le` takes the two limits and the two inequalities, all eventually — `Filter.Eventually.of_forall` turns a `∀ n` fact into a `∀ᶠ` fact.*
3. Prove `Tendsto (fun n : ℕ => Real.sin n / n) atTop (𝓝 0)` — the Day 8 squeeze with the `+ 1` removed. *Hint: `Real.sin n / n` is undefined at `n = 0` as written, so the statement as stated is false in Lean's total-division sense only in the sense that `sin 0 / 0 = 0` — check what `1 / (0 : ℝ)` evaluates to, and decide whether the squeeze still goes through or whether you need `n + 1` after all. The answer is a fact about Lean's `x / 0 = 0` convention, not about analysis.*

Solutions go in `lean/Ai4math/Day08.lean`, below the Day 8 proofs, before you commit. If an exercise resists for more than 15 minutes, write down the goal state Lean shows you — that goal state *is* the question.

## 11. What "done" looks like

- `lake build Ai4math.Day08` passes with no errors and no `sorry` anywhere in `Ai4math/` (search the files for `sorry` — it must return nothing).
- You can state, in one sentence each: why `Tendsto u atTop (𝓝 a)` *is* the ε–N definition, not a replacement for it; why the algebra of limits means you never write an ε–N argument for a sum or a quotient; why `1 / (n + 1)` needs the `+ 1`; and what `𝓝[≠] a` buys that `𝓝 a` does not.
- You can point at the one proof in `Day08.lean` where a global theorem (`Continuous`) is read as a local one (`Tendsto`), and at the one proof where a filter inequality (`nhdsWithin_le_nhds`) does the work of a prose argument about punctured neighborhoods.

**Tomorrow (Day 9):** Measure theory in Mathlib — measurability of a simple function, and a note on where Mathlib's measure theory is thin.

## Troubleshooting

| Symptom | Fix |
|---|---|
| `tendsto_one_div_add_atTop_nhds_zero_nat` not found | The name is exact in Mathlib v4.36.0; if your checkout differs, the fallback is `tendsto_const_div_atTop_nhds_zero_nat 1` composed with `tendsto_add_atTop_nat 1` (`Tendsto.comp`), then `simp` to fix the cast `↑(n + 1) = ↑n + 1`. |
| `.add` / `.sub` proves `0 + 0` / `1 - 0`, goal states `0` / `1` | Don't `rw` with `0 = 0 + 0` or `1 = 1 - 0` — `rw` rewrites *every* occurrence, including the `1`s inside the function. Use `simpa using ...` and let `simp` normalize the target. |
| `field_simp` leaves a side goal `(n : ℝ) + 1 ≠ 0` | Discharge it before `field_simp` with `have hn : ((n : ℝ) + 1) ≠ 0 := by positivity`, or avoid `field_simp` entirely: `rw [eq_sub_iff_add_eq, ← add_div, div_self hn]` proves `n / (n + 1) = 1 - 1 / (n + 1)` with no leftover goals. |
| `squeeze_zero` argument order wrong | It takes the lower bound (`0 ≤ f`), then the upper bound (`f ≤ g`), then the limit of `g` — in that order, as three explicit arguments. |
| `Metric.tendsto_atTop` gives `dist`, goal wants `|·|` | `rw [Real.dist_eq]` converts `dist x y` to `|x - y|`; do it inside the `have` after obtaining the bound, not on the `Tendsto` hypothesis itself. |
| `𝓝[>]` / `𝓝[≠]` notation unknown | They are scoped notation in the `Topology` namespace — `open Topology` (or `open scoped Topology`) is required, same as Day 6. |
| `∀ᶠ` notation unknown | It lives in the `Filter` namespace — `open Filter` is required. |
| `tendsto_nhds_unique` needs `[T2Space X]` | For `ℝ` the instance is found automatically; the example must still typecheck against the `ℝ` instance chain — if it fails, the ambient type is not `ℝ`. |
