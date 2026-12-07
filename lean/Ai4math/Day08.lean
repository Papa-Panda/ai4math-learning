/-
  Day 08 — Sequences, limits, filters (MIL §3.6 + ch. 11 §11.1).

  The deliverable: `Tendsto` proofs for sequences — the constant
  sequence, `(1/2) ^ n → 0`, `1 / (n + 1) → 0`, `n / (n + 1) → 1`,
  the algebra of limits, the squeeze theorem, and the ε–N
  characterization `Metric.tendsto_atTop` — plus a note on filters as
  the unifying abstraction: one `Tendsto` for every kind of limit.
-/
import Mathlib

open Set Filter Topology

/-! ## The constant sequence and the two model limits -/

/-- The constant sequence converges to its constant value. -/
theorem tendsto_const_seq (a : ℝ) :
    Tendsto (fun _ : ℕ => a) atTop (𝓝 a) :=
  tendsto_const_nhds

/-- `(1 / 2) ^ n → 0`: a geometric sequence with ratio in `[0, 1)`. -/
theorem tendsto_half_pow :
    Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

/-- `1 / (n + 1) → 0`. -/
theorem tendsto_one_div_succ :
    Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

/-! ## The algebra of limits -/

/-- Sums of null sequences are null. -/
theorem tendsto_add_null :
    Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n + 1 / ((n : ℝ) + 1)) atTop (𝓝 0) := by
  simpa using tendsto_half_pow.add tendsto_one_div_succ

/-- `n / (n + 1) → 1`, proved by rewriting as `1 - 1 / (n + 1)` and
using the algebra of limits — no ε–N argument anywhere. -/
theorem tendsto_div_succ :
    Tendsto (fun n : ℕ => (n : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 1) := by
  have hfun : (fun n : ℕ => (n : ℝ) / ((n : ℝ) + 1)) =
      fun n : ℕ => 1 - 1 / ((n : ℝ) + 1) := by
    funext n
    have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
    rw [eq_sub_iff_add_eq, ← add_div, div_self hn]
  rw [hfun]
  simpa using tendsto_const_nhds.sub tendsto_one_div_succ

/-! ## Divergence to `+∞` -/

/-- The identity sequence diverges to `+∞`. -/
theorem tendsto_natCast_atTop :
    Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop

/-- `n ^ 2 + 3 * n → +∞`, by comparison with `n` itself. -/
theorem tendsto_sq_add_atTop :
    Tendsto (fun n : ℕ => (n : ℝ) ^ 2 + 3 * n) atTop atTop := by
  refine tendsto_atTop_mono (fun n => ?_) tendsto_natCast_atTop
  have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  nlinarith [hn]

/-! ## The squeeze theorem -/

/-- `|sin n| / (n + 1) → 0` by squeezing against `1 / (n + 1)`. -/
theorem tendsto_abs_sin_div_succ :
    Tendsto (fun n : ℕ => |Real.sin n| / ((n : ℝ) + 1)) atTop (𝓝 0) := by
  apply squeeze_zero (fun n => by positivity)
    (fun n => by
      have hn : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
      exact div_le_div_of_nonneg_right (Real.abs_sin_le_one n) hn)
    tendsto_one_div_succ

/-! ## The ε–N characterization, and `∀ᶠ` -/

/-- In a metric space, `Tendsto u atTop (𝓝 a)` is exactly the ε–N
definition: for every `ε > 0` there is `N` with `dist (u n) a < ε`
for all `n ≥ N`. The filter statement *is* the ε–N statement, with
the quantifiers packaged as `∀ᶠ n in atTop`. -/
example {u : ℕ → ℝ} {a : ℝ} :
    Tendsto u atTop (𝓝 a) ↔ ∀ ε > 0, ∃ N, ∀ n ≥ N, dist (u n) a < ε :=
  Metric.tendsto_atTop

/-- The same characterization with `|u n - a|` in place of `dist`,
via `Real.dist_eq`. -/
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

/-- "Eventually" along `atTop` means "for all sufficiently large `n`":
every natural number is eventually positive. -/
example : ∀ᶠ n : ℕ in atTop, (0 : ℝ) < n :=
  (eventually_gt_atTop (0 : ℕ)).mono fun n hn => Nat.cast_pos.mpr hn

/-- A sequence that converges to `a` is eventually within `1` of `a`. -/
example {u : ℕ → ℝ} {a : ℝ} (h : Tendsto u atTop (𝓝 a)) :
    ∀ᶠ n in atTop, |u n - a| < 1 := by
  rw [Metric.tendsto_atTop] at h
  obtain ⟨N, hN⟩ := h 1 one_pos
  exact (eventually_ge_atTop N).mono fun n hn => by
    have := hN n hn
    rwa [Real.dist_eq] at this

/-! ## Uniqueness of limits -/

/-- In `ℝ` (a `T2Space`), a sequence has at most one limit — the
one-line proof is `tendsto_nhds_unique`, the same lemma as Day 6. -/
example {u : ℕ → ℝ} {a b : ℝ} (ha : Tendsto u atTop (𝓝 a))
    (hb : Tendsto u atTop (𝓝 b)) : a = b :=
  tendsto_nhds_unique ha hb

/-! ## `Tendsto` is one notion: the same statement, four filters -/

/-- One definition, four limits. The source and target filters are
the only things that change; the proof methods above are the same. -/
example (u : ℕ → ℝ) (x : ℝ) : Prop := Tendsto u atTop (𝓝 x)
example (f : ℝ → ℝ) (a L : ℝ) : Prop := Tendsto f (𝓝 a) (𝓝 L)
example (f : ℝ → ℝ) : Prop := Tendsto f atTop atTop
example (f : ℝ → ℝ) (a L : ℝ) : Prop := Tendsto f (𝓝[>] a) (𝓝 L)

/-- A punctured limit does not see the value at the point: `x ↦ x ^ 2`
tends to `a ^ 2` as `x → a` from either side, punctured or not. -/
example (a : ℝ) : Tendsto (fun x : ℝ => x ^ 2) (𝓝[≠] a) (𝓝 (a ^ 2)) :=
  ((continuous_id.pow 2).tendsto a).mono_left nhdsWithin_le_nhds

/-! ## `#check` tour of the limits API -/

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
