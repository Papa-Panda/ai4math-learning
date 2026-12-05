/-
  Day 06 — Topology in Mathlib (MIL ch. 11).

  The deliverable: `Continuous` of `x ↦ x ^ 2` (built from the
  continuity combinators, never from ε–δ), the open/closed basics on `ℝ`,
  and a first look at how Mathlib organizes topology: `TopologicalSpace`
  as a typeclass, `𝓝 x` as the neighborhood filter, `Continuous` as
  "preimages of opens are open", and `Tendsto` as the single notion of
  limit behind all 64 kinds of limit in MIL's introduction.
-/
import Mathlib

open Set Filter Topology

/-! ## Continuity of `x ↦ x ^ 2`, from the combinators -/

/-- The headline proof: `x ↦ x ^ 2` is continuous, as one combinator
application. `continuous_id` is continuity of the identity, and
`Continuous.pow` lifts continuity through `· ^ n`. No ε–δ anywhere. -/
theorem continuous_sq : Continuous fun x : ℝ => x ^ 2 :=
  continuous_id.pow 2

/-- A polynomial is continuous for the same reason: addition and
multiplication preserve continuity, constants are continuous. -/
theorem continuous_sq_add : Continuous fun x : ℝ => x ^ 2 + 3 * x :=
  (continuous_id.pow 2).add (continuous_const.mul continuous_id)

/-- Continuity at a point is continuity restricted to one `x`; in
Mathlib it is *defined* as a `Tendsto` statement, so the two lines
below are the same theorem in two notations. -/
theorem continuousAt_sq (x : ℝ) : ContinuousAt (fun x : ℝ => x ^ 2) x :=
  continuous_sq.continuousAt

theorem tendsto_sq (x : ℝ) :
    Tendsto (fun x : ℝ => x ^ 2) (𝓝 x) (𝓝 (x ^ 2)) :=
  continuous_sq.continuousAt

/-! ## `Continuous` means "preimages of opens are open" -/

/-- `continuous_def` is the definition unpacked: a map is continuous
iff every preimage of an open set is open. The proof below is the
definition used in the forward direction — and it is why the Day 5
preimage calculus matters: preimages commute with everything, so
continuity proofs are usually preimage proofs. -/
example : Continuous (fun x : ℝ => x ^ 2) ↔
    ∀ s, IsOpen s → IsOpen ((fun x : ℝ => x ^ 2) ⁻¹' s) :=
  continuous_def

/-- The same fact as an application: the preimage of any open set
under `x ↦ x ^ 2` is open. -/
example (s : Set ℝ) (hs : IsOpen s) :
    IsOpen ((fun x : ℝ => x ^ 2) ⁻¹' s) :=
  continuous_sq.isOpen_preimage s hs

/-! ## Open and closed basics on `ℝ` -/

/-- The open/closed axioms, as MIL §11.3.1 states them: `univ` and `∅`
are open, arbitrary unions of opens are open, finite intersections
of opens are open. -/
example : IsOpen (univ : Set ℝ) := isOpen_univ

example : IsOpen (∅ : Set ℝ) := isOpen_empty

example {ι : Type*} {s : ι → Set ℝ} (hs : ∀ i, IsOpen (s i)) :
    IsOpen (⋃ i, s i) :=
  isOpen_iUnion hs

example {ι : Type*} [Fintype ι] {s : ι → Set ℝ} (hs : ∀ i, IsOpen (s i)) :
    IsOpen (⋂ i, s i) :=
  isOpen_iInter_of_finite hs

/-- Open intervals are open, closed intervals are closed. These are
the two facts that connect the abstract axioms to the real line. -/
example : IsOpen (Ioo (0 : ℝ) 1) := isOpen_Ioo

example : IsClosed (Icc (0 : ℝ) 1) := isClosed_Icc

/-- The positive half-line is open, because `0 < x` is a strict
inequality between two continuous functions. `isOpen_lt` is the
workhorse: openness of a set defined by `<` follows from continuity
of the two sides. -/
theorem isOpen_pos : IsOpen {x : ℝ | 0 < x} :=
  isOpen_lt continuous_const continuous_id

/-- The non-positive half-line is closed, for the dual reason: `≤`
between continuous functions cuts out a closed set. -/
theorem isClosed_nonpos : IsClosed {x : ℝ | x ≤ 0} :=
  isClosed_le continuous_id continuous_const

/-- Closed is "complement is open", and the two half-lines above are
complements of each other — the same fact seen from both sides. Note
the complement is *not* definitionally `{x | 0 < x}`: `IsOpen sᶜ`
must first be transported across the set equality, proved by `ext`
and `simp` with `not_le`. -/
theorem isOpen_pos_of_isClosed : IsOpen {x : ℝ | 0 < x} := by
  have h : {x : ℝ | 0 < x} = {x : ℝ | x ≤ 0}ᶜ := by
    ext x
    simp only [mem_compl_iff, mem_setOf_eq, not_le]
  rw [h]
  exact isClosed_nonpos.isOpen_compl

/-- A singleton is closed (but not open, in `ℝ`): the `T1` separation
fact that makes limits of sequences unique — see the `T2Space`
example in the `#check` tour. -/
example : IsClosed ({0} : Set ℝ) := isClosed_singleton

/-! ## How Mathlib organizes topology: the one-paragraph map -/

/- The layers, bottom to top (MIL ch. 11):
   1. Sets (Day 5): `Set α` is `α → Prop`.
   2. Filters (§11.1): a filter is a "sufficiently large" family of
      sets; `𝓝 x` is the filter of neighborhoods of `x`, `atTop` the
      filter of large naturals, `μ.ae` the filter of almost-everywhere
      sets. One `Tendsto` replaces 64 kinds of limit and 512
      composition lemmas, because `Filter.map` is monotone and
      respects composition.
   3. Topological spaces (§11.3): a `TopologicalSpace X` is a
      typeclass carrying `IsOpen`; equivalently, a neighborhood
      function `𝓝 : X → Filter X` satisfying `pure x ≤ 𝓝 x` and the
      idempotence condition of §11.3.1. Continuity is
      `TopologicalSpace.coinduced f T_X ≤ T_Y`, and `induced` /
      `coinduced` form a Galois connection — the same shape as the
      image/preimage Galois connection of Day 5.
   4. Metric spaces (§11.2) sit *between* filters and topological
      spaces: a metric gives a uniformity gives a topology. The
      topology forgets the distances and keeps only the opens — which
      is why topological spaces are more functorial than metric
      spaces (quotients, arbitrary products, induced/coinduced
      topologies all exist).
   5. Separation (§11.3.2): `T2Space` (Hausdorff) is the class that
      buys unique limits; `T3Space`/`RegularSpace` buys closed
      neighborhood bases. -/

/-- Uniqueness of limits needs Hausdorff; without `T2Space` a sequence
can converge to two different points, and `Tendsto` cannot tell them
apart. -/
example [T2Space ℝ] {u : ℕ → ℝ} {a b : ℝ} (ha : Tendsto u atTop (𝓝 a))
    (hb : Tendsto u atTop (𝓝 b)) : a = b :=
  tendsto_nhds_unique ha hb

/-! ## `#check` tour of the topology API -/

#check @Continuous
#check @ContinuousAt
#check @continuous_def
#check @continuous_id
#check @Continuous.pow
#check @Continuous.add
#check @Continuous.mul
#check @continuous_const
#check @Continuous.isOpen_preimage
#check @IsOpen.preimage
#check @Continuous.continuousAt
#check @IsOpen
#check @IsClosed
#check @isOpen_univ
#check @isOpen_empty
#check @isOpen_iUnion
#check @isOpen_iInter_of_finite
#check @isOpen_Ioo
#check @isClosed_Icc
#check @isOpen_lt
#check @isClosed_le
#check @IsClosed.isOpen_compl
#check @isClosed_singleton
#check @TopologicalSpace
#check @TopologicalSpace.induced
#check @TopologicalSpace.coinduced
#check @coinduced_le_iff_le_induced
#check @continuous_iff_coinduced_le
#check @nhds
#check @Filter.Tendsto
#check @tendsto_nhds_unique
#check @mem_nhds_iff
#check @nhds_basis_opens'
