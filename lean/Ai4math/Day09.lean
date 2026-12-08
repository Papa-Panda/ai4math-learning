/-
  Day 09 — Measure theory in Mathlib (MIL ch. 13 §13.2).

  The deliverable: measurability of a simple function — the indicator
  of a measurable set, built as a `SimpleFunc` via `piecewise`, proved
  measurable, its fibers identified as measurable sets, its `lintegral`
  computed as the measure of the set — plus a note on where Mathlib's
  measure theory is thin: the `Measurable` vs `AEStronglyMeasurable`
  split, and what the library does and does not yet cover.
-/
import Mathlib

open Set Filter Topology MeasureTheory

open scoped ENNReal

/-! ## Measurable spaces: the σ-algebra -/

variable {α : Type*} [MeasurableSpace α]

example : MeasurableSet (∅ : Set α) :=
  MeasurableSet.empty

example : MeasurableSet (univ : Set α) :=
  MeasurableSet.univ

example {s : Set α} (hs : MeasurableSet s) : MeasurableSet sᶜ :=
  hs.compl

variable {ι : Type*} [Encodable ι]

example {f : ι → Set α} (h : ∀ b, MeasurableSet (f b)) :
    MeasurableSet (⋃ b, f b) :=
  MeasurableSet.iUnion h

example {f : ι → Set α} (h : ∀ b, MeasurableSet (f b)) :
    MeasurableSet (⋂ b, f b) :=
  MeasurableSet.iInter h

/-! ## Measures: outer measures, countable additivity -/

variable {μ : Measure α}

example (s : Set α) :
    μ s = ⨅ (t : Set α) (_ : s ⊆ t) (_ : MeasurableSet t), μ t :=
  measure_eq_iInf s

example (s : ι → Set α) : μ (⋃ i, s i) ≤ ∑' i, μ (s i) :=
  measure_iUnion_le s

example {f : ℕ → Set α} (hmeas : ∀ i, MeasurableSet (f i))
    (hdis : Pairwise (Function.onFun Disjoint f)) :
    μ (⋃ i, f i) = ∑' i, μ (f i) :=
  measure_iUnion hdis hmeas

/-! ## Almost everywhere: the fourth `∀ᶠ` -/

example {P : α → Prop} : (∀ᵐ x ∂μ, P x) ↔ ∀ᶠ x in ae μ, P x :=
  Iff.rfl

example {μ : Measure α} [IsProbabilityMeasure μ] : μ univ = 1 :=
  IsProbabilityMeasure.measure_univ

/-! ## Simple functions: the indicator -/

/-- The indicator of a measurable set, as a simple function into `ℝ≥0∞`:
`1` on `s`, `0` off it. Built with `SimpleFunc.piecewise` so that
measurability is by construction, not by proof. -/
noncomputable def indicatorSF {α : Type*} [MeasurableSpace α] (s : Set α)
    (hs : MeasurableSet s) : SimpleFunc α ℝ≥0∞ :=
  SimpleFunc.piecewise s hs (SimpleFunc.const α 1) (SimpleFunc.const α 0)

-- Pointwise values: `1` on `s`, `0` off it.
-- (`open Classical in` supplies the decidability instance for the `if`,
-- scoped to this statement; a `/-- -/` doc comment cannot precede it.)
open Classical in
theorem indicatorSF_apply {α : Type*} [MeasurableSpace α] {s : Set α}
    (hs : MeasurableSet s) (a : α) :
    indicatorSF s hs a = if a ∈ s then 1 else 0 := by
  simp [indicatorSF, SimpleFunc.piecewise_apply]

/-- As a plain function, the simple-function indicator is `Set.indicator`. -/
theorem coe_indicatorSF {α : Type*} [MeasurableSpace α] {s : Set α}
    (hs : MeasurableSet s) :
    ⇑(indicatorSF s hs) = Set.indicator s (1 : α → ℝ≥0∞) := by
  funext a
  by_cases ha : a ∈ s <;> simp [indicatorSF_apply hs, ha]

/-- The fiber over `1` is exactly `s`: the simple function "knows" the set. -/
theorem indicatorSF_preimage_one {α : Type*} [MeasurableSpace α] {s : Set α}
    (hs : MeasurableSet s) : (indicatorSF s hs) ⁻¹' {1} = s := by
  ext a
  by_cases ha : a ∈ s <;> simp [indicatorSF_apply hs, ha]

/-- Every fiber of a simple function is a measurable set — part of the
definition of `SimpleFunc`, not a theorem to prove. -/
theorem measurableSet_fiber_indicatorSF {α : Type*} [MeasurableSpace α] {s : Set α}
    (hs : MeasurableSet s) :
    MeasurableSet ((indicatorSF s hs) ⁻¹' {1}) :=
  (indicatorSF s hs).measurableSet_fiber 1

/-- Every simple function is measurable — the defining property, one line. -/
theorem measurable_of_simpleFunc {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (f : SimpleFunc α β) : Measurable f :=
  f.measurable

/-- In particular, the indicator simple function is measurable. -/
theorem measurable_indicatorSF {α : Type*} [MeasurableSpace α] {s : Set α}
    (hs : MeasurableSet s) : Measurable (indicatorSF s hs) :=
  (indicatorSF s hs).measurable

/-- A simple function takes only finitely many values. -/
theorem indicatorSF_finite_range {α : Type*} [MeasurableSpace α] {s : Set α}
    (hs : MeasurableSet s) : (Set.range (indicatorSF s hs)).Finite :=
  (indicatorSF s hs).finite_range

/-- The `lintegral` of the indicator is the measure of the set — the
computation that makes simple functions the atoms of integration. -/
theorem lintegral_indicatorSF {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {s : Set α} (hs : MeasurableSet s) :
    ∫⁻ a, indicatorSF s hs a ∂μ = μ s := by
  rw [coe_indicatorSF hs]
  exact lintegral_indicator_one hs

/-- The total mass is the sum of the measures of the fibers — the finite
additivity that the `lintegral` of a simple function is built on. -/
theorem sum_range_measure_indicatorSF {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {s : Set α} (hs : MeasurableSet s) :
    (∑ y ∈ (indicatorSF s hs).range, μ ((indicatorSF s hs) ⁻¹' {y})) = μ univ :=
  SimpleFunc.sum_range_measure_preimage_singleton (indicatorSF s hs) μ

/-! ## Measurable vs ae strongly measurable -/

/-- On `ℝ`, measurability implies ae strong measurability — but only
because `ℝ` is second countable. The bridge is not free: it costs
`PseudoMetrizableSpace` + `SecondCountableTopology` +
`OpensMeasurableSpace`, and it is the step that makes a measurable
function Bochner-integrable. -/
example {f : α → ℝ} (hf : Measurable f) : AEStronglyMeasurable f μ :=
  hf.aestronglyMeasurable

/-! ## `#check` tour -/

#check @MeasurableSpace
#check @MeasurableSet
#check @MeasureTheory.Measure
#check @SimpleFunc
#check @SimpleFunc.measurable
#check @SimpleFunc.measurableSet_fiber
#check @SimpleFunc.piecewise
#check @SimpleFunc.const
#check @SimpleFunc.finite_range
#check @SimpleFunc.sum_range_measure_preimage_singleton
#check @MeasureTheory.lintegral_indicator_one
#check @MeasureTheory.ae
#check @Measurable.aestronglyMeasurable
#check @AEStronglyMeasurable
#check @IsProbabilityMeasure
#check @measure_eq_iInf
#check @measure_iUnion_le
#check @measure_iUnion
#check @MeasureTheory.lintegral
