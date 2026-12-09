/-
  Day 10 — Differentiation & integration (MIL ch. 12 §12.1 + ch. 13).

  The deliverable: `HasDerivAt` / `deriv` of polynomials, proved two
  ways (combinators and `simp`), the `deriv`-is-total convention
  (`deriv` is `0` where the function is not differentiable), and the
  fundamental theorem of calculus located in Mathlib in both
  directions — FTC-1 (`Continuous.deriv_integral`) and FTC-2
  (`intervalIntegral.integral_deriv_eq_sub`) — with a concrete
  polynomial integral computed through FTC-2.
-/
-- Targeted imports instead of `import Mathlib`: the derivative
-- combinators, the FTC file, and `fun_prop`. Everything below is
-- checked against exactly these.
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FunProp

open Set Filter Topology MeasureTheory intervalIntegral

open scoped Interval

/-! ## `HasDerivAt`: the derivative at a point, with the value named -/

/-- The identity has derivative `1` everywhere. -/
theorem hasDerivAt_id_day10 (x : ℝ) : HasDerivAt (fun x : ℝ => x) 1 x :=
  hasDerivAt_id' x

/-- `x ^ n` has derivative `n * x ^ (n - 1)` at `x`: the power rule,
with the cast `(n : ℝ)` explicit. -/
theorem hasDerivAt_pow_day10 (n : ℕ) (x : ℝ) :
    HasDerivAt (fun x : ℝ => x ^ n) ((n : ℝ) * x ^ (n - 1)) x :=
  hasDerivAt_pow n x

/-- A cubic polynomial, differentiated by combinators:
`3 * x ^ 3` via `const_mul`, `2 * x` via `const_mul` on the identity,
then `.add`, then `.sub` of a constant. The stated derivative value
is the one the combinators produce, simplified by `ring_nf`-free
`convert` + `ring` only where the shapes differ. -/
theorem hasDerivAt_cubic (x : ℝ) :
    HasDerivAt (fun x : ℝ => 3 * x ^ 3 + 2 * x - 5) (9 * x ^ 2 + 2) x := by
  have h1 : HasDerivAt (fun x : ℝ => 3 * x ^ 3) (3 * (3 * x ^ 2)) x := by
    simpa using (hasDerivAt_pow 3 x).const_mul (3 : ℝ)
  have h2 : HasDerivAt (fun x : ℝ => 2 * x) (2 * 1) x :=
    (hasDerivAt_id' x).const_mul (2 : ℝ)
  have h3 := (h1.add h2).sub_const (5 : ℝ)
  convert h3 using 1
  ring

/-- Differentiability is `HasDerivAt` with the value forgotten:
`DifferentiableAt ℝ f x` is `∃ f', HasDerivAt f f' x`. -/
theorem differentiableAt_cubic (x : ℝ) :
    DifferentiableAt ℝ (fun x : ℝ => 3 * x ^ 3 + 2 * x - 5) x :=
  (hasDerivAt_cubic x).differentiableAt

/-- The same polynomial is differentiable everywhere; `fun_prop`
discharges the whole goal because every component is a polynomial
operation. -/
theorem differentiable_cubic :
    Differentiable ℝ (fun x : ℝ => 3 * x ^ 3 + 2 * x - 5) := by
  fun_prop

/-! ## `deriv`: the total derivative function, `0` off its domain -/

/-- From `HasDerivAt` to `deriv`: if the derivative at `x` is `a`,
then `deriv f x = a`. This is `HasDerivAt.deriv`. -/
theorem deriv_cubic (x : ℝ) :
    deriv (fun x : ℝ => 3 * x ^ 3 + 2 * x - 5) x = 9 * x ^ 2 + 2 :=
  (hasDerivAt_cubic x).deriv

/-- `deriv` of a pure power, at a point: `deriv_pow_field`. -/
theorem deriv_pow_day10 (n : ℕ) (x : ℝ) :
    deriv (fun x : ℝ => x ^ n) x = (n : ℝ) * x ^ (n - 1) :=
  deriv_pow_field n

/-- The `simp` route to the same computation (MIL §12.1's example
shape): the simplifier knows the derivative rules as simp lemmas. -/
theorem deriv_pow_five_at_six : deriv (fun x : ℝ => x ^ 5) 6 = 5 * 6 ^ 4 := by
  simp

/-- The totality convention: where `f` is not differentiable,
`deriv f x` is defined to be `0`. The hypothesis is a negation, and
the conclusion is a junk value — the same design as Day 9's total
measure and total Bochner integral. -/
theorem deriv_eq_zero_of_not_differentiable {f : ℝ → ℝ} {x : ℝ}
    (h : ¬ DifferentiableAt ℝ f x) : deriv f x = 0 :=
  deriv_zero_of_not_differentiableAt h

/-- Uniqueness is what makes `deriv` well-defined on its real domain:
two `HasDerivAt` values at the same point are equal. -/
theorem hasDerivAt_unique_day10 {f : ℝ → ℝ} {a b x : ℝ}
    (ha : HasDerivAt f a x) (hb : HasDerivAt f b x) : a = b :=
  ha.unique hb

/-! ## FTC-1: differentiate an integral -/

/-- **FTC-1, continuous form** (`Continuous.deriv_integral`): if `f`
is continuous, the derivative of `u ↦ ∫ x in a..u, f x` at `b` is
`f b`. Located in
`Mathlib/MeasureTheory/Integral/IntervalIntegral/FundThmCalculus.lean`. -/
theorem ftc1_continuous {f : ℝ → ℝ} (hf : Continuous f) (a b : ℝ) :
    deriv (fun u => ∫ x : ℝ in a..u, f x) b = f b :=
  hf.deriv_integral f a b

/-- FTC-1 as a `HasDerivAt`, for a concrete integrand: the integral
of the cubic's derivative integrand `9 * x ^ 2 + 2` from `0` has
derivative `9 * b ^ 2 + 2` at `b`. Continuity is by `fun_prop`. -/
theorem hasDerivAt_integral_poly (b : ℝ) :
    HasDerivAt (fun u => ∫ x : ℝ in (0 : ℝ)..u, (9 * x ^ 2 + 2))
      (9 * b ^ 2 + 2) b := by
  have hf : Continuous (fun x : ℝ => 9 * x ^ 2 + 2) := by fun_prop
  exact (hf.integral_hasStrictDerivAt 0 b).hasDerivAt

/-! ## FTC-2: integrate a derivative -/

/-- **FTC-2** (`intervalIntegral.integral_deriv_eq_sub`): if `f` is
differentiable at every point of `[[a, b]]` (the unordered interval
`uIcc a b`) and `deriv f` is interval-integrable, then
`∫ y in a..b, deriv f y = f b - f a`. The integrability hypothesis is
not automatic in general — it is the price of the total integral. -/
theorem ftc2 {f : ℝ → ℝ} {a b : ℝ}
    (hderiv : ∀ x ∈ [[a, b]], DifferentiableAt ℝ f x)
    (hint : IntervalIntegrable (deriv f) volume a b) :
    ∫ y in a..b, deriv f y = f b - f a :=
  integral_deriv_eq_sub hderiv hint

/-- The `HasDerivAt` form of FTC-2
(`intervalIntegral.integral_eq_sub_of_hasDerivAt`): name the
derivative function `f'` explicitly and the integral is over `f'`,
not over `deriv f`. For polynomials this is the usable form, because
`f'` is a polynomial whose continuity gives integrability for free. -/
theorem ftc2_hasDerivAt {f f' : ℝ → ℝ} {a b : ℝ}
    (hderiv : ∀ x ∈ [[a, b]], HasDerivAt f (f' x) x)
    (hint : IntervalIntegrable f' volume a b) :
    ∫ y in a..b, f' y = f b - f a :=
  integral_eq_sub_of_hasDerivAt hderiv hint

/-- The day's concrete integral, through FTC-2: `∫ x in 0..1,
(9 * x ^ 2 + 2) = 5`, because an antiderivative is `3 * x ^ 3 + 2 * x`
and `3 + 2 - 0 = 5`. No integral table, no `norm_num` extension —
just `hasDerivAt_cubic`-shaped input plus continuity of the
integrand for `IntervalIntegrable`. -/
theorem integral_poly_zero_one :
    ∫ x : ℝ in (0 : ℝ)..1, (9 * x ^ 2 + 2) = 5 := by
  have hderiv : ∀ x ∈ [[(0 : ℝ), 1]],
      HasDerivAt (fun x : ℝ => 3 * x ^ 3 + 2 * x) (9 * x ^ 2 + 2) x := by
    intro x _
    have h1 : HasDerivAt (fun x : ℝ => 3 * x ^ 3) (3 * (3 * x ^ 2)) x := by
      simpa using (hasDerivAt_pow 3 x).const_mul (3 : ℝ)
    have h2 : HasDerivAt (fun x : ℝ => 2 * x) (2 * 1) x :=
      (hasDerivAt_id' x).const_mul (2 : ℝ)
    convert h1.add h2 using 1
    ring
  have hint : IntervalIntegrable (fun x : ℝ => 9 * x ^ 2 + 2) volume 0 1 := by
    apply Continuous.intervalIntegrable
    fun_prop
  have h := integral_eq_sub_of_hasDerivAt hderiv hint
  norm_num at h ⊢
  linarith

/-- The two FTCs compose on polynomials: differentiating the
indefinite integral of `9 * x ^ 2 + 2` returns the integrand (FTC-1),
and the definite integral is the antiderivative difference (FTC-2) —
the same polynomial on both sides of the bridge. -/
theorem ftc_roundtrip_poly (b : ℝ) :
    deriv (fun u => ∫ x : ℝ in (0 : ℝ)..u, (9 * x ^ 2 + 2)) b =
      9 * b ^ 2 + 2 :=
  (hasDerivAt_integral_poly b).deriv

/-! ## `#check` tour -/

#check @HasDerivAt
#check @DifferentiableAt
#check @Differentiable
#check @deriv
#check @hasDerivAt_id'
#check @hasDerivAt_pow
#check @HasDerivAt.const_mul
#check @HasDerivAt.add
#check @HasDerivAt.sub_const
#check @HasDerivAt.differentiableAt
#check @HasDerivAt.deriv
#check @HasDerivAt.unique
#check @deriv_pow_field
#check @deriv_zero_of_not_differentiableAt
#check @Continuous.deriv_integral
#check @Continuous.integral_hasStrictDerivAt
#check @intervalIntegral.integral_deriv_eq_sub
#check @intervalIntegral.integral_eq_sub_of_hasDerivAt
#check @IntervalIntegrable
#check @Continuous.intervalIntegrable
