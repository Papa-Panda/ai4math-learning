# Day 10 — Differentiation & integration

**Goal:** learn the three layers — `HasDerivAt` (derivative at a point, value named), `DifferentiableAt` / `Differentiable` (existence, value forgotten), `deriv` (the total derivative function, `0` where the function is not differentiable) — differentiate a polynomial both by combinators and by `simp`, and locate the fundamental theorem of calculus in Mathlib in both directions, computing one concrete integral through FTC-2.
**Time budget:** ~90 minutes (25 reading MIL ch. 12 §12.1 + ch. 13 §13.1, 40 writing `Day10.lean`, 25 note + `#check` tour).
**Resources:** [*Mathematics in Lean*](https://leanprover-community.github.io/mathematics_in_lean/C12_Differential_Calculus.html) ch. 12 §12.1 (Elementary Differential Calculus) · MIL ch. 13 §13.1 (Elementary Integration, the two FTC statements) · `resources.md` §1.1 · Mathlib API docs for `HasDerivAt`, `deriv`, `intervalIntegral.integral_deriv_eq_sub`.
**Deliverable:** `lean/Ai4math/Day10.lean` compiles with `lake build`, zero `sorry`; `HasDerivAt` / `deriv` of `3 * x ^ 3 + 2 * x - 5` proved by combinators, the power rule and its `simp` form, the `deriv = 0` junk-value convention stated, FTC-1 (`Continuous.deriv_integral`) and FTC-2 (`intervalIntegral.integral_deriv_eq_sub` and its `HasDerivAt` form) located, and `∫ x in 0..1, (9 * x ^ 2 + 2) = 5` computed through FTC-2.

> **Curriculum note (2026-12-09):** the curriculum says "MIL Analysis (differentiation)", but MIL v4.34.0 has no chapter called Analysis — differential calculus is ch. 12 (§12.1 elementary, §12.2 normed spaces), and the elementary-integration / FTC material is ch. 13 §13.1, before the measure theory of §13.2 (Day 9) and the Bochner integral of §13.3. The note cites the chapters as they actually exist. Also note the FTC naming split in Mathlib v4.36.0: FTC-1's continuous form is `Continuous.deriv_integral` (root namespace, in `Mathlib/MeasureTheory/Integral/IntervalIntegral/FundThmCalculus.lean`), while FTC-2 lives in the `intervalIntegral` namespace. And `Day10.lean` uses targeted imports (the derivative combinator files, the FTC file, `Mathlib.Tactic.FunProp`) instead of `import Mathlib` — the first day to do so; everything in the note is checked against exactly those imports.

## Outline

1. `HasDerivAt`: the derivative at a point, with the value named
2. A cubic by combinators: `const_mul`, `add`, `sub_const`, and where `ring` enters
3. `DifferentiableAt` / `Differentiable`: existence with the value forgotten, and `fun_prop`
4. `deriv`: the total function, uniqueness, and the `0` junk value
5. The `simp` route: derivative rules as simp lemmas
6. FTC-1: differentiate an integral (`Continuous.deriv_integral`)
7. FTC-2: integrate a derivative (`integral_deriv_eq_sub`, `integral_eq_sub_of_hasDerivAt`)
8. The concrete integral: `∫ x in 0..1, (9 * x ^ 2 + 2) = 5`
9. What the hypotheses are really saying: `[[a, b]]`, `IntervalIntegrable`, totality again
10. `#check` tour of the differentiation / FTC API
11. Exercises (3, with hints)
12. What "done" looks like + tomorrow

## Flowchart

```mermaid
flowchart TD
    A[Read MIL ch. 12 §12.1: HasDerivAt vs DifferentiableAt vs deriv] --> B[Power rule: hasDerivAt_pow, cast n to ℝ explicit]
    B --> C[Cubic by combinators: const_mul, add, sub_const]
    C --> D[convert + ring: combinator value 3 * 3 * x^2 + 2 * 1 vs stated 9 * x^2 + 2]
    D --> E[Forget the value: DifferentiableAt, Differentiable via fun_prop]
    E --> F[deriv: HasDerivAt.deriv, uniqueness, deriv = 0 where not differentiable]
    F --> G[simp route: deriv x^5 at 6 in one tactic]
    G --> H[Read MIL ch. 13 §13.1: the two FTC statements]
    H --> I[FTC-1: Continuous.deriv_integral, differentiate the indefinite integral]
    I --> J[FTC-2: integral_deriv_eq_sub and integral_eq_sub_of_hasDerivAt]
    J --> K[Concrete integral: antiderivative 3x^3 + 2x, continuity gives IntervalIntegrable]
    K --> L[lake build Ai4math.Day10]
    L --> M{build passes, zero sorry?}
    M -->|no| N[Read the error: usually a combinator value shape or a namespace]
    N --> C
    M -->|yes| O[Write the note: totality, junk values, integrability side conditions]
    O --> P[Day 10 done: differentiation and integration are inverse, with hypotheses named]
    P --> Q[Day 11: Probability-flavoured formalization]
```

## 1. `HasDerivAt`: the derivative at a point, with the value named

MIL §12.1 starts from the distinction an analyst makes without thinking: the derivative of $f$ at a point, versus the derivative function. Mathlib's first notion is `HasDerivAt f f' x` — a *proposition* with three explicit arguments: the function, the claimed derivative value, and the point. Underneath, it is the Fréchet derivative specialized to one dimension (`HasFDerivAt` with the continuous linear map `smulRight 1 f'`), i.e. the little-o statement $f(x') = f(x) + (x' - x) f' + o(x' - x)$ as $x' \to x$; §12.2 develops that general form. For today, the working content is the API: atoms plus combinators.

The two atoms a polynomial needs are the identity and the power rule:

```lean
theorem hasDerivAt_id_day10 (x : ℝ) : HasDerivAt (fun x : ℝ => x) 1 x :=
  hasDerivAt_id' x

theorem hasDerivAt_pow_day10 (n : ℕ) (x : ℝ) :
    HasDerivAt (fun x : ℝ => x ^ n) ((n : ℝ) * x ^ (n - 1)) x :=
  hasDerivAt_pow n x
```

Two details to internalize. First, the cast: the exponent `n` is a natural number, the derivative value `(n : ℝ) * x ^ (n - 1)` casts it into `ℝ`, and the `n - 1` in the exponent is natural subtraction — for `n = 0` the statement reads `HasDerivAt (fun x => x ^ 0) (0 * x ^ 0) x`, which is true and useless in exactly the way total definitions are. Second, `hasDerivAt_id'` is the `fun x => x` form; `hasDerivAt_id` is the `id` form. The prime marks the lambda version, a naming pattern that recurs across the derivative API.

## 2. A cubic by combinators: `const_mul`, `add`, `sub_const`, and where `ring` enters

The day's polynomial is $3x^3 + 2x - 5$, with derivative $9x^2 + 2$. Built from the atoms:

```lean
theorem hasDerivAt_cubic (x : ℝ) :
    HasDerivAt (fun x : ℝ => 3 * x ^ 3 + 2 * x - 5) (9 * x ^ 2 + 2) x := by
  have h1 : HasDerivAt (fun x : ℝ => 3 * x ^ 3) (3 * (3 * x ^ 2)) x := by
    simpa using (hasDerivAt_pow 3 x).const_mul (3 : ℝ)
  have h2 : HasDerivAt (fun x : ℝ => 2 * x) (2 * 1) x :=
    (hasDerivAt_id' x).const_mul (2 : ℝ)
  have h3 := (h1.add h2).sub_const (5 : ℝ)
  convert h3 using 1
  ring
```

Read the proof as a term with one tactic seam. `HasDerivAt.const_mul` takes the constant first, then the `HasDerivAt` proof — `(hasDerivAt_pow 3 x).const_mul (3 : ℝ)` — and produces derivative value `3 * (3 * x ^ (3 - 1))`, which `simpa` normalizes to the stated `3 * (3 * x ^ 2)`. `.add` adds both the functions and the derivative values; `.sub_const` subtracts a constant function and leaves the derivative value untouched. What the combinators produce is therefore the *unsimplified* value $3 \cdot (3x^2) + 2 \cdot 1$, while the theorem states $9x^2 + 2$. Those are equal by `ring`, not by definition, so the last two lines are `convert h3 using 1` (reduce to the equality of derivative values) and `ring`.

That seam is the general shape of combinator proofs: the combinators are exact about *existence* and literal about *values*, and one algebraic normalization step at the end reconciles the literal value with the human one. Stating `h1` and `h2` with their literal values (`3 * (3 * x ^ 2)`, `2 * 1`) rather than the simplified ones is what keeps each step a one-liner — fight the combinators on value shape and every step becomes a `convert`.

## 3. `DifferentiableAt` / `Differentiable`: existence with the value forgotten, and `fun_prop`

`DifferentiableAt ℝ f x` is `∃ f', HasDerivAt f f' x` — the value existentially quantified away. The projection is one dot:

```lean
theorem differentiableAt_cubic (x : ℝ) :
    DifferentiableAt ℝ (fun x : ℝ => 3 * x ^ 3 + 2 * x - 5) x :=
  (hasDerivAt_cubic x).differentiableAt
```

And `Differentiable ℝ f` is differentiability at every point. For a polynomial, neither needs the combinator proof at all:

```lean
theorem differentiable_cubic :
    Differentiable ℝ (fun x : ℝ => 3 * x ^ 3 + 2 * x - 5) := by
  fun_prop
```

`fun_prop` is the automation for exactly this class of goal — `Continuous`, `Differentiable`, `Measurable` of a function built from known components — and it discharges the whole cubic because every component (`x ^ 3`, constant multiples, sums) has a registered `fun_prop` lemma. The division of labor to remember: use `fun_prop` (or `continuity`) when only *existence* is needed, combinators when the *value* is needed, and `simp` (§5) when the value is needed and the function is simple enough for the simp set. FTC-2 in §8 needs both kinds at once, which is why the day builds both.

## 4. `deriv`: the total function, uniqueness, and the `0` junk value

`deriv f : ℝ → ℝ` is defined for *every* `f`, differentiable or not. On the domain where the derivative exists, its value is forced by uniqueness:

```lean
theorem hasDerivAt_unique_day10 {f : ℝ → ℝ} {a b x : ℝ}
    (ha : HasDerivAt f a x) (hb : HasDerivAt f b x) : a = b :=
  ha.unique hb

theorem deriv_cubic (x : ℝ) :
    deriv (fun x : ℝ => 3 * x ^ 3 + 2 * x - 5) x = 9 * x ^ 2 + 2 :=
  (hasDerivAt_cubic x).deriv
```

`HasDerivAt.deriv` is the bridge: a `HasDerivAt f a x` proof *is* a proof that `deriv f x = a`. Off the domain, the convention is the one Day 9 met twice — totality with a junk value:

```lean
theorem deriv_eq_zero_of_not_differentiable {f : ℝ → ℝ} {x : ℝ}
    (h : ¬ DifferentiableAt ℝ f x) : deriv f x = 0 :=
  deriv_zero_of_not_differentiableAt h
```

A measure is defined on all sets (outer-measure infimum), the Bochner integral is `0` for non-integrable functions, and `deriv f x` is `0` where `f` is not differentiable. Same design, third instance: you never carry a hypothesis just to *write* the expression, and every lemma that computes with it carries the hypothesis instead. The practical consequence is identical too — a `deriv f x = 0` conclusion is ambiguous between "the derivative is zero" and "there is no derivative", and only the hypotheses in context disambiguate. When a formalization produces a suspicious `0`, check which side of the convention you are on before checking the algebra.

## 5. The `simp` route: derivative rules as simp lemmas

MIL §12.1 notes that `simp` computes simple derivatives directly, because the derivative rules are registered as simp lemmas:

```lean
theorem deriv_pow_five_at_six : deriv (fun x : ℝ => x ^ 5) 6 = 5 * 6 ^ 4 := by
  simp

theorem deriv_pow_day10 (n : ℕ) (x : ℝ) :
    deriv (fun x : ℝ => x ^ n) x = (n : ℝ) * x ^ (n - 1) :=
  deriv_pow_field n
```

`deriv_pow_field` is the general power rule for `deriv` (itself proved by `simp` in Mathlib). The `simp` route is the fastest way to a `deriv` *value* for an elementary function, and the most fragile: it succeeds exactly when the simp set covers every component, and its failure mode is a partially-simplified goal rather than an error. The combinator route (§2) is verbose and always available. Knowing both, and which one a given goal wants, is most of the practical skill here — `simp` first for a value, combinators when `simp` stalls, `fun_prop` when only existence matters.

## 6. FTC-1: differentiate an integral (`Continuous.deriv_integral`)

MIL §13.1 states the two parts of the fundamental theorem in simplified form, before any measure theory: integration inverts differentiation, and integrals of derivatives are antiderivative differences. In Mathlib v4.36.0 both live in `Mathlib/MeasureTheory/Integral/IntervalIntegral/FundThmCalculus.lean`, and the continuous form of FTC-1 is a root-namespace theorem on `Continuous`:

```lean
theorem ftc1_continuous {f : ℝ → ℝ} (hf : Continuous f) (a b : ℝ) :
    deriv (fun u => ∫ x : ℝ in a..u, f x) b = f b :=
  hf.deriv_integral f a b
```

Note the argument order: `Continuous.deriv_integral (f) (hf) (a b)` — the function is explicit, so the dot-notation form is `hf.deriv_integral f a b`, with `f` repeated. The `HasDerivAt` form underneath it is `Continuous.integral_hasStrictDerivAt`, which gives strict differentiability of the indefinite integral; the day's concrete instance:

```lean
theorem hasDerivAt_integral_poly (b : ℝ) :
    HasDerivAt (fun u => ∫ x : ℝ in (0 : ℝ)..u, (9 * x ^ 2 + 2))
      (9 * b ^ 2 + 2) b := by
  have hf : Continuous (fun x : ℝ => 9 * x ^ 2 + 2) := by fun_prop
  exact (hf.integral_hasStrictDerivAt 0 b).hasDerivAt
```

The general FTC-1 in the same file is much stronger — `intervalIntegral.integral_hasDerivAt_right` needs only interval-integrability plus continuity *at the endpoint*, and the `of_tendsto_ae` variants replace continuity at the endpoint by an ae limit of the integrand. The continuous form is the one to reach for first; the general forms are there when the integrand is merely integrable, which for research-level integrands is most of the time.

## 7. FTC-2: integrate a derivative (`integral_deriv_eq_sub`, `integral_eq_sub_of_hasDerivAt`)

FTC-2 comes in two forms, and choosing between them is the day's main practical lesson. The `deriv` form:

```lean
theorem ftc2 {f : ℝ → ℝ} {a b : ℝ}
    (hderiv : ∀ x ∈ [[a, b]], DifferentiableAt ℝ f x)
    (hint : IntervalIntegrable (deriv f) volume a b) :
    ∫ y in a..b, deriv f y = f b - f a :=
  integral_deriv_eq_sub hderiv hint
```

and the `HasDerivAt` form, where the derivative function `f'` is named explicitly:

```lean
theorem ftc2_hasDerivAt {f f' : ℝ → ℝ} {a b : ℝ}
    (hderiv : ∀ x ∈ [[a, b]], HasDerivAt f (f' x) x)
    (hint : IntervalIntegrable f' volume a b) :
    ∫ y in a..b, f' y = f b - f a :=
  integral_eq_sub_of_hasDerivAt hderiv hint
```

Both are in the `intervalIntegral` namespace (opened in `Day10.lean`, hence the unqualified names in the proofs; the `#check` tour uses the qualified ones). The difference that matters: in the `deriv` form, the integrability hypothesis is about `deriv f`, a function you may not have a closed form for; in the `HasDerivAt` form, it is about `f'`, the function you named — for a polynomial, a polynomial, whose continuity gives integrability immediately. Whenever you know the derivative as a function, the `HasDerivAt` form is the usable one. The `deriv` form is for when differentiability is known abstractly and `deriv f` integrability comes from somewhere else (a `C^1` hypothesis, say — see `integral_deriv_of_contDiffOn_Icc` in the same file).

## 8. The concrete integral: `∫ x in 0..1, (9 * x ^ 2 + 2) = 5`

The deliverable's computation, through FTC-2 with antiderivative $3x^3 + 2x$:

```lean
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
```

Three ingredients, each from an earlier section: the `HasDerivAt` input is §2's combinator proof (the interval hypothesis `x ∈ [[0, 1]]` is introduced and discarded — the polynomial has its derivative everywhere, so the hypothesis is free); `IntervalIntegrable` is §3's existence automation one level down (`Continuous.intervalIntegrable` plus `fun_prop`); and the conclusion `h : ∫ x in 0..1, (9 * x ^ 2 + 2) = (3 * 1 ^ 3 + 2 * 1) - (3 * 0 ^ 3 + 2 * 0)` is closed by `norm_num` and `linarith`. No integral table was consulted: FTC-2 plus a named antiderivative *is* the computation. (Mathlib does have the table — `integral_id`, `integral_pow` and friends in `Mathlib/Analysis/SpecialFunctions/Integrals/Basic.lean` — but the point of the day is that the theorem, not the table, is the load-bearing piece.)

The roundtrip closes the loop: FTC-1 applied to the same integrand returns it,

```lean
theorem ftc_roundtrip_poly (b : ℝ) :
    deriv (fun u => ∫ x : ℝ in (0 : ℝ)..u, (9 * x ^ 2 + 2)) b =
      9 * b ^ 2 + 2 :=
  (hasDerivAt_integral_poly b).deriv
```

— differentiation and integration inverse to each other on the nose for polynomials, with every hypothesis discharged by name.

## 9. What the hypotheses are really saying: `[[a, b]]`, `IntervalIntegrable`, totality again

Three pieces of notation carry hypotheses that are easy to misread:

- **`[[a, b]]`** is `Set.uIcc a b`, the *unordered* interval from `min a b` to `max a b` (scoped `Interval` notation, brought in by `open scoped Interval`). FTC-2 is stated for `a` and `b` in either order, matching the interval integral `∫ x in a..b, f x`, which is itself defined for either order (negated when `b < a`). The hypothesis `∀ x ∈ [[a, b]], ...` is therefore not "on the ordered interval $[a, b]$ " — it is on the segment, whichever endpoint is left.
- **`IntervalIntegrable f' volume a b`** is integrability on both `Ioc a b` and `Ioc b a` against Lebesgue measure `volume` — again order-free. It is a real hypothesis, not a formality: a derivative need not be Lebesgue integrable (the classical examples built from $x^2 \sin(1/x^2)$ near zero), and FTC-2 without it is false in this form. For continuous `f'` it is free (`Continuous.intervalIntegrable`); in general it is the side condition you re-prove at every use site, exactly as Day 9's totality discussion predicted.
- **The integral is total.** `∫ x in a..b, f x` is `0` when `f` is not interval-integrable, just as `deriv f x` is `0` where `f` is not differentiable and `μ s` is the outer-measure infimum for non-measurable `s`. The whole analysis library is built on this convention, and FTC is where all three instances meet in one statement: total integral, total derivative, hypotheses carrying the real content. Reading a Mathlib analysis statement means reading the hypotheses first and the equation second.

## 10. `#check` tour of the differentiation / FTC API

The tail of `Day10.lean` prints the types behind the day's work. The ones to remember by name:

```lean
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
```

Notes on the tour:

- `HasDerivAt` / `DifferentiableAt` / `Differentiable` / `deriv` are the three layers: value named, existence, total function.
- `hasDerivAt_id'` / `hasDerivAt_pow` are the polynomial atoms; `HasDerivAt.const_mul` / `.add` / `.sub_const` are the combinators, literal about values.
- `HasDerivAt.differentiableAt` forgets the value; `HasDerivAt.deriv` converts to the total function; `HasDerivAt.unique` is why that conversion is well-defined.
- `deriv_pow_field` is the `deriv` power rule; `deriv_zero_of_not_differentiableAt` is the junk-value convention.
- `Continuous.deriv_integral` is FTC-1 (continuous form, root namespace); `Continuous.integral_hasStrictDerivAt` is the strict `HasDerivAt` form under it.
- `intervalIntegral.integral_deriv_eq_sub` is FTC-2 in `deriv` form; `intervalIntegral.integral_eq_sub_of_hasDerivAt` is FTC-2 with the derivative named — the usable form when you know `f'`.
- `IntervalIntegrable` is the side condition; `Continuous.intervalIntegrable` discharges it for continuous integrands.

## 11. Exercises

1. Differentiate a quotient-free composite: prove `HasDerivAt (fun x : ℝ => (x ^ 2 + 1) ^ 3) (3 * (x ^ 2 + 1) ^ 2 * (2 * x)) x` by combinators. *Hint: `HasDerivAt.pow` for the outer power, `.add_const` (or `.add` with `hasDerivAt_const`) for `x ^ 2 + 1`; expect the same `convert ... using 1; ring` seam as §2, and decide in advance which value shape you will state for the inner `have`.*
2. Compute `∫ x : ℝ in (0 : ℝ)..2, (3 * x ^ 2) = 8` through FTC-2, then again by locating the integral-table lemma for `x ^ 2` (`integral_pow` in `Mathlib/Analysis/SpecialFunctions/Integrals/Basic.lean`). *Hint: the antiderivative is `x ^ 3` and `hasDerivAt_pow 3 x` is the whole `hderiv` input after a `simpa`; for the table route, check what normal form `integral_pow` states the answer in and what `norm_num` needs to close it. Then say in one sentence which proof you would maintain in a codebase and why.*
3. Find the gap: FTC-2's `deriv` form needs `IntervalIntegrable (deriv f) volume a b`. Give an `f : ℝ → ℝ` differentiable everywhere on `[[0, 1]]` whose derivative is not interval-integrable there, or prove none exists. *Hint: the classical example is built from $x^2 \sin(1/x^2)$ near $0$; the question is whether you can formalize the non-integrability, or only state it. If the formalization resists for 15 minutes, write down the exact `IntervalIntegrable` unfolding (`IntegrableOn` on `Ioc 0 1`) and where the estimate stalls — that stall is the answer, and it is the same "integrability side condition" cost §9 names.*

Solutions go in `lean/Ai4math/Day10.lean`, below the Day 10 proofs, before you commit. If an exercise resists for more than 15 minutes, write down the goal state Lean shows you — that goal state *is* the question.

## 12. What "done" looks like

- `lake build Ai4math.Day10` passes with no errors and no `sorry` anywhere in `Ai4math/` (search the files for `sorry` — it must return nothing).
- You can state, in one sentence each: the difference between `HasDerivAt`, `DifferentiableAt`, and `deriv`; why combinator proofs end with a `convert` + `ring` seam; when to use `simp`, combinators, and `fun_prop` respectively; and why FTC-2's `HasDerivAt` form is usually the usable one.
- You can point at the two FTC statements by name and file — `Continuous.deriv_integral` and `intervalIntegral.integral_deriv_eq_sub` in `Mathlib/MeasureTheory/Integral/IntervalIntegral/FundThmCalculus.lean` — and say what `[[a, b]]` and `IntervalIntegrable` are really assuming.

**Tomorrow (Day 11):** Probability-flavoured formalization — the `IsProbabilityMeasure` API tour and where Mathlib's probability layer sits relative to MIL (which has no probability chapter).

## Troubleshooting

| Symptom | Fix |
|---|---|
| `HasDerivAt.const_mul` argument order wrong | It takes the constant first, then the proof: `(hasDerivAt_pow 3 x).const_mul (3 : ℝ)`, not the other way. |
| Combinator value does not match the stated derivative | That is the normal seam, not an error: state intermediate `have`s with the literal combinator values (`3 * (3 * x ^ 2)`, `2 * 1`) and finish with `convert h using 1; ring`. |
| `hasDerivAt_id` does not match a `fun x => x` goal | Use `hasDerivAt_id'` (prime = lambda form); `hasDerivAt_id` is about `id`. |
| `deriv` computation returns `0` unexpectedly | Check differentiability first: `deriv f x = 0` is also the junk value where `f` is not differentiable (`deriv_zero_of_not_differentiableAt`). The hypotheses, not the equation, say which `0` you have. |
| `simp` only partially computes a `deriv` | The simp set covers elementary components; a stalled goal means some component has no simp lemma. Switch to combinators for that component, or state the `HasDerivAt` and use `.deriv`. |
| `fun_prop` fails on a `Differentiable` goal | Some component lacks a `fun_prop` lemma (division needs a nonzero side goal, for instance). Prove that component by combinators and feed it back, or drop to `DifferentiableAt` with explicit hypotheses. |
| `integral_deriv_eq_sub` unknown identifier | It is in the `intervalIntegral` namespace: write `intervalIntegral.integral_deriv_eq_sub` or `open intervalIntegral`. FTC-1's `Continuous.deriv_integral` is root namespace — the two FTCs do not share a namespace. |
| `[[a, b]]` fails to parse | It is scoped `Interval` notation for `Set.uIcc a b`: `open scoped Interval` is required, and `open intervalIntegral` does not bring it. `Day10.lean` opens it explicitly on its own line. |
| `IntervalIntegrable` side goal will not close | For a continuous integrand it is `Continuous.intervalIntegrable` + `fun_prop`/`continuity`. If the integrand is merely a derivative, the hypothesis is real mathematics, not automation — see §9 and Exercise 3. |
| `∫ x in a..b, f x` notation unknown | It needs `open intervalIntegral` (and `MeasureTheory` for `volume`); the indefinite-integral form `∫ x : ℝ in a..u, f x` additionally needs the type ascription when `u` is a bound variable. |
