# Day 06 — Topology in Mathlib

**Goal:** learn the one fact that makes all of Mathlib's topology legible — `Continuous f` means preimages of open sets are open, and underneath that, a topology is a neighborhood filter `𝓝 x` attached to each point — and use it to prove `x ↦ x ^ 2` continuous without ever writing ε–δ.
**Time budget:** ~90 minutes (30 reading MIL ch. 11, §§11.1 and 11.3, 35 writing `Day06.lean`, 25 note + `#check` tour).
**Resources:** [*Mathematics in Lean*](https://leanprover-community.github.io/mathematics_in_lean/C11_Topology.html) ch. 11 (Topology) · `resources.md` §1.1 · Mathlib API docs for `TopologicalSpace`, `Continuous`, `Filter`.
**Deliverable:** `lean/Ai4math/Day06.lean` compiles with `lake build`, zero `sorry`; `Continuous (fun x : ℝ => x ^ 2)` proved by combinators, the open/closed basics on `ℝ` proved from `isOpen_lt` / `isClosed_le`, and the one-paragraph map of how Mathlib layers sets → filters → topological spaces.

## Outline

1. Why filters exist: 64 kinds of limit, 512 composition lemmas, one `Tendsto`
2. `Continuous` of `x ↦ x ^ 2`, from the combinators
3. `Continuous` means preimages of opens are open — and why that makes Day 5 load-bearing
4. Open/closed basics: the axioms, intervals, half-lines
5. Closed is "complement is open": the two half-lines as one fact
6. How Mathlib organizes topology: the five-layer map
7. Separation: why `T2Space` is what buys unique limits
8. `#check` tour of the topology API
9. Exercises (3, with hints)
10. What "done" looks like + tomorrow

## Flowchart

```mermaid
flowchart TD
    A[Read MIL ch. 11 intro + §11.1 Filters] --> B[Internalize: one Tendsto replaces 64 kinds of limit]
    B --> C[Read §11.3.1: Continuous is preimages of opens are open]
    C --> D[Write continuous_sq: continuous_id.pow 2]
    D --> E[Write polynomial continuity: Continuous.add / .mul / continuous_const]
    E --> F[Write ContinuousAt / Tendsto versions: continuity at a point is a limit]
    F --> G[Write open/closed basics: axioms, Ioo/Icc, isOpen_lt, isClosed_le]
    G --> H[Check the complement duality: IsClosed.isOpen_compl]
    H --> I[lake build Ai4math.Day06]
    I --> J{build passes, zero sorry?}
    J -->|no| K[Read the error: usually a combinator argument order or a set-builder mismatch]
    K --> D
    J -->|yes| L[Write the note: the five-layer map of Mathlib topology]
    L --> M[Day 6 done: continuity by combinators, opens/closeds in hand]
    M --> N[Day 7: Week 1 retro — the formalization detail tax]
```

## 1. Why filters exist: 64 kinds of limit, 512 composition lemmas, one `Tendsto`

MIL ch. 11 opens with a counting argument, and it is the whole justification for the chapter. Let `f : ℝ → ℝ`. The limit of `f x` as `x` approaches `x₀`, as `x` approaches `x₀` from the right or left, as `x` approaches `+∞` — with `x₀` itself allowed or excluded, with rational `x` only — is at least eight ways for `x` to approach something, and the same variety on the codomain side, giving 64 kinds of limit statements before sequences even enter. Limits compose, and each composition involves three "tends to" notions, each instantiable in eight ways: 512 lemmas, "a lot to have to add to a library".

A filter is Bourbaki's answer: make the notion of "sameness" between all those limit statements fully explicit. A filter `F : Filter X` is a collection of sets of `X` — the "sufficiently large" sets — closed under supersets and finite intersections, containing `univ`. The examples to hold in mind:

- `atTop : Filter ℕ`, the sets containing `{ n | n ≥ N }` for some `N` — "very large numbers".
- `𝓝 x`, the neighborhoods of `x` — "points very close to `x`".
- `μ.ae`, the sets whose complement has `μ`-measure zero — "almost everywhere".

With `Filter.map f` (pushforward: `V ∈ map f F ↔ f ⁻¹' V ∈ F`, definitionally) and the order `G ≤ H ↔ ∀ V ∈ H, V ∈ G`, every limit is one statement:

$$ \mathrm{Tendsto}\ f\ F\ G := \mathrm{map}\ f\ F \le G $$

and composition is one lemma, because `map` is monotone and respects composition — `map m' (map m f) = map (m' ∘ m) f`. The 512 lemmas collapse into the algebra of `map`. Two further connections worth naming now, because they recur all series: `map`/`comap` form a Galois connection (`Filter.map_le_iff_le_comap`), the same shape as the image/preimage Galois connection of Day 5 — and `map f (𝓟 s) = 𝓟 (f '' s)`, so pushforward of filters generalizes direct image of sets.

## 2. `Continuous` of `x ↦ x ^ 2`, from the combinators

The headline proof is one combinator application. `continuous_id` says the identity is continuous; `Continuous.pow` lifts continuity through `· ^ n`:

```lean
theorem continuous_sq : Continuous fun x : ℝ => x ^ 2 :=
  continuous_id.pow 2
```

No ε–δ, no `Metric` — the topology on `ℝ` is already in the typeclass instance, and the proof is assembly of library lemmas. The same pattern scales to any polynomial, because addition, multiplication, and constants all preserve continuity:

```lean
theorem continuous_sq_add : Continuous fun x : ℝ => x ^ 2 + 3 * x :=
  (continuous_id.pow 2).add (continuous_const.mul continuous_id)
```

Read the second proof as a parse tree: `continuous_id.pow 2` proves `x ^ 2` continuous, `continuous_const.mul continuous_id` proves `3 * x` continuous, and `.add` joins them. Every continuity proof in Mathlib looks like this — a tree of combinators whose leaves are `continuous_id`, `continuous_const`, and the named continuous functions (`Real.continuous_exp`, `Real.continuous_sin`, …). When a continuity goal resists, the fix is almost never a manual ε–δ argument; it is finding the right combinator, or `fun_prop` / `continuity` to assemble the tree automatically. (Day 12's tactic deep dive will compare those two tactics on the same goals.)

Continuity at a point is the same theorem localized. In Mathlib it is *defined* as a `Tendsto` statement, so the two lines below are one theorem in two notations — `ContinuousAt f x` is `Tendsto f (𝓝 x) (𝓝 (f x))`, definitionally:

```lean
theorem continuousAt_sq (x : ℝ) : ContinuousAt (fun x : ℝ => x ^ 2) x :=
  continuous_sq.continuousAt

theorem tendsto_sq (x : ℝ) :
    Tendsto (fun x : ℝ => x ^ 2) (𝓝 x) (𝓝 (x ^ 2)) :=
  continuous_sq.continuousAt
```

This is the payoff of §1: the statement `lim_{x → x₀} x ^ 2 = x₀ ^ 2` is not a separate ε–δ lemma. It is the global continuity theorem, read through the definition of `ContinuousAt`. The filter machinery earns its keep exactly here — one notion of limit, one proof, all the instantiations free.

## 3. `Continuous` means preimages of opens are open — and why that makes Day 5 load-bearing

MIL §11.3.1 gives the definition in its open-set form: a function between topological spaces is continuous if all preimages of open sets are open. In Lean:

```lean
example : Continuous (fun x : ℝ => x ^ 2) ↔
    ∀ s, IsOpen s → IsOpen ((fun x : ℝ => x ^ 2) ⁻¹' s) :=
  continuous_def
```

And as an application, the preimage of any open set under squaring is open:

```lean
example (s : Set ℝ) (hs : IsOpen s) :
    IsOpen ((fun x : ℝ => x ^ 2) ⁻¹' s) :=
  continuous_sq.isOpen_preimage s hs
```

Two things to notice. First, this is where Day 5 stops being an exercise and starts being infrastructure: preimages commute with `∩`, `∪`, `\\`, indexed unions and intersections — all by `rfl`, because preimage is composition. Continuity proofs are usually preimage proofs, and preimage proofs are cheap precisely because of the Day 5 fact that the image side is the hard one and the preimage side is free. Second, the definition is stated with `IsOpen`, but Mathlib thinks in neighborhoods: `ContinuousAt f x ↔ map f (𝓝 x) ≤ 𝓝 (f x)` is `Iff.rfl`, and `s ∈ 𝓝 x ↔ ∃ t, t ⊆ s ∧ IsOpen t ∧ x ∈ t` (`mem_nhds_iff`) is the bridge between the two views. A set is a neighborhood of `x` iff it contains an open set containing `x`. Keep both views available: open sets for the axioms, neighborhoods for the arguments about "close enough".

## 4. Open/closed basics: the axioms, intervals, half-lines

The open-set axioms, as MIL §11.3.1 states them — `univ` and `∅` are open, arbitrary unions of opens are open, finite intersections of opens are open:

```lean
example : IsOpen (univ : Set ℝ) := isOpen_univ

example : IsOpen (∅ : Set ℝ) := isOpen_empty

example {ι : Type*} {s : ι → Set ℝ} (hs : ∀ i, IsOpen (s i)) :
    IsOpen (⋃ i, s i) :=
  isOpen_iUnion hs

example {ι : Type*} [Fintype ι] {s : ι → Set ℝ} (hs : ∀ i, IsOpen (s i)) :
    IsOpen (⋂ i, s i) :=
  isOpen_iInter_of_finite hs
```

The asymmetry in the last two is the content: unions are unrestricted, intersections need finiteness. The standard counterexample — `⋂ n, (-1/n, 1/n) = {0}`, an infinite intersection of opens that is not open — is the reason `isOpen_iInter_of_finite` carries a `[Fintype ι]` hypothesis, and it is worth remembering that the hypothesis is doing mathematical work, not bureaucratic work.

Intervals connect the axioms to the real line:

```lean
example : IsOpen (Ioo (0 : ℝ) 1) := isOpen_Ioo

example : IsClosed (Icc (0 : ℝ) 1) := isClosed_Icc
```

And the workhorse lemmas for sets defined by inequalities: openness of a set cut out by `<` follows from continuity of the two sides, closedness of a set cut out by `≤` the same way:

```lean
theorem isOpen_pos : IsOpen {x : ℝ | 0 < x} :=
  isOpen_lt continuous_const continuous_id

theorem isClosed_nonpos : IsClosed {x : ℝ | x ≤ 0} :=
  isClosed_le continuous_id continuous_const
```

`isOpen_lt` is the lemma to memorize from this section. It is the bridge from analysis (inequalities between functions) to topology (openness of sets), and it is how almost every "this set is open" fact in real analysis gets proved in Mathlib: show the two sides are continuous, apply the lemma. The pattern generalizes — `isOpen_lt`, `isClosed_le`, `isClosed_eq` (equality between continuous functions cuts out a closed set) are the three you will reach for first, and the Day 8 `Tendsto` material will use them constantly.

## 5. Closed is "complement is open": the two half-lines as one fact

A closed set is a set whose complement is open — that is the definition, and `IsClosed.isOpen_compl` is the one-line conversion. The two half-line theorems above are complements of each other, so either one implies the other — but not by definitional unfolding: `IsOpen {x | x ≤ 0}ᶜ` is not *definitionally* `IsOpen {x | 0 < x}`, and the one-line `isClosed_nonpos.isOpen_compl` proof fails with a type mismatch. The complement has to be transported across an explicit set equality, proved by `ext` and `simp` with `not_le`:

```lean
theorem isOpen_pos_of_isClosed : IsOpen {x : ℝ | 0 < x} := by
  have h : {x : ℝ | 0 < x} = {x : ℝ | x ≤ 0}ᶜ := by
    ext x
    simp only [mem_compl_iff, mem_setOf_eq, not_le]
  rw [h]
  exact isClosed_nonpos.isOpen_compl
```

The lesson generalizes the Day 5 `▸` note: when a rewrite fails, make the goal state explicit before rewriting instead of guessing which unfolding Lean will do. Here `x ∈ sᶜ` *does* unfold to `¬ x ∈ s`, and `¬ x ≤ 0` *is* `0 < x` as a proposition — but the *sets* `{x | x ≤ 0}ᶜ` and `{x | 0 < x}` are different terms, and `IsOpen` sees the term, not the proposition. The `ext` + `simp` step is what bridges the two.

A singleton is closed but not open in `ℝ`:

```lean
example : IsClosed ({0} : Set ℝ) := isClosed_singleton
```

The "not open" half is the more interesting fact — it is the statement that `ℝ` has no isolated points, i.e. every neighborhood of `0` contains points other than `0` — and it is what makes the `T1`/`T2` separation axioms of the next section non-vacuous. (Proving `¬ IsOpen ({0} : Set ℝ)` is Exercise 2.)

## 6. How Mathlib organizes topology: the five-layer map

This is the section the curriculum asked for as a note, and it is the one to re-read before Days 8–11. Bottom to top:

1. **Sets (Day 5).** `Set α` is `α → Prop`. Everything else is built on membership, and every later layer inherits the image/preimage calculus.
2. **Filters (§11.1).** A filter is a "sufficiently large" family of sets. `𝓝 x` is the filter of neighborhoods of `x`, `atTop` the filter of large naturals, `μ.ae` the filter of almost-everywhere sets. One `Tendsto` replaces 64 kinds of limit and 512 composition lemmas, because `Filter.map` is monotone and respects composition.
3. **Topological spaces (§11.3).** A `TopologicalSpace X` is a typeclass carrying `IsOpen`; equivalently, a neighborhood function `𝓝 : X → Filter X` satisfying `pure x ≤ 𝓝 x` and the idempotence condition of §11.3.1 (if `P` holds near `x`, then near `x` it holds near every nearby `y`). Continuity is `TopologicalSpace.coinduced f T_X ≤ T_Y`, and `induced` / `coinduced` form a Galois connection — the same shape as the image/preimage Galois connection of Day 5, now between topologies instead of sets.
4. **Metric spaces (§11.2)** sit *between* filters and topological spaces: a metric gives a uniformity gives a topology. The topology forgets the distances and keeps only the opens — which is why topological spaces are more functorial than metric spaces. A metric can be pulled back by an injective map and not much else; a topology can be pushed forward or pulled back by *any* map, and quotients and arbitrary products exist. The product topology on `Π i, X i` is literally an infimum of induced topologies: `Pi.topologicalSpace = ⨅ i, TopologicalSpace.induced (fun x ↦ x i) (T_X i)`, proved by `rfl` in MIL.
5. **Separation (§11.3.2).** `T2Space` (Hausdorff) buys unique limits; `T3Space` / `RegularSpace` buys closed neighborhood bases. These are typeclasses too — assumptions you add in square brackets, not structures you build by hand.

The organizing principle to carry forward: **Mathlib prefers the most functorial layer that still proves the theorem.** Metric when you need distances (Day 10's differentiation), topological when you need continuity and convergence (Days 8–9), filters when you need "eventually" in any sense (measure theory's `μ.ae`, Day 9). The layers are not rivals; a theorem is proved at the lowest layer where its proof works, and the instances carry it upward for free.

## 7. Separation: why `T2Space` is what buys unique limits

Without Hausdorff, a sequence can converge to two different points and `Tendsto` cannot tell them apart. With it, limits are unique — the one-line proof is `tendsto_nhds_unique`:

```lean
example [T2Space ℝ] {u : ℕ → ℝ} {a b : ℝ} (ha : Tendsto u atTop (𝓝 a))
    (hb : Tendsto u atTop (𝓝 b)) : a = b :=
  tendsto_nhds_unique ha hb
```

Note the `[T2Space ℝ]` in square brackets: separation is a typeclass hypothesis, found by instance search, not an argument you pass. `ℝ` is `T2Space` because it is a metric space, and every metric space is `T2Space` — the instance chain does that work. The practical consequence for the rest of the series: whenever a proof needs "the limit is unique", or "this point is determined by its neighborhoods", the hypothesis to add is `[T2Space X]`, and the lemma to reach for is `tendsto_nhds_unique`. The stronger `RegularSpace` buys a basis of *closed* neighborhoods at each point (`closed_nhds_basis`), which is what the extension-by-continuity theorem of §11.3.2 is built on — that theorem is the chapter's capstone and the reason the separation section exists.

## 8. `#check` tour of the topology API

The tail of `Day06.lean` prints the types behind the day's work. The ones to remember by name:

```lean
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
```

Notes on the tour:

- `Continuous` / `ContinuousAt` are the definitions; `continuous_def` is the preimage characterization, and `ContinuousAt f x ↔ Tendsto f (𝓝 x) (𝓝 (f x))` holds by `Iff.rfl` — the two views are definitionally the same.
- `Continuous.pow` / `.add` / `.mul` / `continuous_const` / `continuous_id` are the combinator leaves: every continuity proof in Mathlib is a tree built from these.
- `isOpen_lt` / `isClosed_le` are the bridge from analysis to topology: inequalities between continuous functions cut out open/closed sets.
- `TopologicalSpace.induced` / `.coinduced` are pullback/pushforward of topologies; `coinduced_le_iff_le_induced` is their Galois connection, and `continuous_iff_coinduced_le` recovers continuity from it.
- `nhds` / `Filter.Tendsto` / `mem_nhds_iff` / `nhds_basis_opens'` are the neighborhood view: every point has a basis of open neighborhoods, and a set is a neighborhood iff it contains an open set containing the point.

## 9. Exercises

1. Prove `Continuous fun x : ℝ => (x ^ 2 + 1) * (x - 3)` using only the combinators (`Continuous.add`, `.mul`, `.sub`, `Continuous.pow`, `continuous_const`, `continuous_id`). Then prove it again with `fun_prop` and compare the two proofs line by line: what does `fun_prop` do that the manual tree makes explicit? *Hint: `Continuous.sub` exists alongside `.add`.*
2. Prove `¬ IsOpen ({0} : Set ℝ)`. *Hint: if `{0}` were open, then `{0} ∈ 𝓝 0` by `mem_nhds_iff` with `t = {0}`; but `Ioo (-1) 1 ∈ 𝓝 0` too, and `IsOpen.mem_nhds` plus `Metric.mem_nhds_iff` (or: every neighborhood of `0` contains some `Ioo (-ε) ε`) gives a point of `{0}`'s complement inside every neighborhood — contradiction via `isOpen_iff_mem_nhds` / `Metric.nhds_basis_ball`.*
3. Prove `IsClosed {x : ℝ | x ^ 2 = 1}` in two ways: (a) via `isClosed_eq continuous_sq continuous_const` — equality between continuous functions cuts out a closed set; (b) by writing the set as `{1, -1}` (ext + `sq_eq_one_iff`) and using `isClosed_singleton` + `IsClosed.union`. Then say in one sentence which proof generalizes to `IsClosed {x : ℝ | f x = c}` for arbitrary continuous `f`, and why the other does not.

Solutions go in `lean/Ai4math/Day06.lean`, below the Day 6 proofs, before you commit. If an exercise resists for more than 15 minutes, write down the goal state Lean shows you — that goal state *is* the question.

## 10. What "done" looks like

- `lake build Ai4math.Day06` passes with no errors and no `sorry` anywhere in `Ai4math/` (search the files for `sorry` — it must return nothing).
- You can state, in one sentence each: why one `Tendsto` replaces 64 kinds of limit; why `Continuous` is a statement about preimages and why that makes the Day 5 preimage calculus load-bearing; why unions of opens are unrestricted but intersections need finiteness; and what `T2Space` buys that a bare topological space does not.
- You can point at the one proof in `Day06.lean` where a global theorem (`Continuous`) is read as a local one (`Tendsto`), and name the definition that makes the two notations the same.

**Tomorrow (Day 7):** Week 1 retro — one page on what was slow (the "formalization detail tax"), what was fast; adjust pace.

## Troubleshooting

| Symptom | Fix |
|---|---|
| `continuous_id.pow 2` gives `Continuous fun x => id x ^ 2`, goal wants `x ^ 2` | `id x` unfolds to `x` definitionally — the term should typecheck as-is. If elaboration balks, write `by fun_prop` or `by continuity` instead; both assemble the same combinator tree. |
| `isOpen_lt` leaves a goal about `{x \| (0:ℝ) < x}` vs `{x \| 0 < x}` | The set-builder must match the lemma's `{x \| f x < g x}` shape exactly — check that `continuous_const` is applied to the `0` side and `continuous_id` to the `x` side, in that order. |
| `IsClosed.isOpen_compl` gives `IsOpen sᶜ`, goal wants `{x \| 0 < x}` | The complement is *not* definitionally `{x \| 0 < x}` — `IsOpen` sees the set term, not the membership proposition. Prove the set equality first (`ext x; simp only [mem_compl_iff, mem_setOf_eq, not_le]`), `rw` it, then apply `.isOpen_compl`. |
| `tendsto_nhds_unique` not found / instance missing | It needs `[T2Space X]` in context — for `ℝ` the instance is found automatically, but the example must state it (or let it be inferred from the `ℝ` instance chain). |
| `𝓝` notation unknown | `𝓝` is scoped notation in the `Topology` namespace — `open Topology` (or `open scoped Topology`) is required. |
| `Tendsto` / `atTop` / `map` unknown | They live in the `Filter` namespace — `open Filter` is required. |
| `lake build` is slow the first time | Mathlib's oleans are prebuilt in `lean/.lake`; a single new file should take 1–2 minutes. If it rebuilds all of Mathlib, the cache is missing — check `lean/.lake/packages/mathlib/.lake/build` exists before debugging anything else. |
