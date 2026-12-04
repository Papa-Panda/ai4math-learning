# Day 05 — Sets, functions, relations

**Goal:** learn the one fact that makes all of Mathlib's set theory legible — a set *is* a predicate, `Set α := α → Prop` and `x ∈ s` is `s x` — and use it to formalize the image/preimage calculus: what commutes, what only goes one way, and why injectivity and surjectivity are exactly the round-trip equalities.
**Time budget:** ~90 minutes (25 reading MIL ch. 4, §§4.1–4.2, 40 writing `Day05.lean`, 25 note + `#check` tour).
**Resources:** [*Mathematics in Lean*](https://leanprover-community.github.io/mathematics_in_lean/) ch. 4 (Sets and Functions) · `resources.md` §1.1 · Mathlib API docs for `Set`.
**Deliverable:** `lean/Ai4math/Day05.lean` compiles with `lake build`, zero `sorry`; the Galois connection `f '' s ⊆ v ↔ s ⊆ f ⁻¹' v` proved by hand, the two round-trip equalities proved under injectivity/surjectivity, and Cantor's theorem as the capstone.

## Outline

1. The one idea: `Set α` is `α → Prop`
2. The Boolean algebra of sets, by `ext` and definitional unfolding
3. Preimages: why everything about them is `rfl`
4. Images: the existential that makes them one-way
5. The Galois connection, proved by hand
6. Injectivity and surjectivity as round-trip equalities
7. Cantor's theorem: the diagonal set
8. `#check` tour of the `Set` API
9. Exercises (3, with hints)
10. What "done" looks like + tomorrow

## Flowchart

```mermaid
flowchart TD
    A[Read MIL ch. 4, sections 4.1-4.2] --> B[Internalize: Set α is α → Prop, x ∈ s is s x]
    B --> C[Write set-algebra proofs: ext + rintro, watch definitions unfold]
    C --> D[Write preimage proofs: notice they are all rfl]
    D --> E[Write image proofs: decompose the existential, find where ∩ loses]
    E --> F[Prove the Galois connection image_subset_iff_preimage]
    F --> G[Add Injective/Surjective hypotheses, prove the round-trip equalities]
    G --> H[Capstone: Cantor's theorem from the diagonal set]
    H --> I[lake build]
    I --> J{build passes, zero sorry?}
    J -->|no| K[Read the error: usually a ▸ direction or a mis-nested And/Or pattern]
    K --> C
    J -->|yes| L[Write the note: why preimage is easy and image is hard]
    L --> M[Day 5 done: image/preimage calculus, Galois connection in hand]
    M --> N[Day 6: topology in Mathlib, MIL Topology chapter]
```

## 1. The one idea: `Set α` is `α → Prop`

MIL §4.1 states it plainly, and everything in this day's file is a corollary: in Lean, `Set α` is *defined* to be `α → Prop`, and `x ∈ s` is *defined* to be `s x`. A set is a predicate treated as an object. That is why the Day 4 logic material is the prerequisite for this day, not a detour: every set identity below is, underneath, a logical identity about the membership predicate.

Three consequences, each visible in the file:

- **Membership unfolds for free.** `x ∈ s ∩ t` *is* `x ∈ s ∧ x ∈ t`, definitionally. That is why `intro x hx` followed by `hx.1` works with no rewriting at all, and why `rintro x ⟨xs, xu⟩` decomposes a subset hypothesis into its two conjuncts. MIL calls this *definitional reduction*, and the file leans on it everywhere — the shortest proofs below are the ones that trust it.
- **`ext` is the set-theory hammer.** To prove `s = t`, `ext x` reduces the goal to `x ∈ s ↔ x ∈ t` — extensionality, the one axiom-flavoured principle set theory contributes. After `ext`, the goal is pure logic again.
- **Set-builder notation is lambda notation.** `{ y | P y }` unfolds to `fun y ↦ P y`, so `x ∈ { y | P y }` reduces to `P x`. The definitions of `∩`, `∪`, `∅`, `univ` are all set-builder definitions, which is the real reason the `rfl` proofs in §3 work.

The type-vs-set distinction is worth one sentence because it recurs for the rest of the series: a *type* `α` is a collection Lean tracks statically (every term has one, overloading and inference depend on it); a *set* `s : Set α` is a predicate *inside* a fixed type. You cannot take the union of a set of naturals and a set of reals — there is no type for it to live in. That restriction is the price of the type system, and the payoff is that `+` can mean different things on different types without ambiguity.

## 2. The Boolean algebra of sets, by `ext` and definitional unfolding

The first four theorems are the warm-up: commutativity of `∩`, distributivity of `∩` over `∪`, difference against a union, and absorption. Each is `ext x`, then `simp only` to name the membership conditions, then logic:

```lean
theorem inter_comm_set : s ∩ t = t ∩ s := by
  ext x
  simp only [mem_inter_iff]
  exact and_comm
```

```lean
theorem inter_union_distrib : s ∩ (t ∪ u) = s ∩ t ∪ s ∩ u := by
  ext x
  simp only [mem_inter_iff, mem_union]
  constructor
  · rintro ⟨xs, xt | xu⟩
    · exact Or.inl ⟨xs, xt⟩
    · exact Or.inr ⟨xs, xu⟩
  · rintro (⟨xs, xt⟩ | ⟨xs, xu⟩)
    · exact ⟨xs, Or.inl xt⟩
    · exact ⟨xs, Or.inr xu⟩
```

Two things to notice. First, the `rintro` patterns *are* the proof: `⟨xs, xt | xu⟩` says "the hypothesis is an `And` whose second component is an `Or`, split it", and the anonymous constructor `⟨xs, xt⟩` rebuilds the other side. Writing a set proof in Lean is mostly choosing the right destructuring pattern — the same skill as Day 4's `obtain`, now applied to a goal that started life as a set equation. Second, `simp only [mem_inter_iff, mem_union]` is doing honest work here: it turns the set-level goal into the logic-level goal. Deleting it would still work in some of these proofs (definitional reduction again), but naming the rewrite makes the goal state readable, which is worth more than the saved line.

Set difference is where the nesting starts to bite, and it is the first place the shape of the `And` matters — left-nested on one side, right-nested on the other:

```lean
theorem diff_union : (s \ t) \ u = s \ (t ∪ u) := by
  ext x
  simp only [mem_sdiff, mem_union, not_or]
  constructor
  · rintro ⟨⟨xs, xnt⟩, xnu⟩
    exact ⟨xs, xnt, xnu⟩
  · rintro ⟨xs, xnt, xnu⟩
    exact ⟨⟨xs, xnt⟩, xnu⟩
```

The anonymous constructor is right-nested by convention, so `⟨xs, xnt, xnu⟩` builds `xs ∧ (xnt ∧ xnu)` and `⟨⟨xs, xnt⟩, xnu⟩` builds `(xs ∧ xnt) ∧ xnu`. Getting the nesting wrong is the most common error in this section, and the error message is unhelpful — the fix is always to `#check` the goal state after `simp only` and read the parentheses.

Absorption closes the warm-up, and it is the first theorem where the *reverse* direction needs a construction rather than a decomposition — to show `x ∈ s ∩ (s ∪ t)` from `x ∈ s`, you must *choose* the left disjunct:

```lean
theorem inter_absorb_union : s ∩ (s ∪ t) = s := by
  ext x
  simp only [mem_inter_iff, mem_union]
  constructor
  · rintro ⟨xs, -⟩
    exact xs
  · intro xs
    exact ⟨xs, Or.inl xs⟩
```

## 3. Preimages: why everything about them is `rfl`

If `f : α → β` and `v : Set β`, the preimage is `f ⁻¹' v := { x | f x ∈ v }`. Membership in a preimage is *defined* to be membership of the value: `x ∈ f ⁻¹' v` reduces to `f x ∈ v`. And `f ⁻¹' (v ∩ w)` is `{ x | f x ∈ v ∩ w }`, which reduces to `{ x | f x ∈ v ∧ f x ∈ w }` — which is exactly what `f ⁻¹' v ∩ f ⁻¹' w` reduces to. The two sides are the same term after unfolding, so the proof is `rfl`:

```lean
theorem preimage_inter : f ⁻¹' (v ∩ w) = f ⁻¹' v ∩ f ⁻¹' w :=
  rfl

theorem preimage_union : f ⁻¹' (v ∪ w) = f ⁻¹' v ∪ f ⁻¹' w :=
  rfl

theorem preimage_diff : f ⁻¹' (v \ w) = f ⁻¹' v \ f ⁻¹' w :=
  rfl
```

This is the single most useful fact in the file, and it is worth saying why it is true in one line: **preimage is composition.** `f ⁻¹' v` is `v ∘ f` as a predicate, and composition distributes over every pointwise operation because the operation happens *after* `f` is applied. Preimage commutes with `∩`, `∪`, `\`, indexed unions, indexed intersections — with everything — for the same reason, and that is why Mathlib proofs reach for the preimage side whenever they have a choice. The Galois connection in §5 says the image side is the hard one; this section says the preimage side is free.

Monotonicity is the one preimage fact that is not `rfl`, and it is still one line — it is just monotonicity of the predicate:

```lean
theorem preimage_mono (h : v ⊆ w) : f ⁻¹' v ⊆ f ⁻¹' w := by
  intro x hx
  exact h hx
```

## 4. Images: the existential that makes them one-way

The image is `f '' s := { y | ∃ x, x ∈ s ∧ f x = y }`. That existential quantifier is the whole story of this section. A hypothesis `y ∈ f '' s` decomposes into a triple `⟨x, xs, xeq⟩` — a witness, its membership, and the equation — and the `rfl` pattern in `rintro` exists precisely for this situation: it substitutes `y := f x` when the equation lets it, so you never carry the equation around.

Image distributes over union, because an existential over a disjunction splits:

```lean
theorem image_union : f '' (s ∪ t) = f '' s ∪ f '' t := by
  ext y
  constructor
  · rintro ⟨x, xs | xt, rfl⟩
    · exact Or.inl ⟨x, xs, rfl⟩
    · exact Or.inr ⟨x, xt, rfl⟩
  · rintro (⟨x, xs, rfl⟩ | ⟨x, xt, rfl⟩)
    · exact ⟨x, Or.inl xs, rfl⟩
    · exact ⟨x, Or.inr xt, rfl⟩
```

Image does *not* distribute over intersection, and the failure is informative — it is the first place in the series where a function *loses information*. If `f x = f z = y` with `x ∈ s` and `z ∈ t` but no single point in both, then `y ∈ f '' s ∩ f '' t` while `y ∉ f '' (s ∩ t)`. The forward inclusion always holds, because a witness in the intersection is a witness in each side:

```lean
theorem image_inter_subset : f '' (s ∩ t) ⊆ f '' s ∩ f '' t := by
  rintro y ⟨x, ⟨xs, xt⟩, rfl⟩
  exact ⟨⟨x, xs, rfl⟩, ⟨x, xt, rfl⟩⟩
```

and the reverse inclusion is exactly what injectivity buys back — with `hf : Injective f`, the two witnesses `x` and `z` must be the same point, so it lies in the intersection:

```lean
theorem image_inter_eq_of_injective (hf : Injective f) :
    f '' (s ∩ t) = f '' s ∩ f '' t := by
  ext y
  constructor
  · rintro ⟨x, ⟨xs, xt⟩, rfl⟩
    exact ⟨⟨x, xs, rfl⟩, ⟨x, xt, rfl⟩⟩
  · rintro ⟨⟨x, xs, rfl⟩, ⟨z, zt, hz⟩⟩
    exact ⟨x, ⟨xs, hf hz ▸ zt⟩, rfl⟩
```

The pattern to remember: **when a proof needs two witnesses to be the same point, that is where injectivity enters.** It will recur — in `preimage_image_eq_of_injective` below, in `InjOn` arguments in analysis, and anywhere a prover has to decide whether two existential witnesses can be identified. A prover that cannot tell "these two witnesses might differ" from "these two witnesses are forced equal" cannot do this step, which is a concrete instance of the Day 21 failure taxonomy (missing knowledge vs. search).

## 5. The Galois connection, proved by hand

MIL §4.2 names it: image and preimage form a Galois connection between `Set α` and `Set β`, each ordered by `⊆`. In Mathlib it is `Set.image_subset_iff`; proving it by hand is the point of the day, because the proof shows *why* the preimage side is the useful side — membership in a preimage unfolds, while membership in an image must be decomposed:

```lean
theorem image_subset_iff_preimage : f '' s ⊆ v ↔ s ⊆ f ⁻¹' v := by
  constructor
  · intro h x xs
    exact h ⟨x, xs, rfl⟩
  · rintro h y ⟨x, xs, rfl⟩
    exact h xs
```

Read the two directions as tactics advice. Forward: given `h : f '' s ⊆ v` and `x ∈ s`, the witness triple `⟨x, xs, rfl⟩` is handed to `h` directly — the image membership is *constructed*, never destructured. Backward: given `h : s ⊆ f ⁻¹' v` and `y ∈ f '' s`, the triple must be *destructured* first, and only then does `h` apply. The asymmetry is the whole content: constructing an existential is cheap, eliminating one costs a case split. When you are stuck in a Mathlib proof about images, the move is almost always to rewrite the goal into preimage form via this equivalence and work there instead — preimage is `rfl`, image is work.

The two round trips around the adjunction are the unit and counit, and both go only one way without extra hypotheses:

```lean
theorem subset_preimage_image : s ⊆ f ⁻¹' (f '' s) := by
  intro x xs
  exact ⟨x, xs, rfl⟩

theorem image_preimage_subset : f '' (f ⁻¹' v) ⊆ v := by
  rintro y ⟨x, hx, rfl⟩
  exact hx
```

Every point of `s` survives the round trip out through `f` and back through `f ⁻¹'`; the image of a preimage can only shrink. Both proofs are two lines, and both are worth memorizing as shapes: the first constructs the witness triple, the second destructures it.

## 6. Injectivity and surjectivity as round-trip equalities

Injectivity is exactly what makes the first round trip an equality, and surjectivity is exactly what makes the second one an equality. Stated that way, `Injective` and `Surjective` stop being definitions to memorize and become the hypotheses that repair the two one-way inclusions of §5:

```lean
theorem preimage_image_eq_of_injective (hf : Injective f) :
    f ⁻¹' (f '' s) = s := by
  ext x
  constructor
  · rintro ⟨y, ys, hyx⟩
    exact hf hyx ▸ ys
  · intro xs
    exact ⟨x, xs, rfl⟩

theorem image_preimage_eq_of_surjective (hf : Surjective f) :
    f '' (f ⁻¹' v) = v := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact hx
  · intro hy
    obtain ⟨x, hx⟩ := hf y
    refine ⟨x, ?_, hx⟩
    show f x ∈ v
    rw [hx]
    exact hy
```

Two mechanical notes. First, the `▸` rewrites: `hf hyx ▸ ys` turns `ys : y ∈ s` into `x ∈ s` using `hf hyx : y = x`. In the surjective proof the same trick fails at first — `▸` cannot see through `f ⁻¹' v` to find `f x` — so the proof first says `show f x ∈ v` to expose the definitional unfolding, then `rw [hx]` rewrites the goal to `y ∈ v`. When `▸` fails, make the goal state explicit before rewriting instead of guessing which direction it tried. Second, the surjective direction's `obtain ⟨x, hx⟩ := hf y` is the *definition* of surjectivity being used: `Surjective f` is `∀ y, ∃ x, f x = y`, so applying it to `y` hands you the witness. Definitions in Mathlib are usually usable directly like this, without unfolding lemmas — a habit worth building now, since the measure-theory and probability material in Days 9–11 is full of definitions (`Measurable`, `IsProbabilityMeasure`) that you will apply the same way.

The same pattern, relativized: `InjOn f s` says `f` is injective *on* `s`, and `Set.range f` is `f '' univ` — Mathlib constantly offers a relativized version of a global definition, and the `#check` tour in §8 lists both.

## 7. Cantor's theorem: the diagonal set

The capstone is MIL §4.2's Cantor theorem: there is no surjective function from a type to its power set. The proof is the diagonal set `S := { i | i ∉ f i }` — the same self-reference behind Russell's paradox and the halting argument — and the whole proof is four steps once `S` is defined:

```lean
theorem cantor : ∀ f : α → Set α, ¬Surjective f := by
  intro f surjf
  let S : Set α := { i | i ∉ f i }
  obtain ⟨j, hj⟩ := surjf S
  have h₁ : j ∉ f j := by
    intro h'
    have : j ∉ f j := by rwa [hj] at h'
    contradiction
  have h₂ : j ∈ S := h₁
  have h₃ : j ∉ S := by
    intro hS
    rw [← hj] at hS
    exact h₁ hS
  exact h₃ h₂
```

What is worth pausing on: `have h₂ : j ∈ S := h₁` typechecks with no proof step at all, because `j ∈ S` *is* `j ∉ f j` after unfolding the `let` — definitional equality doing the work of a lemma. And `h₁`'s inner `have` is the self-reference made explicit: assuming `j ∈ f j`, rewriting with `hj : f j = S` turns that into `j ∈ S`, which unfolds to `j ∉ f j` — the assumption refutes itself. Diagonalization is not a trick you apply once; it is a shape — define the set that disagrees with every row at its own diagonal, then watch the contradiction assemble itself. It will come back in the discovery phase (Days 43–56) whenever a search procedure needs a counterexample to its own enumeration.

## 8. `#check` tour of the `Set` API

The tail of `Day05.lean` prints the types behind the day's work. The ones to remember by name:

```lean
#check @Set.image
#check @Set.preimage
#check @Set.mem_image
#check @Set.mem_preimage
#check @Set.image_subset_iff
#check @Set.preimage_image_eq
#check @Set.image_preimage_eq
#check @Set.iUnion
#check @Set.iInter
#check @Set.sUnion
#check @Set.sInter
#check @Function.Injective
#check @Function.Surjective
#check @Function.LeftInverse
#check @Function.RightInverse
#check @Set.InjOn
#check @Set.range
#check @Set.mem_iUnion
#check @Set.mem_iInter
#check @Set.subset_def
#check @Set.ext
```

Notes on the tour:

- `Set.image` / `Set.preimage` are the definitions; `Set.mem_image` / `Set.mem_preimage` are the iff lemmas that name what membership unfolds to — use them when `simp only` should do the unfolding for you instead of definitional reduction.
- `Set.image_subset_iff` is the Galois connection of §5, in the library. `Set.preimage_image_eq` and `Set.image_preimage_eq` are the round-trip equalities of §6, in the library, under the same injectivity/surjectivity hypotheses.
- `Set.iUnion` / `Set.iInter` are the indexed operations `⋃ i, A i` / `⋂ i, A i` from MIL §4.1; `Set.sUnion` / `Set.sInter` are the unindexed `⋃₀` / `⋂₀` over a `Set (Set α)`. `mem_iUnion₂` / `mem_iInter₂` unpack the bounded versions `⋃ i ∈ s, …`.
- `Function.LeftInverse` / `Function.RightInverse` are the MIL §4.2 exercise targets: `inverse f` (defined there with `Classical.choose`) is a left inverse iff `f` is injective, a right inverse iff `f` is surjective. That exercise is left for the reader — it is the natural next step from §6, and it is where `Classical.choose` first becomes load-bearing.
- `Set.ext` is extensionality as a theorem, for the term-style proofs; `subset_def` is the unfolding of `⊆` into `∀ x, x ∈ s → x ∈ t`.

## 9. Exercises

1. Prove `s ∩ (s ∪ t) = s` and `s ∪ s ∩ t = s` from MIL §4.1, and then prove `s \ t ∪ t = s ∪ t`. The first two are absorption; the third needs a case split on whether the point is in `t`. *Hint: after `ext x` and `simp only`, the goals are pure logic — `rintro` the hypothesis apart and rebuild.*
2. Prove the Galois connection's indexed cousin: `(f '' ⋃ i, A i) = ⋃ i, f '' A i` (MIL §4.2). *Hint: `simp only [mem_image, mem_iUnion]` first, then the proof is the same witness juggling as `image_union`, with an extra index to carry.*
3. Prove `InjOn (fun x : ℝ ↦ x ^ 2) { x : ℝ | x ≥ 0 }` (MIL §4.2 exercise), or — harder — prove `range exp = { y : ℝ | y > 0 }` following MIL's `calc` proof with `exp_log`. Then say in one sentence why `InjOn` is the right notion here rather than global `Injective`: squaring is not injective on all of `ℝ`, and the theorem you actually need is always about a restricted domain.

Solutions go in `lean/Ai4math/Day05.lean`, below the Day 5 proofs, before you commit. If an exercise resists for more than 15 minutes, write down the goal state Lean shows you — that goal state *is* the question.

## 10. What "done" looks like

- `lake build` passes with no errors and no `sorry` anywhere in `Ai4math/` (search the files for `sorry` — it must return nothing).
- You can state, in one sentence each: why a set is a predicate and what that buys you; why preimage commutes with every set operation and image only with union; what the Galois connection says and which side of it you prove by constructing vs. destructuring; and what injectivity and surjectivity each repair.
- You can point at the one proof in `Day05.lean` where two existential witnesses have to be identified, and name the hypothesis that does it.

**Tomorrow (Day 6):** Topology in Mathlib — MIL Topology chapter. `Continuous` of `x ↦ x ^ 2`, open/closed basics; a note on how Mathlib organizes topology.

## Troubleshooting

| Symptom | Fix |
|---|---|
| `rintro` pattern fails with "unexpected token" | The pattern's nesting must match the `And`/`Or` nesting exactly — `#check` the goal after `simp only` and read the parentheses; anonymous constructors are right-nested. |
| `exact ⟨x, xs, rfl⟩` fails for an image goal | The `rfl` needs the equation's two sides to be definitionally equal *after* substitution — check whether the `rintro … rfl` pattern already substituted the variable, or whether you still owe the equation. |
| `▸` fails or rewrites the wrong thing | Stop guessing the direction: use `rw [h] at h'` / `rw [← h] at h'` explicitly, or `subst` when the equation is between a variable and a term. |
| `rfl` proof of a preimage identity fails | One side is not unfolding the way you think — `ext x` first and prove the membership iff, or check with `#check @Set.preimage` what the definition actually is. |
| `Set.image_subset_iff` vs. your own theorem name | The file's theorem is `image_subset_iff_preimage` (root namespace); the library's is `Set.image_subset_iff`. Same statement, different names — use the library's in later files. |
| `ext x` leaves a goal that still mentions sets | `ext` reduced the equality to a membership iff, but the membership conditions are still set-level — add `simp only [mem_inter_iff, mem_union, …]` to turn them into logic. |
| Cantor's `have h₂ : j ∈ S := h₁` fails | `S` must be a `let`-bound local for the definitional unfolding to fire — if you wrote `S` as a plain hypothesis or a `def` outside the proof, the unfolding is not definitional. |
