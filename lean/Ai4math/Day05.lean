/-
  Day 05 — Sets, functions, relations (MIL ch. 4).

  The deliverable: formalized statements about images and preimages,
  plus a `#check` tour of the `Set` API. The running theme is that a
  set in Lean *is* a predicate (`Set α := α → Prop`, `x ∈ s` is `s x`),
  so every set identity below is, underneath, a logical identity about
  the membership predicate — and that is why `intro` / `rintro` /
  `ext` do most of the work.
-/
import Mathlib

open Set Function

variable {α β : Type*}
variable (f : α → β)
variable (s t u : Set α)
variable (v w : Set β)

/-! ## Sets are predicates: the Boolean algebra of `Set α` -/

/-- Intersection is commutative, proved by `ext` + definitional unfolding. -/
theorem inter_comm_set : s ∩ t = t ∩ s := by
  ext x
  simp only [mem_inter_iff]
  exact and_comm

/-- Distributivity of `∩` over `∪`, in the MIL style: `rintro` the
membership proof apart and rebuild it on the other side. -/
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

/-- Set difference against a union, proved by nested pattern matching
on the `And` / `Or` that membership unfolds to. -/
theorem diff_union : (s \ t) \ u = s \ (t ∪ u) := by
  ext x
  simp only [mem_sdiff, mem_union, not_or]
  constructor
  · rintro ⟨⟨xs, xnt⟩, xnu⟩
    exact ⟨xs, xnt, xnu⟩
  · rintro ⟨xs, xnt, xnu⟩
    exact ⟨⟨xs, xnt⟩, xnu⟩

/-- Absorption, the way Mathlib usually states it: `s ∩ (s ∪ t) = s`. -/
theorem inter_absorb_union : s ∩ (s ∪ t) = s := by
  ext x
  simp only [mem_inter_iff, mem_union]
  constructor
  · rintro ⟨xs, -⟩
    exact xs
  · intro xs
    exact ⟨xs, Or.inl xs⟩

/-! ## Preimages: `f ⁻¹' v` unfolds definitionally -/

/-- Preimage commutes with intersection — by `rfl`, because
`x ∈ f ⁻¹' (v ∩ w)` and `x ∈ f ⁻¹' v ∩ f ⁻¹' w` are the *same*
proposition after unfolding the definitions. -/
theorem preimage_inter : f ⁻¹' (v ∩ w) = f ⁻¹' v ∩ f ⁻¹' w :=
  rfl

/-- Preimage commutes with union, same reason. -/
theorem preimage_union : f ⁻¹' (v ∪ w) = f ⁻¹' v ∪ f ⁻¹' w :=
  rfl

/-- Preimage commutes with set difference — still `rfl` for the same
reason; membership in a preimage is just membership of the value. -/
theorem preimage_diff : f ⁻¹' (v \ w) = f ⁻¹' v \ f ⁻¹' w :=
  rfl

/-- Preimage is monotone: the one-line proof that shows why the
right-hand side of the Galois connection is the useful side. -/
theorem preimage_mono (h : v ⊆ w) : f ⁻¹' v ⊆ f ⁻¹' w := by
  intro x hx
  exact h hx

/-! ## Images: `f '' s` is an existential -/

/-- Image distributes over union. The `rfl` pattern in `rintro` is
the whole trick: `y ∈ f '' s` *is* `∃ x, x ∈ s ∧ f x = y`, so the
witness and the equation come apart for free. -/
theorem image_union : f '' (s ∪ t) = f '' s ∪ f '' t := by
  ext y
  constructor
  · rintro ⟨x, xs | xt, rfl⟩
    · exact Or.inl ⟨x, xs, rfl⟩
    · exact Or.inr ⟨x, xt, rfl⟩
  · rintro (⟨x, xs, rfl⟩ | ⟨x, xt, rfl⟩)
    · exact ⟨x, Or.inl xs, rfl⟩
    · exact ⟨x, Or.inr xt, rfl⟩

/-- Image only ever *loses* under intersection: `f '' (s ∩ t) ⊆ f '' s ∩ f '' t`.
The reverse inclusion needs injectivity (next theorem) — a function
can identify two distinct preimages, one in each set. -/
theorem image_inter_subset : f '' (s ∩ t) ⊆ f '' s ∩ f '' t := by
  rintro y ⟨x, ⟨xs, xt⟩, rfl⟩
  exact ⟨⟨x, xs, rfl⟩, ⟨x, xt, rfl⟩⟩

/-- With injectivity the lost inclusion comes back. -/
theorem image_inter_eq_of_injective (hf : Injective f) :
    f '' (s ∩ t) = f '' s ∩ f '' t := by
  ext y
  constructor
  · rintro ⟨x, ⟨xs, xt⟩, rfl⟩
    exact ⟨⟨x, xs, rfl⟩, ⟨x, xt, rfl⟩⟩
  · rintro ⟨⟨x, xs, rfl⟩, ⟨z, zt, hz⟩⟩
    exact ⟨x, ⟨xs, hf hz ▸ zt⟩, rfl⟩

/-- Every point of `s` survives the round trip `s → f '' s → f ⁻¹' (f '' s)`.
This is the unit of the image/preimage adjunction. -/
theorem subset_preimage_image : s ⊆ f ⁻¹' (f '' s) := by
  intro x xs
  exact ⟨x, xs, rfl⟩

/-- The other round trip only ever shrinks: `f '' (f ⁻¹' v) ⊆ v`. -/
theorem image_preimage_subset : f '' (f ⁻¹' v) ⊆ v := by
  rintro y ⟨x, hx, rfl⟩
  exact hx

/-! ## The Galois connection, and where injectivity/surjectivity bite -/

/-- Image and preimage form a Galois connection between `Set α` and
`Set β`, both ordered by `⊆`. This is `Set.image_subset_iff` in
Mathlib; proving it by hand is the point of the day. -/
theorem image_subset_iff_preimage : f '' s ⊆ v ↔ s ⊆ f ⁻¹' v := by
  constructor
  · intro h x xs
    exact h ⟨x, xs, rfl⟩
  · rintro h y ⟨x, xs, rfl⟩
    exact h xs

/-- Injectivity is exactly what makes the first round trip an equality. -/
theorem preimage_image_eq_of_injective (hf : Injective f) :
    f ⁻¹' (f '' s) = s := by
  ext x
  constructor
  · rintro ⟨y, ys, hyx⟩
    exact hf hyx ▸ ys
  · intro xs
    exact ⟨x, xs, rfl⟩

/-- Surjectivity is exactly what makes the second round trip an equality. -/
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

/-! ## Cantor's theorem: no surjection onto the power set -/

/-- Cantor (MIL §4.2): there is no surjective `f : α → Set α`.
The diagonal set `{ i | i ∉ f i }` is the whole proof — the same
self-reference that powers the halting argument and Russell's paradox. -/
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

/-! ## `#check` tour of the `Set` API -/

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
