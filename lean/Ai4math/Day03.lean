import Mathlib

/-!
# Day 3 — first `import Mathlib` proof

Replays the two versions of the `Even` example from *Mathematics in Lean*,
chapter 1, §1.2, against real Mathlib — the first file in this repo that
imports the library. The point of the day: the `ℕ` notation that core Lean
4.36 did not know (Day 2) now works, and the tactics `obtain`, `use`, `ring`
are available.
-/

/-- Tactic-style proof, exactly as MIL ch. 1 teaches it. -/
theorem even_mul_left (m n : ℕ) (h : Even n) : Even (m * n) := by
  obtain ⟨k, hk⟩ := h
  use m * k
  rw [hk]
  ring

/-- The same theorem as a proof term, also from MIL ch. 1 §1.2. -/
theorem even_mul_left_term : ∀ m n : ℕ, Even n → Even (m * n) :=
  fun m n ⟨k, (hk : n = k + k)⟩ ↦
    have hmn : m * n = m * k + m * k := by rw [hk, mul_add]
    show ∃ l, m * n = l + l from ⟨_, hmn⟩

/-- The `ℕ` notation arrives with Mathlib: this failed in core Lean on Day 2. -/
example : (2 : ℕ) + 2 = 4 := by norm_num

-- `#check` tour: the library is now queryable.
-- (Plain comment, not a `/-- -/` doc comment: doc comments only precede
-- declarations, and `#check` is a command, not a declaration.)
#check @Nat.add_comm
#check @Even
#check @Set.image
#check @Continuous
#check @Filter.Tendsto
