/-
  Day 04 — Logic & propositions as types (MIL ch. 2–3, TPIL ch. 1–3).

  Every theorem below is proved twice where it matters: once as a
  tactic script and once as a bare proof term. The two versions build
  the same object; the difference is only how much of the goal state
  you can see while you write it.
-/
import Mathlib

/-! ## And: the product type -/

/-- `And.intro` is the constructor; `And.left` / `And.right` are the projections. -/
theorem and_comm_term {p q : Prop} : p ∧ q → q ∧ p :=
  fun h ↦ ⟨h.2, h.1⟩

theorem and_comm_tac {p q : Prop} (h : p ∧ q) : q ∧ p := by
  obtain ⟨hp, hq⟩ := h
  exact ⟨hq, hp⟩

theorem and_assoc_term {p q r : Prop} : (p ∧ q) ∧ r → p ∧ (q ∧ r) :=
  fun ⟨⟨hp, hq⟩, hr⟩ ↦ ⟨hp, hq, hr⟩

theorem and_assoc_tac {p q r : Prop} (h : (p ∧ q) ∧ r) : p ∧ (q ∧ r) := by
  obtain ⟨⟨hp, hq⟩, hr⟩ := h
  exact ⟨hp, hq, hr⟩

/-- Modus ponens, as a term: implication *is* a function. -/
theorem mp_term {p q : Prop} : (p → q) → p → q :=
  fun f hp ↦ f hp

theorem mp_tac {p q : Prop} (f : p → q) (hp : p) : q := by
  exact f hp

/-! ## Or: the sum type -/

theorem or_comm_term {p q : Prop} : p ∨ q → q ∨ p :=
  fun h ↦ h.elim (fun hp ↦ Or.inr hp) (fun hq ↦ Or.inl hq)

theorem or_comm_tac {p q : Prop} (h : p ∨ q) : q ∨ p := by
  rcases h with hp | hq
  · exact Or.inr hp
  · exact Or.inl hq

/-- Case analysis on `Or` is `Or.elim` — the same eliminator, in both styles. -/
theorem or_elim_term {p q r : Prop} : (p → r) → (q → r) → p ∨ q → r :=
  fun f g h ↦ h.elim f g

theorem or_elim_tac {p q r : Prop} (f : p → r) (g : q → r) (h : p ∨ q) : r := by
  rcases h with hp | hq
  · exact f hp
  · exact g hq

/-! ## Not: negation is a function into `False` -/

/-- `¬ p` is notation for `p → False`. The proof below is literally
the identity function on that type. -/
theorem not_not_intro_term {p : Prop} : p → ¬¬p :=
  fun hp hnp ↦ hnp hp

theorem not_not_intro_tac {p : Prop} (hp : p) : ¬¬p := by
  intro hnp
  exact hnp hp

/-- Contrapositive, both directions of the round trip. -/
theorem contrapositive_term {p q : Prop} : (p → q) → ¬q → ¬p :=
  fun f hnq hp ↦ hnq (f hp)

theorem contrapositive_tac {p q : Prop} (f : p → q) (hnq : ¬q) : ¬p := by
  intro hp
  exact hnq (f hp)

/-- `¬¬p → p` needs classical logic: `Classical.byContradiction`
is the only non-constructive step in this file. -/
theorem not_not_elim_tac {p : Prop} (h : ¬¬p) : p := by
  by_contra hnp
  exact h hnp

/-! ## Iff: a pair of implications -/

theorem iff_intro_term {p q : Prop} : (p → q) → (q → p) → (p ↔ q) :=
  fun f g ↦ ⟨f, g⟩

theorem iff_intro_tac {p q : Prop} (f : p → q) (g : q → p) : p ↔ q := by
  constructor
  · exact f
  · exact g

/-- De Morgan, one direction, constructively. The converse needs
classical logic (see `not_and_or` in Mathlib for the full classical version). -/
theorem not_or_term {p q : Prop} : ¬(p ∨ q) → ¬p ∧ ¬q :=
  fun h ↦ ⟨fun hp ↦ h (Or.inl hp), fun hq ↦ h (Or.inr hq)⟩

theorem not_or_tac {p q : Prop} (h : ¬(p ∨ q)) : ¬p ∧ ¬q := by
  constructor
  · intro hp
    exact h (Or.inl hp)
  · intro hq
    exact h (Or.inr hq)

/-! ## Curry–Howard: the type-level dictionary -/

#check @And.intro
#check @Or.elim
#check @Iff.intro
#check @Classical.byContradiction
#check @not_not_intro
#check @Prod
#check @Sum
#check @Empty
#check @Unit
