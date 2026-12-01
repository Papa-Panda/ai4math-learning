/- Day 2: the Natural Number Game worlds, replayed in core Lean.

    NNG works with its own `MyNat` type, where `add_zero` and `add_succ`
    are the two axioms defining `+`. In core Lean the same two facts hold
    definitionally (`rfl`), because `Nat.add` is defined by recursion on
    its second argument. The proofs below are the same proofs the game
    asks for, with the same tactic scripts — so every snippet in the Day 2
    note is copied from this file, which the kernel has accepted. -/

open Nat

namespace Day02

/-- Tutorial world, level 5: `n + 0 = n` is `add_zero`. In core Lean it
    holds by computation. -/
theorem add_zero' (n : Nat) : n + 0 = n := rfl

/-- Tutorial world, level 7: `n + succ m = succ (n + m)` is `add_succ`. -/
theorem add_succ' (n m : Nat) : n + succ m = succ (n + m) := rfl

/-- Addition world, level 1: `0 + n = n`. The first induction proof.
    `cases` alone cannot do this: the successor case would have goal
    `0 + succ d = succ d` with no hypothesis to use. -/
theorem zero_add (n : Nat) : 0 + n = n := by
  induction n with
  | zero => rfl
  | succ d hd => rw [add_succ', hd]

/-- Addition world, level 2: `succ n + m = succ (n + m)`. -/
theorem succ_add (n m : Nat) : succ n + m = succ (n + m) := by
  induction m with
  | zero => rfl
  | succ d hd => rw [add_succ', add_succ', hd]

/-- Addition world, level 3: `n + m = m + n`. Uses the two lemmas above. -/
theorem add_comm (n m : Nat) : n + m = m + n := by
  induction m with
  | zero => rw [add_zero', zero_add]
  | succ d hd => rw [add_succ', succ_add, hd]

/-- Addition world, level 4: `(a + b) + c = a + (b + c)`. -/
theorem add_assoc (a b c : Nat) : a + b + c = a + (b + c) := by
  induction c with
  | zero => rfl
  | succ d hd => rw [add_succ', add_succ', add_succ', hd]

/-- Addition world, level 5: `a + b + c = a + c + b`. -/
theorem add_right_comm (a b c : Nat) : a + b + c = a + c + b := by
  rw [add_assoc, add_comm b c, ← add_assoc]

/-- Multiplication world, level 1: `n * 1 = n`. The numeral `1` is not
    syntactically `Nat.succ 0`, so `show` restates the goal in that form
    first — the game never has this problem because in `MyNat`, `1` *is*
    `succ 0` by definition. -/
theorem mul_one (n : Nat) : n * 1 = n := by
  show n * Nat.succ 0 = n
  rw [Nat.mul_succ, Nat.mul_zero, Nat.zero_add]

/-- Multiplication world, level 2: `0 * n = 0`. Again induction, because
    `*` recurses on its second argument and the `0` is on the left. -/
theorem zero_mul (n : Nat) : 0 * n = 0 := by
  induction n with
  | zero => rfl
  | succ d hd => rw [Nat.mul_succ, hd, Nat.add_zero]

/-- Multiplication world, level 3: `succ n * m = n * m + m`. The fiddly
    one: after unfolding both sides the goal is a rearrangement of
    additions, settled by associativity and one commutativity step. -/
theorem succ_mul (n m : Nat) : succ n * m = n * m + m := by
  induction m with
  | zero => rfl
  | succ d hd =>
    rw [Nat.mul_succ, hd, Nat.mul_succ, Nat.add_succ, Nat.add_succ,
      Nat.add_assoc, Nat.add_assoc, Nat.add_comm d n]

/-- Multiplication world, level 4: `n * m = m * n`. -/
theorem mul_comm (n m : Nat) : n * m = m * n := by
  induction m with
  | zero => rw [Nat.mul_zero, zero_mul]
  | succ d hd => rw [Nat.mul_succ, hd, succ_mul]

/-- Multiplication world, level 5: `1 * n = n`. -/
theorem one_mul (n : Nat) : 1 * n = n := by
  rw [mul_comm, mul_one]

/-- Multiplication world, level 7: `a * (b + c) = a * b + a * c`. -/
theorem mul_add (a b c : Nat) : a * (b + c) = a * b + a * c := by
  induction c with
  | zero => rw [Nat.add_zero, Nat.mul_zero, Nat.add_zero]
  | succ d hd => rw [Nat.add_succ, Nat.mul_succ, hd, Nat.mul_succ, ← Nat.add_assoc]

/-- Multiplication world, level 8: `(a + b) * c = a * c + b * c`. The
    last step is pure rearrangement of additions, discharged by `ac_rfl`. -/
theorem add_mul (a b c : Nat) : (a + b) * c = a * c + b * c := by
  induction c with
  | zero => rw [Nat.mul_zero, Nat.mul_zero, Nat.mul_zero, Nat.add_zero]
  | succ d hd =>
    rw [Nat.mul_succ, hd, Nat.mul_succ, Nat.mul_succ]
    ac_rfl

/-- Multiplication world, level 9: `a * b * c = a * (b * c)`. -/
theorem mul_assoc (a b c : Nat) : a * b * c = a * (b * c) := by
  induction c with
  | zero => rfl
  | succ d hd => rw [Nat.mul_succ, Nat.mul_succ, mul_add, hd]

/-- Multiplication world, level 6: `2 * n = n + n`. -/
theorem two_mul (n : Nat) : 2 * n = n + n := by
  rw [show (2 : Nat) = 1 + 1 from rfl, add_mul, one_mul]

end Day02
