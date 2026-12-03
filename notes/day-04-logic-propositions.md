# Day 04 — Logic & propositions as types

**Goal:** prove the basic facts about `∧` / `∨` / `→` / `¬` / `↔` twice — once as bare proof terms and once as tactic scripts — and write down what Curry–Howard actually says, with the type-level dictionary in front of you.
**Time budget:** ~90 minutes (30 reading MIL ch. 3, 30 writing both styles of proof, 30 Curry–Howard note + `#check` tour).
**Resources:** [*Mathematics in Lean*](https://leanprover-community.github.io/mathematics_in_lean/) ch. 3 (Logic) · [*Theorem Proving in Lean 4*](https://lean-lang.org/theorem_proving_in_lean4/) ch. 1–3 · `resources.md` §1.1.
**Deliverable:** `lean/Ai4math/Day04.lean` compiles with `lake build`, zero `sorry`; every theorem in it exists in both a term version and a tactic version where the comparison teaches something.

## Outline

1. A correction to the curriculum: in current MIL, logic is ch. 3, not ch. 2
2. The one idea: a proof is a term of a `Prop`-valued type
3. `∧` is a product: `And.intro`, projections, `obtain`
4. `∨` is a sum: `Or.inl` / `Or.inr`, `Or.elim`, `rcases`
5. `→` is a function: modus ponens is application
6. `¬` is a function into `False`; `¬¬p → p` is where classical logic enters
7. `↔` is a pair of implications
8. Curry–Howard: the dictionary, and what it does *not* say
9. Exercises (3, with hints)
10. What "done" looks like + tomorrow

## Flowchart

```mermaid
flowchart TD
    A[Read MIL ch. 3: Logic, sections 3.1-3.5] --> B[Read TPIL ch. 1-3: dependent types, propositions as types]
    B --> C[Write Day04.lean: And/Or/Implies/Not/Iff, term version first]
    C --> D[Write the tactic version of each theorem]
    D --> E[lake build]
    E --> F{build passes, zero sorry?}
    F -->|no| G[Read the error: usually a missing case or a wrong eliminator]
    G --> C
    F -->|yes| H[Compare the two versions: what does each style hide?]
    H --> I[Write the Curry-Howard note: dictionary + limits]
    I --> J[Day 4 done: logic in both styles, classical boundary marked]
    J --> K[Day 5: sets, functions, relations, MIL ch. 4]
```

## 1. A correction to the curriculum: in current MIL, logic is ch. 3, not ch. 2

The curriculum (written against an older MIL) says Day 4 is "MIL ch. 2–3". Verified against the live textbook (v4.34.0, Oct 28, 2026): Chapter 2 is now **Basics** (§2.1 Calculating, §2.2 Proving Identities in Algebraic Structures, §2.3 Using Theorems and Lemmas, §2.4 More examples using `apply` and `rw`, §2.5 Proving Facts about Algebraic Structures) and Chapter 3 is **Logic** (§3.1 Implication and the Universal Quantifier, §3.2 The Existential Quantifier, §3.3 Negation, §3.4 Conjunction and Iff, §3.5 Disjunction, §3.6 Sequences and Convergence).

That is a correction, not a change of plan: ch. 2's algebraic-identity material was already covered on Days 1–3 (`ring`, `rw`, `apply`), and ch. 3 is exactly the logic unit this day is about. This note follows ch. 3, §§3.1–3.5, plus the quantifier material where it touches the proofs below. The curriculum's "ch. 2–3" should be read as "ch. 3 (Logic)" from here on; the `curriculum.md` entry for Day 4 is updated in this commit's README table only — the curriculum text itself is left as-is and this note records the discrepancy.

*Theorem Proving in Lean 4* ch. 1–3 is the companion: ch. 1 (Introduction), ch. 2 (Dependent Type Theory), ch. 3 (Propositions and Proofs). TPIL is built on core Lean only, no Mathlib, which makes it the right place to see the foundations without the library in the way.

## 2. The one idea: a proof is a term of a `Prop`-valued type

Day 3's one line to carry forward was: a proof is an expression of a given type, and the kernel accepts it or it doesn't. Today that line becomes a working method.

- A proposition `p : Prop` is a *type*. A proof of `p` is a *term* of that type, written `h : p`.
- `p → q` is the function type from proofs of `p` to proofs of `q`. Modus ponens is function application — nothing more.
- `p ∧ q` is a structure with two fields; `p ∨ q` is a two-constructor inductive; `¬ p` is *defined* as `p → False`.
- A tactic script is a program that *builds* such a term. `exact ⟨hq, hp⟩` and `fun h ↦ ⟨h.2, h.1⟩` produce the same kernel object for `and_comm`; the tactic version lets you watch the goal state change, the term version forces you to hold the whole construction in your head at once.

The practical consequence, and the reason this day exists before any serious formalization: when a tactic proof fails, the error message is about a *term* that doesn't typecheck, and the fix is usually visible in the goal state. When you can read the term version, you can read the error.

## 3. `∧` is a product: `And.intro`, projections, `obtain`

`And` is a structure with one constructor taking two arguments, so the anonymous constructor `⟨a, b⟩` works in both styles. The projections are `.1` / `.2` (equivalently `And.left` / `And.right`). The tactic version's `obtain ⟨hp, hq⟩ := h` is destructuring — the same pattern-matching the term version does with `fun ⟨hp, hq⟩ ↦ …`.

```lean
theorem and_comm_term {p q : Prop} : p ∧ q → q ∧ p :=
  fun h ↦ ⟨h.2, h.1⟩

theorem and_comm_tac {p q : Prop} (h : p ∧ q) : q ∧ p := by
  obtain ⟨hp, hq⟩ := h
  exact ⟨hq, hp⟩
```

Associativity shows the same contrast at one level of nesting deeper — the term version's pattern `⟨⟨hp, hq⟩, hr⟩` is doing exactly what the tactic version's `obtain` does, and the nested anonymous constructor `⟨hp, hq, hr⟩` is right-nested by convention:

```lean
theorem and_assoc_term {p q r : Prop} : (p ∧ q) ∧ r → p ∧ (q ∧ r) :=
  fun ⟨⟨hp, hq⟩, hr⟩ ↦ ⟨hp, hq, hr⟩

theorem and_assoc_tac {p q r : Prop} (h : (p ∧ q) ∧ r) : p ∧ (q ∧ r) := by
  obtain ⟨⟨hp, hq⟩, hr⟩ := h
  exact ⟨hp, hq, hr⟩
```

Style note, from writing both: the term version is shorter here, and for `And` it stays readable. That reverses as soon as the proof branches — which is the next section.

## 4. `∨` is a sum: `Or.inl` / `Or.inr`, `Or.elim`, `rcases`

`Or` has two constructors, so a proof of `p ∨ q` carries a *tag* saying which side it came from, plus the proof of that side. Eliminating it means handling both cases — `Or.elim` as a term, `rcases … with hp | hq` as a tactic. This is the first place the term version gets visibly worse: the eliminator takes two functions as arguments, and nesting them by hand is exactly the bookkeeping tactics exist to carry.

```lean
theorem or_comm_term {p q : Prop} : p ∨ q → q ∨ p :=
  fun h ↦ h.elim (fun hp ↦ Or.inr hp) (fun hq ↦ Or.inl hq)

theorem or_comm_tac {p q : Prop} (h : p ∨ q) : q ∨ p := by
  rcases h with hp | hq
  · exact Or.inr hp
  · exact Or.inl hq
```

The general eliminator, both ways:

```lean
theorem or_elim_term {p q r : Prop} : (p → r) → (q → r) → p ∨ q → r :=
  fun f g h ↦ h.elim f g

theorem or_elim_tac {p q r : Prop} (f : p → r) (g : q → r) (h : p ∨ q) : r := by
  rcases h with hp | hq
  · exact f hp
  · exact g hq
```

## 5. `→` is a function: modus ponens is application

There is almost nothing to say here, which is the point. Implication needs no eliminator, no constructor tactic, no case split — it is a function type, and using it is applying it:

```lean
theorem mp_term {p q : Prop} : (p → q) → p → q :=
  fun f hp ↦ f hp

theorem mp_tac {p q : Prop} (f : p → q) (hp : p) : q := by
  exact f hp
```

The tactic version adds nothing over the term version for this theorem, and that is diagnostic: when a proof is just function application, write the term. Reserve tactics for proofs with branching, rewriting, or search. (MIL §3.1 pairs implication with the universal quantifier for the same reason: `∀ x, p x` is a dependent function type, and `intro` is lambda abstraction. The quantifier workout proper is Day 5's set/function material, where `∀` appears in statements about images and preimages.)

## 6. `¬` is a function into `False`; `¬¬p → p` is where classical logic enters

`¬ p` is notation for `p → False`, so proving `¬¬p` from `p` is just feeding the negation its argument:

```lean
theorem not_not_intro_term {p : Prop} : p → ¬¬p :=
  fun hp hnp ↦ hnp hp

theorem not_not_intro_tac {p : Prop} (hp : p) : ¬¬p := by
  intro hnp
  exact hnp hp
```

The contrapositive is the same shape — compose the implication with the negation:

```lean
theorem contrapositive_term {p q : Prop} : (p → q) → ¬q → ¬p :=
  fun f hnq hp ↦ hnq (f hp)

theorem contrapositive_tac {p q : Prop} (f : p → q) (hnq : ¬q) : ¬p := by
  intro hp
  exact hnq (f hp)
```

The reverse direction, `¬¬p → p`, is *not* provable from the definitions above. It needs classical logic, and in Lean that means an axiom — `Classical.byContradiction`, or equivalently `Classical.em` (excluded middle) or `Classical.choice`. The file marks the boundary explicitly: `not_not_elim_tac` is the only proof in `Day04.lean` that uses `by_contra`, and it is the only non-constructive step in the file.

```lean
theorem not_not_elim_tac {p : Prop} (h : ¬¬p) : p := by
  by_contra hnp
  exact h hnp
```

Two things worth knowing now, because they recur all series:

- `by_contra h` changes the goal to `False` and adds `h : ¬p` to context. It is a tactic wrapper around `Classical.byContradiction`; `#print axioms not_not_elim_tac` would show `Classical.choice` in the dependency list. The kernel still checks everything — classical axioms are *declared* axioms, not holes — but a proof that depends on them is not a construction, and `#print axioms` is how you tell.
- Mathlib is classical throughout. Almost nothing in the library avoids `Classical.choice`, so "constructive" is a property you track per-proof, not a property of the environment. The habit to build: when a proof needs `by_contra`, `push_neg`, or `Classical.em`, say so in a comment — the classical step is a design decision, not an accident.

De Morgan, one direction, is constructive and a good check that you believe `¬` is a function:

```lean
theorem not_or_term {p q : Prop} : ¬(p ∨ q) → ¬p ∧ ¬q :=
  fun h ↦ ⟨fun hp ↦ h (Or.inl hp), fun hq ↦ h (Or.inr hq)⟩

theorem not_or_tac {p q : Prop} (h : ¬(p ∨ q)) : ¬p ∧ ¬q := by
  constructor
  · intro hp
    exact h (Or.inl hp)
  · intro hq
    exact h (Or.inr hq)
```

The converse, `¬p ∧ ¬q → ¬(p ∨ q)`, is also constructive; the direction that needs classical logic is `¬(p ∧ q) → ¬p ∨ ¬q`. (In Mathlib, `not_and_or` is the classical full De Morgan; the file's comment points at it rather than re-proving it.)

## 7. `↔` is a pair of implications

`Iff` is a structure with two fields, `mp` and `mpr`, so `⟨f, g⟩` constructs it and `constructor` splits it. Nothing new mechanically — the interest is that `↔` is *defined* this way, so every biconditional proof is two implication proofs and nothing else:

```lean
theorem iff_intro_term {p q : Prop} : (p → q) → (q → p) → (p ↔ q) :=
  fun f g ↦ ⟨f, g⟩

theorem iff_intro_tac {p q : Prop} (f : p → q) (g : q → p) : p ↔ q := by
  constructor
  · exact f
  · exact g
```

## 8. Curry–Howard: the dictionary, and what it does *not* say

The correspondence, as a table:

| Logic | Type theory |
|---|---|
| proposition `p : Prop` | type `p` |
| proof of `p` | term of type `p` |
| `p → q` | function type `p → q` |
| `p ∧ q` | product type `p × q` (`Prod`, `And`) |
| `p ∨ q` | sum type `p ⊕ q` (`Sum`, `Or`) |
| `¬ p` | function type `p → Empty` (`p → False`) |
| `True` / `False` | `Unit` / `Empty` |
| `p ↔ q` | pair of functions, `(p → q) × (q → p)` |
| `∀ x, p x` | dependent function type `(x : α) → p x` |
| `∃ x, p x` | dependent pair type `(x : α) × p x` (`Exists`) |

The `#check` tour at the end of `Day04.lean` prints the types behind the dictionary — `And.intro`, `Or.elim`, `Iff.intro`, `Classical.byContradiction`, `not_not_intro`, and the type-level names `Prod`, `Sum`, `Empty`, `Unit`:

```lean
#check @And.intro
#check @Or.elim
#check @Iff.intro
#check @Classical.byContradiction
#check @not_not_intro
#check @Prod
#check @Sum
#check @Empty
#check @Unit
```

What the dictionary does *not* say, and the part that matters for Phase 2:

- **It does not say proofs are programs you run.** A proof term typechecks; it is not executed for its value. The computational content of a proof is a red herring for a prover — what matters is that the kernel can *check* the term cheaply, which is what makes Lean a verifier.
- **It does not say `Prop` is the same as `Type`.** `Prop` is impredicative and proof-irrelevant: any two proofs of the same proposition are definitionally equal, and you cannot eliminate a `Prop` into `Type` except through `Sort`-restricted eliminators. That is why `Or.elim` can target a `Prop` but `Or.rec` into data needs care — and why a prover's search produces *proofs*, not programs.
- **It does not make classical logic free.** Excluded middle and choice are axioms, not constructions. They are checked by the kernel like everything else, but they mark a proof as non-constructive, and `#print axioms` is the audit trail. A prover that learns to reach for `by_contra` everywhere is learning a shortcut, not a construction — a failure class to watch in Phase 2 (Day 21 retro).
- **It is the reason Lean is a good verifier and a hard search space.** Every tactic step is a term-construction step, so a prover's output is always kernel-checkable — but the space of terms is enormous, and the dictionary says nothing about *which* term to build. That gap is the whole of Phase 2.

## 9. Exercises

1. Prove `¬(p ∧ q) → (p → ¬q)` as a term *and* as a tactic script, and say in one sentence why this direction is constructive while `¬(p ∧ q) → ¬p ∨ ¬q` is not. *Hint: the conclusion is an implication — `intro` it, then feed the conjunction.*
2. Prove `p ∨ q → q ∨ p` (already in the file) a third way: with `Or.elim` applied *as a term inside a tactic block*, i.e. `exact Or.elim …`. Then say which of the three versions you would actually write in a real proof and why.
3. Run `#print axioms not_not_elim_tac` and `#print axioms not_not_intro_term` in a scratch file (import `Ai4math.Day04` and add the commands — do not edit `Day04.lean` itself). Record which axioms each depends on, and explain in one sentence why the second list is empty of classical axioms.

Solutions go in `lean/Ai4math/Day04.lean`, below the Day 4 proofs, before you commit. If an exercise resists for more than 15 minutes, write down the goal state Lean shows you — that goal state *is* the question.

## 10. What "done" looks like

- `lake build` passes with no errors and no `sorry` anywhere in `Ai4math/` (search the files for `sorry` — it must return nothing).
- You can state, in one sentence each: what `And` / `Or` / `¬` / `↔` are as types; why `¬¬p → p` needs a classical axiom and `p → ¬¬p` does not; and what the tactic version of a proof gives you that the term version doesn't (and vice versa).
- You can point at the one non-constructive proof in `Day04.lean` and name the axiom it depends on.

**Tomorrow (Day 5):** Sets, functions, relations — MIL ch. 4. Formalized statements about images/preimages; a `#check` tour of the `Set` API.

## Troubleshooting

| Symptom | Fix |
|---|---|
| `function expected` on `h.2` | `h` is not an `And` — check the hypothesis's type; `.2` only projects structures. |
| `rcases h with hp \| hq` fails with "no goals" | `h` is not an `Or` (or `And` with the wrong pattern shape) — `#check h` first. |
| `by_contra` leaves goal `False` but no contradiction in sight | That is the point: you must now derive `False` from `h : ¬p` plus your hypotheses; look for a hypothesis that contradicts `h`. |
| `exact ⟨f, g⟩` fails for an `Iff` goal | `Iff` is a structure with fields `mp`/`mpr`, so the anonymous constructor works — if it fails, one of `f`/`g` has the wrong direction; check which. |
| `Or.elim` argument order confusion | Signature: `Or.elim : p ∨ q → (p → r) → (q → r) → r` — the disjunction comes first, then the two case functions. |
| `Unknown identifier 'not_not_intro'` | It exists in core Lean; if unqualified lookup fails, it is a namespace/import issue — `#check @not_not_intro` with the `@` makes it explicit. |
| Term version compiles but tactic version doesn't (or vice versa) | They build the same object, so a real difference means one of them proves a different statement — diff the two theorem statements, not the proofs. |
