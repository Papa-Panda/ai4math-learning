# AI4Math Learning — 90-day curriculum

One focused unit per day. Each day names its resource(s) from `resources.md` and states its deliverable — a day is done when the deliverable exists (a proof that compiles, a run experiment, a written summary), not when a page count is hit. Every daily note carries an outline plus a mermaid flowchart, per repo convention.

Structure follows the ChatGPT 90-day plan (weeks 1–2 Lean/Mathlib basics, 3–4 AI theorem proving, 5–6 synthetic data + RLVR, 7–8 discovery, 9–12 forming a research direction), re-sequenced where the knowledge map's cross-validation disagrees with ChatGPT: autoformalization and premise selection get their own full weeks (9–10) because they gate data quality, and evaluation/contamination gets a full week (11) because it is where Jun's verifier background pays off fastest.

## Phase 1 — Lean & Mathlib basics (Days 1–14)

| Day | Unit | Resource(s) | Deliverable |
|---|---|---|---|
| 1 | Lean 4 setup + first proofs | Lean docs; *Glimpse of Lean* intro | Project builds; 5 proofs, zero `sorry` (see `day-01-draft.md`) |
| 2 | Tactics & induction, zero-install | Natural Number Game; *Glimpse of Lean* | NNG through addition/multiplication worlds; notes on `induction` vs `cases` |
| 3 | Mathlib project setup + MIL ch. 1 | *Mathematics in Lean* ch. 1; Mathlib docs overview | `lake new … mathlib` project builds with cache; first `import Mathlib` proof |
| 4 | Logic & propositions as types | MIL ch. 2–3; *Theorem Proving in Lean 4* ch. 1–3 | Proofs of ∧/∨/→/¬ basics as terms *and* tactics; note on Curry–Howard |
| 5 | Sets, functions, relations | MIL ch. 4 | Formalized statements about images/preimages; `#check` tour of `Set` API |
| 6 | Topology in Mathlib | MIL Topology chapter | `Continuous` of `x ↦ x^2`, open/closed basics; note on how Mathlib organizes topology |
| 7 | Week 1 retro | — | One-page retro: what was slow (the "formalization detail tax"), what was fast; adjust pace |
| 8 | Sequences, limits, filters | MIL Analysis (sequences/limits) | `Tendsto` proofs; note on filters as the unifying abstraction |
| 9 | Measure theory in Mathlib | MIL Measure Theory chapter | Measurability of a simple function; note on where Mathlib's measure theory is thin |
| 10 | Differentiation & integration | MIL Analysis (differentiation) | `HasDerivAt` / `deriv` of polynomials; FTC statement located in Mathlib |
| 11 | Probability-flavoured formalization | MIL Measure Theory + Probability (if present); Mathlib API docs | Formalize a statement about a probability measure (e.g. `IsProbabilityMeasure` API tour); list gaps |
| 12 | Tactics deep dive | MIL tactics sections; *Formalising Mathematics* tactic catalogue | `simp` / `ring` / `linarith` / `aesop` comparison on the same 5 goals |
| 13 | Structuring a proof: `have`, `calc`, `obtain` | MIL; *Theorem Proving in Lean 4* | One medium proof (e.g. a limit computation) written three ways; note on readability |
| 14 | Phase 1 checkpoint | — | Formalize one undergraduate analysis theorem end-to-end (own choice); write the checkpoint note |

## Phase 2 — AI theorem proving (Days 15–28)

| Day | Unit | Resource(s) | Deliverable |
|---|---|---|---|
| 15 | The proving stack: LeanDojo & ReProver | LeanDojo arXiv:2306.15626 | Reading note: data extraction, Lean-as-gym, retrieval-augmented proving |
| 16 | Benchmarks: miniF2F & PutnamBench | arXiv:2109.00110; arXiv:2407.11214 | Note: what each benchmark measures, what it doesn't; which is closer to research math |
| 17 | DeepSeek-Prover-V2 | arXiv:2504.21801 | Reading note: subgoal decomposition + GRPO recipe, cold-start design |
| 18 | Goedel-Prover-V2 | arXiv:2508.03613 | Reading note: scaffolded synthesis + verifier-guided self-correction; compare with V2 |
| 19 | Run an open prover | LeanDojo-v2 repo; Goedel-Prover-V2 code | A prover running locally on 5 miniF2F problems; log of pass/fail + failure classes |
| 20 | AlphaProof & the RL landmark | *Nature* DOI 10.1038/s41586-025-09833-y; DeepMind blog | Reading note: RL + Lean at IMO silver level; what transfers to research math, what doesn't |
| 21 | Week 3 retro | — | Retro: prover failure taxonomy so far (missing knowledge / search / formalization / strategy) |
| 22 | FormalMATH & evaluation gaps | arXiv:2505.02735 | Note: why the broadest benchmark exposes analysis gaps (~28% Pass@32) |
| 23 | miniCTX & long-context proving | arXiv:2408.03350 | Note: proving with new in-file context — the realistic research setting |
| 24 | *From Solvers to Research* | arXiv:2607.07779 | Reading note: training, inference-time search, agentic workflows, repo-level tasks |
| 25 | Lean REPL & infra | LeanDojo-v2; Pantograph (via LeanDojo docs) | A local Lean REPL serving concurrent proof checks; notes on process pooling, import caching, timeouts |
| 26 | Premise selection I | Magnushammer arXiv:2303.04488 | Reading note: select-then-rerank architecture; why it beats Sledgehammer |
| 27 | Premise selection II (Lean) | LeanPremise arXiv:2506.07477; LeanSearch | Try LeanSearch on 10 of your own theorems; note retrieval hit rate |
| 28 | Phase 2 checkpoint | — | Design doc: what a prover for *your* analysis/probability corner would need; checkpoint note |

## Phase 3 — Synthetic data + RLVR (Days 29–42)

| Day | Unit | Resource(s) | Deliverable |
|---|---|---|---|
| 29 | STaR & rejection sampling | arXiv:2203.14465 | Reading note: the self-improvement loop that underlies RFT and R1-style pipelines |
| 30 | MetaMath question bootstrapping | arXiv:2309.12284 | Note: forward/backward bootstrapping recipe; what transfers to analysis problems |
| 31 | FastMCTS sampling | arXiv:2502.11476 | Note: MCTS-inspired sampling vs rejection sampling; step-level signals |
| 32 | Trace quality: EntroCoT | arXiv:2601.03769 | Note: filtering "right answer, wrong reasoning" traces |
| 33 | Build a small generator I | MetaMath + FastMCTS notes | Generator for a probability problem family with a computable oracle (design + skeleton) |
| 34 | Build a small generator II | Day 33 code | Generator running; first 100 problems with verified answers; difficulty distribution measured |
| 35 | Week 5 retro | — | Retro: generator quality vs. effort; what the oracle buys you |
| 36 | DeepSeek-R1 & the RLVR recipe | arXiv:2501.12948; CME 295 Lecture 4 | Reading note: pure GRPO + rule-based rewards; what generalizes beyond math |
| 37 | Process supervision | arXiv:2305.20050; arXiv:2312.08935 | Note: PRM vs ORM, PRM800K, Math-Shepherd automatic labels |
| 38 | Generative PRMs | arXiv:2504.16828; arXiv:2504.00891; arXiv:2502.06737 | Note: ThinkPRM / GenPRM / VersaPRM; when a generative verifier beats a discriminative one |
| 39 | RLVP-Physics: continuous verifiable rewards | arXiv:2607.10474 | Reading note: PDE-residual + function-space rewards; zero-shot transfer to held-out PDEs — the most direct PDE×RLVR match |
| 40 | RLVP-Penalties: reward design theory | arXiv:2607.07435 | Note: dense penalties on the path, outcome-only reward; the four design rules (incl. the inaction trap) |
| 41 | Verifier audit: fuzz your own verifier | arXiv:2606.01066 📋; math-verify | Fuzz one verifier you use; measure false-positive/false-negative rates; hardening list |
| 42 | Phase 3 checkpoint | — | Checkpoint note: the theory-conditioned generator + verifier design for the 2611.34751 sequel, with the length-matched evaluation protocol |

## Phase 4 — Discovery (Days 43–56)

| Day | Unit | Resource(s) | Deliverable |
|---|---|---|---|
| 43 | FunSearch | *Nature* DOI 10.1038/s41586-023-06924-6; DeepMind blog ⚠️ | Reading note: LLM + evolutionary search; cap-set constructions |
| 44 | AlphaEvolve | arXiv:2506.13131 | Reading note: evolving whole codebases; 4×4 matrix multiplication result |
| 45 | AlphaEvolve for pure math | arXiv:2511.02864 🔍 | Note: 67 problems incl. analysis; rediscovery vs. improvement vs. generalization |
| 46 | Ramanujan Machine | arXiv:1907.00205 | Note: pre-LLM conjecture generation; numeric discovery first, proof later |
| 47 | Symbolic regression with PySR | arXiv:2305.01582; SymPy docs | PySR running on a synthetic dataset; recovered formula + failure modes |
| 48 | Computational math toolkit | SymPy; Z3 | Note: when to call a CAS/SMT solver vs. reason in-language; verifier-backbone design |
| 49 | Week 7 retro | — | Retro: program search vs. theory induction — complementary, not competing |
| 50 | Theory induction, generalized | arXiv:2611.34751 (own paper) | Design: cross-distribution generalization test for induced theories — does the model find structure or fit patterns? |
| 51 | Hierarchical theory composition | Own paper § merging; ChatGPT knowledge-map §D | Design: local theories → higher abstraction; what "merge quality" means beyond accuracy |
| 52 | Knowledge representation I | TheoremGraph arXiv:2606.25363 | Reading note: 11.7M statements, 18.3M edges; what a math knowledge graph buys retrieval |
| 53 | Knowledge representation II | LeanSearch v2 arXiv:2605.13137; REAL-Prover arXiv:2505.20613 | Note: global premise-set recovery; retrieval mattering most beyond olympiad math |
| 54 | Test-time compute & scaling | arXiv:2408.03314 | Reading note: compute-optimal test-time scaling; verifier reliability as the binding constraint |
| 55 | Discovery + verification loop | Days 43–54 notes | Design doc: Generate → Explore → Induce → Formalize → Verify → Improve, for one problem family |
| 56 | Phase 4 checkpoint | — | Checkpoint note: the discovery research direction, narrowed to one problem family with an oracle |

## Phase 5 — Forming a research direction (Days 57–90)

### Week 9 — Autoformalization deep dive (Days 57–63)

| Day | Unit | Resource(s) | Deliverable |
|---|---|---|---|
| 57 | The autoformalization survey | arXiv:2505.23486 | Reading note: methods/datasets map (ProofNet, MMA, Herald, Lean Workbook, FormalAlign) |
| 58 | Founding paper | arXiv:2205.12615 | Note: what Codex/PaLM achieved in 2022 and what has changed since |
| 59 | Lean-STaR: interleaving thought and proof | arXiv:2407.10040 | Note: informal thoughts before each tactic; expert iteration on verified proofs |
| 60 | Compiler-in-the-loop: FormL4 | arXiv:2406.01940 | Note: Lean feedback as process supervision |
| 61 | Semantic alignment: FormalAlign | arXiv:2410.10135 | Note: compilation ≠ semantic alignment; the dual-loss scorer |
| 62 | Critics & diagnostics: CriticLean, FormalRx | arXiv:2507.06181; FormalRx (project page) | Note: judging formalizations; the 28-class SCI error taxonomy as a diagnostic vocabulary |
| 63 | Evaluation: ShadowBench & SA-Pass | arXiv:2608.29270 | Note: forward/backward shadow checks; 98.8% expert agreement; why compile rate misleads |

### Week 10 — Retrieval, infra, and the formal stack (Days 64–70)

| Day | Unit | Resource(s) | Deliverable |
|---|---|---|---|
| 64 | Herald: Mathlib-scale informalization | arXiv:2410.10878 | Note: 580k pairs; what dependency-aware informalization buys |
| 65 | DeepSeek-Prover as data engine | arXiv:2405.14333 | Note: 8M statement-proof pairs; the autoformalization-as-data-engine pattern |
| 66 | Kimina-Prover & the autoformalizer model | arXiv:2504.11354 | Note: Kimina-Autoformalizer-7B; mass-producing statements for RL |
| 67 | Dependency-aware retrieval | arXiv:2511.11990 | Note: retrieved Mathlib dependencies as formalization context |
| 68 | Lean REPL at scale | LeanDojo-v2; Day 25 notes | Benchmark: concurrent proof-check throughput, memory behavior, import-cache design |
| 69 | Metaprogramming I | *Metaprogramming in Lean 4* (first half) | A custom tactic or command (e.g. a small `have`-automation); note on `Expr`/`Syntax` |
| 70 | Metaprogramming II + *Functional Programming in Lean* | *Metaprogramming in Lean 4* (second half); *Functional Programming in Lean* | Note: when to write Lean code vs. tactics; the automation you'd actually use |

### Week 11 — Evaluation & contamination (Days 71–77)

| Day | Unit | Resource(s) | Deliverable |
|---|---|---|---|
| 71 | The 2026 survey, evaluation chapters | arXiv:2606.08728 (§ evaluation/contamination) | Note: saturation, contamination, reporting mismatches, pass@1 vs majority vs verifier-assisted pass@k |
| 72 | FrontierMath & the ceiling | arXiv:2411.04872; Epoch AI posts | Note: what FrontierMath measures; Tier 4 and research-level evaluation |
| 73 | ProcessBench & step-error localization | arXiv:2412.06559 | Note: earliest-erroneous-step task; why open PRMs generalize poorly |
| 74 | Reward hacking | Lil'Log "Reward Hacking in RL"; arXiv:2606.01066 📋 | Note: misspecification, Goodhart, over-optimization; verifier hardening checklist |
| 75 | Benchmark design: five dimensions | ChatGPT knowledge-map §4 | Design: correctness / proof correctness / generalization / knowledge acquisition / efficiency — applied to your problem family |
| 76 | Multimodal, briefly | AlphaGeometry 2 arXiv:2502.03544; MathVista arXiv:2310.02255 | Short note: neuro-symbolic geometry; why this stays P3 for you |
| 77 | Week 11 retro | — | Retro: evaluation as the binding constraint on every claim in this plan |

### Week 12 — The proposal (Days 78–84)

| Day | Unit | Resource(s) | Deliverable |
|---|---|---|---|
| 78 | Formalize one planted-family theorem | Own paper arXiv:2611.34751; MIL; LeanSearch | A planted-family theorem stated in Lean (statement first, proof second) |
| 79 | Prove it (or find out why it's hard) | Day 78 file; Mathlib API docs | Proof attempt logged; failure classes recorded (the "formalization detail tax" in action) |
| 80 | Theory-conditioned data, end to end | Days 33–34 generator + Days 36–42 verifier notes | One full loop: generate → verify → train-or-evaluate → measure with the length-matched protocol |
| 81 | Research proposal draft I | All phase checkpoints | Proposal draft: question, method, evaluation, what would falsify it |
| 82 | Research proposal draft II | Day 81 draft; red-team notes from the knowledge map | Revised proposal; explicit risks (reward hacking of the inducer, infra diminishing returns, benchmark overfitting) |
| 83 | Peer review of the proposal | Proposal + survey | Self-review against the 2026 survey's failure-mode catalogue; gaps listed |
| 84 | Phase 5 checkpoint | — | Checkpoint note: the direction, in one page, with the next experiment specified |

### Week 13 — First experiments & next 90 days (Days 85–90)

| Day | Unit | Resource(s) | Deliverable |
|---|---|---|---|
| 85 | Experiment 1: run the loop | Day 80 pipeline | First measured result (whatever it is); write it up honestly, including nulls |
| 86 | Experiment 1: analyze | Day 85 output | Analysis note: what the numbers do and don't show; next experiment specified |
| 87 | Experiment 2: the formal check | Day 78–79 Lean files | Induced theory (or lemma) checked by the kernel; note on what formalization caught |
| 88 | Write-up: the 90-day summary | All notes | Summary note: what was learned, what changed, what the next 90 days should be |
| 89 | Repo hygiene | `repo-structure.md` | README progress table complete; `resources.md` updated with everything found along the way |
| 90 | Day 90 retro & next plan | — | Retro + the next 90-day plan (one page): the direction, the next three experiments, the next skill to acquire |

## Pacing notes

- **A day is ~60–120 minutes.** Reading days are shorter; building days (19, 25, 33–34, 68, 78–80, 85–87) are longer. If a day slips, move the deliverable, not the date — the log should show the slip.
- **The plan is a default, not a contract.** If a phase-1 week shows the formalization detail tax is the binding constraint, spend an extra week there and cut a week from Phase 4 — record the swap with a dated note at the top of this file.
- **Weekend rule (suggested):** weekdays for new units; one weekend slot for the retro/checkpoint, the other genuinely off. Jun's recovery rules apply here too — this is a 90-day plan, not a sprint.
