# ai4math-learning

A 90-day, one-note-per-day learning series on AI for Mathematics — from a Stanford math PhD (analysis / PDE / probability) with 6–7 years of large-scale ML infra and LLM post-training experience, now working on AI4Math at Meta AAI.

The goal is not to collect papers. It is to become a researcher who can pose a mathematical problem, design the training method, build the verification system, and run the experiment — Mathematics + LLM Post-training + Knowledge Discovery + Formal Verification.

## How it works

- **One focused unit per day.** A day is done when its stated deliverable exists (a proof that compiles, a run experiment, a written summary) — not when a page count is hit.
- **Every note carries an outline plus a mermaid flowchart.** No note without both.
- **Links are load-bearing.** Every paper is cited as `arXiv:<id>` with a link; every claim that comes from a paper names the paper. Anything unverified is marked `UNVERIFIED`, never silently asserted.
- **Lean code must compile.** Snippets in notes are copied from files in `lean/`, not typed from memory.
- **Math rendering:** inline math `$...$` with spaces outside and tight inside delimiters; `$$...$$` display blocks as their own paragraph.

## Contents

- [`resources.md`](resources.md) — master resource index: textbooks, verified papers, benchmarks, courses, blogs, tools, per subfield.
- [`curriculum.md`](curriculum.md) — the 90-day plan. Phases: weeks 1–2 Lean 4 / Mathlib basics; weeks 3–4 AI theorem proving; weeks 5–6 synthetic data + RLVR; weeks 7–8 mathematical discovery; week 9 autoformalization; week 11 evaluation & contamination; weeks 9–12 forming a research direction.
- [`notes/`](notes/) — one learning note per day (`day-NN-<slug>.md`).
- [`papers/`](papers/) — one reading note per paper, named by slug.
- [`lean/`](lean/) — a real Lean project (lake + Mathlib), not just snippets.
- [`experiments/`](experiments/) — small scripts: generators, verifier audits, evals.

## Progress

| Day | Topic | Status |
|-----|-------|--------|
| 01 | Lean 4 setup + first proofs | ✅ done |
| 02 | Natural Number Game + Glimpse of Lean | ✅ done |
| 03 | Mathlib project setup + MIL ch. 1 | ✅ done |
| 04 | Logic & propositions as types | ✅ done |
| 05 | Sets, functions, relations | ✅ done |
| 06 | Topology in Mathlib | ✅ done |
| 07 | Week 1 retro | ✅ done |
| 08 | Sequences, limits, filters | ✅ done |
| 09 | Measure theory in Mathlib | ✅ done |
| 10 | Differentiation & integration | ✅ done |
| 11 | Probability-flavoured formalization | planned |

## Background

The field map behind this series: eight subfields (informal reasoning, formal mathematics, autoformalization, mathematical discovery, computational mathematics, multimodal reasoning, math data / training / evaluation, knowledge representation). The largest gap for this background is Lean 4 / Mathlib / autoformalization; the most differentiated home turf is theory induction and composition — see the first-author paper [What Is a Theory Worth to an LLM Solver? (arXiv:2611.34751)](https://arxiv.org/abs/2611.34751).

Sibling repos: [post-training](https://github.com/Papa-Panda/post-training) (public, 45-day post-training series), [ai4math-rlvr-data](https://github.com/Papa-Panda/ai4math-rlvr-data) (private, AI4Math/RLVR data papers), [synthetic-data](https://github.com/Papa-Panda/synthetic-data) (private, synthetic-data series).
