# AI4Math Learning Resources

Built on the knowledge map in `../ai4math-knowledge-map-20261201-0545/` (`report.md`, `gemini-knowledge-map.md`, `chatgpt-knowledge-map.md`) — this file is the **resource layer** on top of it: where to learn each subfield, not what the subfield is.

**Learner:** Stanford math PhD (analysis, PDE, probability) · 6–7 years large-scale ML infra · LLM post-training at Meta AAI · first AI4Math paper arXiv:2611.34751 (theory induction/merging).
**Priorities:** P0 = Lean 4 / Mathlib / autoformalization / formal proving; P1 = theory-driven data, verifier/RLVR, discovery, knowledge representation; P2 = computational math; P3 = multimodal geometry (lowest).

## Verification legend

- ✅ — arXiv ID fetched directly at `arxiv.org/abs/<id>` on 2026-12-01 and the title matched.
- 🔍 — verified via search results rendering the live page (direct fetch hit a rate limit or was not attempted).
- 📋 — taken from the knowledge-map `report.md`, which verified it live there; not re-fetched in this sweep.
- ⚠️ **UNVERIFIED** — could not be verified; do not cite without checking. See §10.

Every arXiv link below is `https://arxiv.org/abs/<id>` unless noted otherwise. **Corrections established in this sweep:** AlphaProof, FunSearch and AlphaGeometry have **no arXiv ID** (Nature papers — cite the DOI); ReProver has **no standalone arXiv ID** (introduced inside the LeanDojo paper); "FLean" as an autoformalization resource **does not exist** (likely confusion with FormL4); Kimina-Autoformalizer is a **model** described inside the Kimina-Prover paper, not a standalone paper.

## 0. Entry points — read these first

| Resource | Type | Link | Why |
|---|---|---|---|
| *Artificial Intelligence for Mathematical Reasoning: An Integrated Survey* — Raiyan et al., 2026 | Survey ✅ | arXiv:2606.08728 | The field map: four axes (informal, formal, discovery, training/inference), benchmark catalogue, saturation/contamination, failure modes. Companion repo: https://github.com/Starscream11813/awesome-AI4Math 🔍 |
| *Autoformalization in the Era of Large Language Models: A Survey* — Weng et al., 2025 | Survey ✅ | arXiv:2505.23486 | The autoformalization map; its Tables 1–2 index nearly every model/dataset in §2. |
| *Mathematical Language Models: A Survey* — Liu et al., 2023 (rev. 2025) | Survey ✅ | arXiv:2312.07622 | Compiles 60+ math datasets (training, benchmark, augmented). |
| *What Is a Theory Worth to an LLM Solver?* — Gao & Bi, 2026 | Paper ✅ | arXiv:2611.34751 | Jun's own paper — the anchor. Theory induction/merging; the sequel direction is theory-driven data + formal verification. |

## 1. Lean 4 & formal theorem proving (P0)

### 1.1 Textbooks & tutorials — in suggested reading order

| Title | Author(s) | Edition | Link | Why |
|---|---|---|---|---|
| *A Glimpse of Lean* | Patrick Massot | Lean 4, actively maintained | https://github.com/PatrickMassot/GlimpseOfLean 🔍 | "Theorem proving in Lean for the impatient" — real theorems in a few hours. **Best first step.** |
| *Natural Number Game* (Lean 4) | Buzzard, Eugster, Pedramfar, Bentkamp, Massot | Lean 4 (NNG4) | https://adam.math.hhu.de/#/g/leanprover-community/nng4 🔍 (source: https://github.com/leanprover-community/NNG4) | Browser game proving ℕ facts from Peano axioms; zero-install tactics warm-up. |
| *Mathematics in Lean* | Jeremy Avigad, Patrick Massot | Release v4.34.0, Oct 28, 2026 (living document) | https://leanprover-community.github.io/mathematics_in_lean/ 🔍 (PDF: `…/mathematics_in_lean.pdf`) | **The** standard textbook for formalizing real mathematics in Lean 4 + Mathlib. Read the Topology / Measure Theory / Analysis chapters first — home turf. |
| *Theorem Proving in Lean 4* | Avigad, de Moura, Kong, Ullrich | Current Lean 4 edition | https://lean-lang.org/theorem_proving_in_lean4/ 🔍 | Foundations: dependent type theory, propositions-as-types, tactics. The "why it works" companion to MIL. |
| *Formalising Mathematics* (course handbook) | Kevin Buzzard | Release 0.1, May 23, 2024 (Lean 4 ed.) | https://www.ma.imperial.ac.uk/~buzzard/xena/formalising-mathematics-2024/formalisingmathematics.pdf 🔍 | Imperial course notes + tactic catalogue, written for mathematicians, project-based. |
| *The Mechanics of Proof* | Heather Macbeth | 2022–2024 (Fordham Math 2001) | https://hrmacbeth.github.io/math2001/ 🔍 | Rigorous-proof writing paired with Lean; below Jun's math level, but a useful tactics-first on-ramp if MIL feels steep. |
| *Functional Programming in Lean* | David Thrane Christiansen | 2023–2024 (Lean 4.1.0) | https://leanprover.github.io/functional_programming_in_lean/ 🔍 | Lean as a programming language (structures, type classes, monads). Needed once he writes tactics/automation, not for first proofs. |
| *Metaprogramming in Lean 4* | Paulino, Testa, Ayers, Böving, Limperg, Gadgil, Bhat | Lean 4 | https://leanprover-community.github.io/lean4-metaprogramming-book/ 🔍 | The only dedicated metaprogramming tutorial — custom tactics, DSLs. Phase 2 material. |
| *Software Foundations, Vol. 1: Logical Foundations* | Benjamin C. Pierce et al. | v7.1, Aug 2026 | https://softwarefoundations.org 🔍 | The standard Curry–Howard introduction (propositions as types, proofs as programs). Coq/Rocq-based — read for concepts, not tactics. |
| *Homotopy Type Theory: Univalent Foundations of Mathematics* | The Univalent Foundations Program, IAS | 2013 | https://homotopytypetheory.org/book/ 🔍 | Written for mathematicians with no type-theory background. Optional/deeper; the conceptual foundations of dependent type theory. |

### 1.2 Official docs & community

| Resource | Link | Note |
|---|---|---|
| Lean project page | https://leanprover.github.io/ 🔍 | Entry point; install via `elan`. |
| *The Lean Language Reference* (official manual) | https://lean-lang.org/doc/reference/latest/ 🔍 | Comprehensive reference (v4.37.0-rc1 at sweep time); not a tutorial. |
| Mathlib documentation overview | https://leanprover-community.github.io/documentation.html 🔍 | Divio-organized index of all tutorials, how-tos, references — the single best map of the ecosystem. |
| Mathlib API docs (auto-generated) | https://leanprover-community.github.io/mathlib4_docs/ 🔍 | Every Mathlib definition/theorem, browsable. |
| Lean Zulip chat | https://leanprover.zulipchat.com/ 🔍 | The live community (~6,900 users); streams `#new members`, `#mathlib4`, `#Machine Learning for Theorem Proving`. Public archive: https://leanprover-community.github.io/archive/ |
| GitHub orgs | https://github.com/leanprover-community · https://github.com/leanprover 🔍 | Mathlib / MIL / NNG4, and Lean 4 core. |
| Lean package registry (Reservoir) | https://reservoir.lean-lang.org/ 🔍 | Find Lean packages incl. `mathlib`, `mil`, `glimpseOfLean`. |
| LeanSearch (semantic search over Mathlib) | https://leansearch.net 🔍 | Natural-language → Mathlib theorem search. See also §3. |

### 1.3 Key papers

| Paper | Authors, year | ID / link | Why |
|---|---|---|---|
| LeanDojo: Theorem Proving with Retrieval-Augmented Language Models | Kaiyu Yang et al., 2023 (NeurIPS oral) | ✅ arXiv:2306.15626 | Open infrastructure for neural proving in Lean (data extraction, Lean-as-gym, 98,734-theorem benchmark). **ReProver is introduced inside this paper** — no separate ID. |
| DeepSeek-Prover-V2: Advancing Formal Mathematical Reasoning via RL for Subgoal Decomposition | Ren et al. (DeepSeek-AI), 2025 | ✅ arXiv:2504.21801 | SOTA open prover at release: 88.9% miniF2F-test, 49/658 PutnamBench; cold-start via DeepSeek-V3 subgoal decomposition + GRPO. The recipe to study. |
| Goedel-Prover-V2: Scaling Formal Theorem Proving with Scaffolded Data Synthesis and Self-Correction | Yong Lin et al., 2025 (ICLR 2026) | ✅ arXiv:2508.03613 | Open SOTA at release: 90.4% miniF2F (self-correction), 86 PutnamBench; verifier-guided self-correction + scaffolded synthesis. |
| DeepSeek-Prover: Advancing Theorem Proving in LLMs through Large-Scale Synthetic Data | Xin et al., 2024 | ✅ arXiv:2405.14333 | The canonical autoformalization-as-data-engine paper: 8M statement-proof pairs. |
| Kimina-Prover Preview: Towards Large Formal Reasoning Models with RL | Wang et al. (Moonshot AI / Numina), 2025 | ✅ arXiv:2504.11354 | Trains/open-sources Kimina-Autoformalizer-7B (§2.1/App. C.2) to mass-produce Lean 4 statements for RL. |
| AlphaProof — "Olympiad-level formal mathematical reasoning with reinforcement learning" | Hubert et al. (Google DeepMind), 2025 | ⚠️ **No arXiv ID.** *Nature* 651, 607–613 (2026); DOI: 10.1038/s41586-025-09833-y 🔍 (verified via PubMed PMID 41225005) | IMO 2024 silver-medal level (28/42, with AlphaGeometry 2); the RL + Lean landmark. Cite the *Nature* paper / DeepMind blog, not an arXiv ID. |
| HOList: An Environment for Machine Learning of Higher-Order Theorem Proving | Bansal et al. (Google), 2019 (ICML) | ✅ arXiv:1904.03241 | Pre-Lean foundational work (HOL Light RL + DeepHOL). History/context, not Lean 4. |
| *From Solvers to Research: LLM-Driven Formal Mathematics* | 2026 | 📋 arXiv:2607.07779 | LLM-driven formal maths beyond benchmarks: training, inference-time search, agentic workflows, repo-level tasks. |
| miniF2F: A Cross-System Benchmark for Formal Olympiad-Level Mathematics | Kunhao Zheng et al., 2021 (ICLR 2022) | ✅ arXiv:2109.00110 | 488 Olympiad problems (AMC/AIME/IMO); the benchmark every prover paper reports on. Repo: https://github.com/openai/miniF2F |
| PutnamBench: Evaluating Neural Theorem-Provers on the Putnam Mathematical Competition | Tsoukalas et al., 2024 (NeurIPS) | ✅ arXiv:2407.11214 | 640 Putnam problems, 1,692 formalizations (Lean 4 / Isabelle / Coq); much harder than miniF2F, closest to undergraduate/research math. Repo: https://github.com/trishullab/PutnamBench |
| Lean Workbook: A Large-Scale Lean Problem Set Formalized from Natural Language Math Problems | Ying et al., 2024 (NeurIPS) | ✅ arXiv:2406.03847 | 57K autoformalized NL↔Lean 4 pairs — the key autoformalization dataset/pipeline paper. |
| FormalMATH: Benchmarking Formal Mathematical Reasoning of Large Language Models | Yu et al., 2025 (EMNLP 2026 Findings) | ✅ arXiv:2505.02735 | 5,560 Lean 4 problems, Olympiad → undergraduate incl. calculus/analysis; strongest model only ~28% Pass@32 — exposes real gaps, esp. analysis. |
| miniCTX: Neural Theorem Proving with (Long-)Contexts | Hu et al., 2024 | 🔍 arXiv:2408.03350 | Proves theorems depending on *new* in-file context (definitions/lemmas, tens of thousands of tokens) from real Lean projects — the realistic setting for research-level formalization. |

### 1.4 Courses & workshops

- **Kevin Buzzard, "Formalising Mathematics", Imperial College London** — handbook (above) + Lean 4 repo, project-based, aimed at final-year undergrad/MSc mathematicians. 2023 course repo: https://github.com/ImperialCollegeLondon/formalising-mathematics-2023 🔍. The closest thing to a graduate-level Lean course; best structured follow-on after MIL.
- **"Lean for the Curious Mathematician"** — workshop series for working mathematicians (virtual Jul 2020; ICERM Jul 2022). 2022 edition: https://icerm.brown.edu/program/topical_workshop/tw-22-lean 🔍; tutorial repo: https://github.com/leanprover-community/lftcm2020. Good lecture-style supplement.

### 1.5 Blogs

- **Xena Project blog (Kevin Buzzard)** — https://xenaproject.wordpress.com/ 🔍 — active; Nov 21, 2026 post "Lean for the working mathematician" (guest post by PDE mathematician Mitchell Taylor on formalizing his papers in Lean with AI — directly on-point). Opinionated, research-level writing on Lean + AI in maths since 2017.
- **Terence Tao, "What mathematicians should know about the Lean Theorem Prover"** (guest post by Thomas Hales), *What's new*, Oct 9, 2026 — https://terrytao.wordpress.com/2026/10/09/what-mathematicians-should-know-about-the-lean-theorem-proverquestions-of-reliability-and-ai/ 🔍 — the essential 2026 status report: autoformalization "has become a practical reality in 2026", plus the "Summer of Soundness Bugs" warning.
- **Terence Tao, "The integrated explicit analytic number theory network"** (slides, Sep 2026) — https://teorth.github.io/tao-web/slides/ieantn-ipam-2026.pdf 🔍 — live case study of autoformalization at research scale.

## 2. Autoformalization (P1)

### 2.1 Papers

| Paper | Authors, year | ID / link | Why |
|---|---|---|---|
| *Autoformalization with Large Language Models* | Wu et al., 2022 | ✅ arXiv:2205.12615 | The founding LLM-autoformalization paper (Codex/PaLM, 25.3% perfect formalizations on miniF2F-style problems). |
| *Lean-STaR: Learning to Interleave Thinking and Proving* | Lin et al., 2024 (ICLR 2025) | ✅ arXiv:2407.10040 | Model emits informal "thoughts" before each tactic, then expert-iterates on Lean-verified proofs. Cleanest template for informal↔formal interleaving in post-training. |
| *Process-Driven Autoformalization in Lean 4* (introduces **FormL4**) | Lu et al., 2024 | ✅ arXiv:2406.01940 | Builds FormL4 from Mathlib 4 with LLM informalization + manual QC; Lean compiler feedback as process supervision. Best worked example of compiler-in-the-loop training. |
| *Herald: A Natural Language Annotated Lean 4 Dataset* | Gao et al., 2024 (ICLR 2025) | 🔍 arXiv:2410.10878 | Dependency-aware, hierarchy-first informalization of all of Mathlib 4 (580k statement pairs); Herald Translator 93.2% Pass@128 on miniF2F-test formalization. |
| *FormalAlign: Automated Alignment Evaluation for Autoformalization* | Lu et al., 2024 | 🔍 arXiv:2410.10135 | Key insight: Lean compilation checks syntax, not *semantic alignment* with the informal statement. Dual-loss alignment scorer beats GPT-4 as a judge. |
| *CriticLean: Critic-Guided RL for Mathematical Formalization* | Peng et al. (ByteDance Seed / Nanjing), 2025 | 🔍 arXiv:2507.06181 | Shifts focus from generation to the *critic* judging semantic fidelity; produces FineLeanCorpus. Directly relevant to RL reward design. |
| *FormalRx: Rectify and eXamine Semantic Failures in Autoformalization* | Wang et al., 2026 (ICML 2026) | ⚠️ arXiv ID not established; project page verified: https://lark-ai-lab.github.io/formalrx/ · benchmark: https://huggingface.co/datasets/LARK-Lab/FormalRx-Test | SCI Error Taxonomy: 28 error classes (Semantic / Constraint / Implementation) with strict priority ordering; FormalRx-8B does verdict + categorization + localization + correction. The diagnostic vocabulary for autoformalization errors. |
| *ShadowBench: Toward Reliable Automatic Evaluation of Semantic Alignment in Autoformalization* | Han et al., 2026 (EMNLP 2026) | 🔍 arXiv:2608.29270 | SA-Pass: a formal statement passes only if it compiles, implies each "shadow" (forward check), and is implied by their conjunction (backward check). 178 postgraduate- to research-level problems; 98.8% agreement with expert judgments. Repo: https://github.com/ldilab/shadowbench |
| *Improving Autoformalization Using Direct Dependency Retrieval* | 2025 | 🔍 arXiv:2511.11990 (authors not captured) | Retrieved Mathlib dependencies as context for formalization — the retrieval-meets-autoformalization bridge. |
| *ProofNet: Autoformalizing and Formally Proving Undergraduate-Level Mathematics* | Azerbayev et al., 2023 | ✅ arXiv:2302.12433 | 371 undergraduate textbook problems (analysis, algebra, topology) with parallel NL/formal statements — the benchmark closest to a working mathematician's content. |
| *Multilingual Mathematical Autoformalization* (introduces **MMA**) | Jiang et al., 2023 (NeurIPS 2024) | ✅ arXiv:2311.03755 | Reverse-translates Isabelle AFP + Mathlib 4 into English with GPT-4 → 332k informal–formal pairs; multilingual formal training transfers even to monolingual tasks. |

### 2.2 Datasets

| Dataset | Page | Notes |
|---|---|---|
| ProofNet | https://github.com/zhangir-azerbayev/ProofNet · HF `hoskinson-center/proofnet` 🔍 | 371 problems, Lean 3 originals. |
| miniF2F | https://github.com/openai/miniF2F 🔍 | 244 test + 244 valid. |
| Lean Workbook | https://huggingface.co/datasets/InternLM/Lean-Workbook · code https://github.com/InternLM/InternLM-Math 🔍 | 57,231 pairs + Lean Workbook Plus (82,893). |
| MMA | Paper arXiv:2311.03755 ✅ | 332k pairs, Isabelle + Lean 4; dataset hosting URL ⚠️ not verified. |
| Herald | Model https://huggingface.co/FrenzyMath/Herald_translator · code https://github.com/frenzymath/herald_translator 🔍 | 580k statement pairs from Mathlib 4. |
| FormalAlign | https://github.com/rookie-joe/FormalAlign 🔍 | Alignment-eval data + code. |
| FineLeanCorpus | https://huggingface.co/datasets/m-a-p/FineLeanCorpus · code https://github.com/multimodal-art-projection/CriticLean 🔍 | ⚠️ Size discrepancy: paper says 285,957 entries; HF page shows 509k rows (likely an expanded version). |
| FormalRx-Test | https://huggingface.co/datasets/LARK-Lab/FormalRx-Test 🔍 | 7,030 samples, fine-grained diagnostic annotations. |

## 3. Premise selection & mathematical knowledge representation (P1)

| Paper | Authors, year | ID / link | Why |
|---|---|---|---|
| *Magnushammer: A Transformer-Based Approach to Premise Selection* | Mikuła et al., 2023 (ICLR 2024) | ✅ arXiv:2303.04488 | Contrastive select-then-rerank premise retrieval for Isabelle; beats Sledgehammer (59.5% vs 38.3% on PISA). Reference architecture for neural premise selection. |
| *Premise Selection for a Lean Hammer* (introduces **LeanPremise** / **LeanHammer**) | Zhu et al., 2025 | 🔍 arXiv:2506.07477 | First end-to-end domain-general hammer for Lean (neural premise selection + Lean-auto translation + Duper/Aesop); solves 21% more goals than prior selectors. |
| *A Semantic Search Engine for Mathlib4* (**LeanSearch** v1) | Gao et al., 2024 | 🔍 arXiv:2403.13310 | Natural-language → Mathlib theorem search; live at https://leansearch.net |
| *LeanSearch v2: Global Premise Retrieval for Lean 4 Theorem Proving* | Gao et al., 2026 | 🔍 arXiv:2605.13137 | Reframes retrieval as *global* premise-set recovery; reasoning mode recovers 46.1% of premise groups, lifts downstream proof success 4% → 20%. Code: https://github.com/frenzymath/LeanSearch-v2 |
| *REAL-Prover: Retrieval Augmented Lean Prover for Mathematical Reasoning* | Shen et al., 2025 | 🔍 arXiv:2505.20613 | Retrieval-augmented stepwise Lean 4 prover; SOTA on college-level ProofNet (23.7% Pass@64) and FATE-M — best current evidence retrieval matters most beyond olympiad math. |
| *TheoremGraph: Bridging Formal and Informal Mathematics* | Kurgan et al., 2026 | 🔍 arXiv:2606.25363 | Closest thing to a math knowledge graph at scale: 11.7M informal theorem-like statements from arXiv with 18.3M dependency edges + Lean-Graph (388k Lean declarations, 11.3M typed edges). Live at https://theoremsearch.com |
| *Multi-Level Knowledge Graph for Formal Mathematics* | 2026 | ⚠️ OpenReview PDF: https://openreview.net/pdf?id=eZqzdol80P (authors not captured) | Knowledge graph from Mathlib (~190k statements, typed dependency edges, 660-class taxonomy); graph-structured retrieval beats LeanSearch/LeanFinder/LeanExplore on miniF2F with DeepSeek-Prover-V2-7B. |

## 4. Informal reasoning, RLVR, verifiers, test-time compute (P3 maintenance — already his home turf, but the canon)

### 4.1 Papers

| Paper | Authors, year | ID / link | Why |
|---|---|---|---|
| *Chain-of-Thought Prompting Elicits Reasoning in Large Language Models* | Wei et al., 2022 | ✅ arXiv:2201.11903 | CoT — the prompting substrate all later reasoning work builds on. |
| *Self-Consistency Improves Chain of Thought Reasoning in Language Models* | Wang et al., 2022 | ✅ arXiv:2203.11171 | Sample-many-paths + majority vote; canonical training-free test-time baseline (Maj@K). |
| *Training Verifiers to Solve Math Word Problems* | Cobbe et al., 2021 | ✅ arXiv:2110.14168 | Introduces GSM8K (8.5K grade-school problems); trained verifier selecting among samples beats fine-tuning — origin of outcome-verifier / best-of-N. |
| *Measuring Mathematical Problem Solving With the MATH Dataset* | Hendrycks et al., 2021 | ✅ arXiv:2103.03874 | MATH: 12,500 competition problems with step-by-step solutions; MATH-500 is the usual reporting slice. |
| *Let's Verify Step by Step* | Lightman et al. (OpenAI), 2023 | ✅ arXiv:2305.20050 | Process supervision beats outcome supervision on MATH; releases PRM800K (800K step-level human labels) — the canonical PRM training set. |
| *Math-Shepherd: Verify and Reinforce LLMs Step-by-step without Human Annotations* | Wang et al., 2023 | ✅ arXiv:2312.08935 | First major automatic process supervision (MCTS-style rollout labelling, no human step labels); used for verification/reranking and step-by-step PPO. |
| *Process Reward Models That Think* (ThinkPRM) | Khalifa et al., 2025 | ✅ arXiv:2504.16828 | Generative PRM writing a verification CoT before judging each step; beats discriminative PRMs with only ~1% of PRM800K labels. |
| *GenPRM: Scaling Test-Time Compute of Process Reward Models via Generative Reasoning* | Zhao et al., 2025 | ✅ arXiv:2504.00891 | Generative PRM with explicit CoT + code verification per step; 1.5B GenPRM beats GPT-4o, 7B beats Qwen2.5-Math-PRM-72B on ProcessBench with only 23K examples. |
| *VersaPRM: Multi-Domain Process Reward Model via Synthetic Reasoning Data* | Zeng et al., 2025 | ✅ arXiv:2502.06737 | Math-only PRMs generalise poorly outside math; multi-domain PRM on synthetic reasoning data. Relevant if verifiers must transfer beyond math. |
| *ProcessBench: Identifying Process Errors in Mathematical Reasoning* | Zheng et al. (Qwen), 2024 | ✅ arXiv:2412.06559 | 3,400 expert-annotated cases; task is to locate the *earliest* erroneous step. Headline: open PRMs generalise poorly beyond GSM8K/MATH and are beaten by prompted critic models. Data: https://huggingface.co/datasets/Qwen/ProcessBench |
| *DeepSeek-R1: Incentivizing Reasoning Capability in LLMs via Reinforcement Learning* | DeepSeek-AI (Guo et al.), 2025 | ✅ arXiv:2501.12948 | Pure RL (GRPO, rule-based verifiable rewards, no human CoT SFT) elicits emergent self-reflection and long CoT; the reference RLVR recipe. |
| *Scaling LLM Test-Time Compute Optimally can be More Effective than Scaling Model Parameters* | Snell et al., 2024 | ✅ arXiv:2408.03314 | Compute-optimal test-time scaling: >4× efficiency vs best-of-N; a smaller model + test-time compute can beat a 14× larger model (where the small model has non-trivial success and the verifier is reliable). |
| *FrontierMath: A Benchmark for Evaluating Advanced Mathematical Reasoning in AI* | Glazer et al. (Epoch AI), 2024 | ✅ arXiv:2411.04872 | Hundreds of original, unpublished research-level problems; SOTA solved <2% at release. The current ceiling benchmark. Epoch AI page: https://epoch.ai/frontiermath/tiers-1-4/the-benchmark |
| *OlympiadBench* | 2024 | ✅ arXiv:2402.14008 | 8,476 Olympiad-level bilingual (EN/ZH), multimodal math + physics problems with expert step annotations. (Correct ID is 2402.14008, not 2408.06643.) Code: https://github.com/OpenBMB/OlympiadBench |
| *DAPO: An Open-Source LLM Reinforcement Learning System at Scale* | Yu et al. (ByteDance Seed / Tsinghua AIR), 2025 | 🔍 arXiv:2503.14476 | Decoupled-clip + dynamic-sampling GRPO variant; 50 points on AIME 2024 with Qwen2.5-32B. Project: https://dapo-sia.github.io/ |
| *Qwen2.5-Math Technical Report* | Yang et al. (Qwen), 2024 | 🔍 arXiv:2409.12122 | Qwen2.5-Math-1.5B/7B/72B + RM-72B, self-improvement loop; the 7B base is the most-used RLVR testbed. |

### 4.2 Benchmarks

| Benchmark | What it is | Link |
|---|---|---|
| GSM8K | 8.5K grade-school word problems | Paper ✅ arXiv:2110.14168 |
| MATH / MATH-500 | 12,500 competition problems | Paper ✅ arXiv:2103.03874 |
| AIME | American Invitational Mathematics Examination (15 problems/yr); AIME 2024/2025 are the standard hard evals in RLVR papers | ⚠️ No single paper/dataset page — competition problems reused as eval sets; no verified dataset URL established. |
| OlympiadBench | 8,476 Olympiad-level bilingual multimodal problems | ✅ arXiv:2402.14008 |
| FrontierMath | Research-level, contamination-resistant by design | ✅ arXiv:2411.04872 |
| ProcessBench | 3,400 step-error-localisation cases | ✅ arXiv:2412.06559 |
| NuminaMath | 860K competition math problem–solution pairs (CoT format) | ⚠️ **No arXiv ID** — it is a report (Jul 2024), not an arXiv paper. Report: https://github.com/project-numina/aimo-progress-prize/blob/main/report/numina_dataset.pdf · dataset: https://huggingface.co/datasets/AI-MO/NuminaMath-CoT |

### 4.3 Courses

- **Stanford CME 295 — Transformers & Large Language Models** (Autumn 2026, Afshine & Shervine Amidi) — https://cme295.stanford.edu/ 🔍 — Lecture 4 (16 Oct 2026), "Reinforcement learning with LLMs": reward design, policy gradients, PPO (RLHF), **reasoning with GRPO (RLVR)**; Lecture 3 covers reasoning, CoT, self-consistency. Slides + YouTube recordings per lecture. Most directly on-point public course for this learner.
- **CUHK-Shenzhen NLP — Lecture 6: RL for LLM Post-Training, From Alignment to Reasoning** (30 Oct 2026) — https://nlp-course-cuhksz.github.io/lecture06.html?lang=en 🔍 — 10 chapters / 156 min / 181 slides, EN+ZH subtitles, Colab notebooks. PPO/ReMax/GRPO baselines, checkable (verifiable) rewards, OVM/PRM, long-CoT distillation, DeepSeek-R1, SimpleRL. The most complete single free lecture on exactly this topic found in this sweep.

### 4.4 Blogs

- **Epoch AI — FrontierMath launch post** (2024-11-08): https://epoch.ai/frontiermath/tiers-1-4/the-benchmark 🔍 — the benchmark authors' own write-up, sample problems, <2% SOTA result. Follow-up: "Less than 70% of FrontierMath is within reach for today's models", https://epoch.ai/gradient-updates/less-than-70-percent-of-frontiermath-is-within-reach-for-todays-models — pass@N analysis, a good primer on what pass@k does and does not mean.
- **Lilian Weng (Lil'Log)** — https://lilianweng.github.io 🔍 — *"Why We Think"* (2025-05-01, test-time compute and CoT survey) and *"Reward Hacking in Reinforcement Learning"* (2024-11-28, the best single survey of reward misspecification / Goodhart / over-optimisation in RLHF and LLM judges). Individual post URLs ⚠️ not direct-fetched — navigate from the blog home rather than guessing a slug. Her earlier *Policy Gradient Algorithms* post is the standard RL-primer companion.

## 5. Math data, training & evaluation (P1)

| Paper | Authors, year | ID / link | Why |
|---|---|---|---|
| *STaR: Bootstrapping Reasoning With Reasoning* | Zelikman et al., 2022 (NeurIPS) | ✅ arXiv:2203.14465 | The self-improvement seed of all rejection-sampling/SFT-for-reasoning: generate rationales, keep those reaching the right answer, rationalize failures with the answer as hint, fine-tune, repeat. |
| *MetaMath: Bootstrap Your Own Mathematical Questions for Large Language Models* | Yu et al., 2023 | ✅ arXiv:2309.12284 | Question-bootstrapping (multi-perspective rewriting) to build MetaMathQA; MetaMath-7B hit 66.4% GSM8K / 19.4% MATH. A clean, replicable synthetic-question recipe. |
| *FastMCTS: A Simple Sampling Strategy for Data Synthesis* | Li et al., 2025 | ✅ arXiv:2502.11476 | MCTS-inspired sampling beats rejection sampling for multi-step reasoning data (>30% more correct paths, +3.9% downstream); step-level signals and balanced difficulty coverage. |
| *EntroCoT: Enhancing Chain-of-Thought via Adaptive Entropy-Guided Segmentation* | Li et al., 2026 | ✅ arXiv:2601.03769 | Attacks "right answer, wrong reasoning": entropy-based segmentation + Monte-Carlo rollouts score each step's marginal contribution, filtering deceptive traces. |
| *Theorem Prover as a Judge for Synthetic Data Generation* (TP-as-a-Judge) | Ong Jun Leang et al., 2025 | ✅ arXiv:2502.13137 | Uses Lean autoformalization as a judge of intermediate reasoning steps (execution rate 60%→87% via iterative autoformalization) and RLTPF (RL from theorem-prover feedback); +5.56% on Mistral-7B/MultiArith with only 3,508 samples. The informal↔formal bridge for data. |
| *Reinforcement Learning with Verifiable Physics* (RLVP-Physics) | Cai et al., 2026 | ✅ arXiv:2607.10474 | **Most directly relevant to Jun's PDE background**: RLVR with continuous (not binary) physics rewards — PDE-residual + function-space accuracy — for multi-PDE solver code generation; zero-shot transfer to held-out PDEs; a smaller post-trained model beats prompting a frontier model. |
| *RLVP: Penalize the Path, Reward the Outcome* (RLVP-Penalties) | Li & Shi, 2026 | ✅ arXiv:2607.07435 | ⚠️ **Not physics** — agentic RL (phone-call agents): outcome-only RLVR is blind to path constraints, so verifiable penalties on the path supply the missing within-group variance; four design rules incl. avoiding the inaction trap. Useful as reward-design theory; don't cite it as physics work. |
| *RL on Incorrect Synthetic Data Scales the Efficiency of LLM Math Reasoning by Eight-Fold* | Setlur et al., 2024 | 🔍 arXiv:2406.14532 | Key empirical study of synthetic math data: self-generated positives double efficiency; per-step negatives ≈ 8× data amplification. Essential before building a math data pipeline. |
| *Advancing Mathematical Reasoning in Language Models: The Impact of Problem-Solving Data, Data Synthesis Methods, and Training Stages* | Chen et al., 2025 | 🔍 arXiv:2501.14002 | Compares synthesis methods (tutorship amplification best) and CPT vs SFT with the same problem-solving data. |
| PROGRS (outcome-conditioned centering of PRM scores inside GRPO) | 2026 | 📋 arXiv:2604.02341 | MATH-500 74.9% vs 69.7% outcome-only (single-paper claim). |
| Spark (reference-free PRM training from self-consistency + meta-critique) | 2025 | 📋 arXiv:2512.03244 | 67.5 F1 on ProcessBench. |
| *Before the Model Learns the Bug: Fuzzing RLVR Verifiers* | Ray, 2026 | 📋 arXiv:2606.01066 | Differential fuzzing against a strict reference: buggy verifiers show high false-positive rates; a SymPy-backed strict verifier reaches FPR 0.000 but drops coverage 0.900 → 0.760. Single-preprint evidence — magnitudes indicative, not established. |
| *From Accuracy to Robustness* (EMNLP 2026) | 2026 | 📋 https://aclanthology.org/2026.emnlp-main.255.pdf | Rule-based verifiers average only 86% recall (14% of correct answers rejected), worsening as the policy strengthens; model-based verifiers are more accurate statically but "highly susceptible to reward hacking" once used as RL rewards. |

### 5.1 Tools

| Tool | Link | Why |
|---|---|---|
| math-verify (Hugging Face) | https://github.com/huggingface/Math-Verify 🔍 | Robust math-answer evaluator (extract → SymPy canonical form → compare); now the Open LLM Leaderboard's math grader. Announcement: https://huggingface.co/blog/math_verify_leaderboard |
| OpenR1 (Hugging Face) | https://github.com/huggingface/open-r1 🔍 | R1-reconstruction pipeline; generation + Math-Verify filtering scripts; produced OpenR1-Math-220k. |
| LeanDojo-v2 | https://github.com/lean-dojo/LeanDojo-v2 🔍 (site: https://leandojo.org) | Lean 4 interactive proving environment: tracing, lifelong dataset management, SFT/GRPO training, Pantograph provers. Original LeanDojo is deprecated in its favor. |
| NuminaMath dataset | https://huggingface.co/datasets/AI-MO/NuminaMath-CoT 🔍 | Largest public AI4Math dataset (860k problems+solutions); the default RLVR/SFT starting data. (Dataset path `AI-MO/NuminaMath-1.5` cited in HF's OpenR1 blog — ⚠️ not directly fetched.) |

## 6. Mathematical discovery (P1)

| Paper | Authors, year | ID / link | Why |
|---|---|---|---|
| *Mathematical discoveries from program search with large language models* (FunSearch) | Romera-Paredes et al., 2023 (*Nature* 625) | ⚠️ **No arXiv ID** — Nature only: https://www.nature.com/articles/s41586-023-06924-6 (DOI 10.1038/s41586-023-06924-6). A guessed ID (2312.15571) was checked and is an unrelated survey. | The founding LLM+evolutionary-search discovery paper: LLM proposes programs, a deterministic evaluator scores them; new cap-set constructions and better bin-packing heuristics. The template for all verifiable-reward discovery work. |
| *AlphaEvolve: A coding agent for scientific and algorithmic discovery* | Novikov et al., 2025 | ✅ arXiv:2506.13131 | FunSearch generalized: evolves whole codebases with Gemini + evaluators; 4×4 complex matrix multiplication in 48 scalar multiplications (first improvement over Strassen in 56 years in this setting), plus data-center scheduling and TPU-circuit wins. |
| *Mathematical exploration and discovery at scale* (AlphaEvolve for pure math) | Georgiev, Gómez-Serrano, Tao, Wagner, 2025 | 🔍 arXiv:2511.02864 | 67 problems across analysis, combinatorics, geometry, number theory; rediscovered most best-known solutions, improved several, generalized finite cases into general formulas. Directly relevant to an analyst — includes analysis problems, co-authored by Tao. |
| *The Ramanujan Machine: Automatically Generated Conjectures on Fundamental Constants* | Raayoni et al., 2019 (arXiv) / 2021 (*Nature* 590) | ✅ arXiv:1907.00205 | Pre-LLM automated conjecture generation: search over continued fractions for π, e, Catalan's constant, ζ values. The "conjecture without proof" paradigm — numeric discovery first, proof later. |

Blogs: DeepMind posts on FunSearch (Dec 2023), AlphaEvolve (May 2025), AlphaGeometry (Jan 2024) are the best non-technical explainers — ⚠️ slugs not direct-fetched (browser rate-limited at sweep time); verify by clicking from https://deepmind.google/blog/ before citing a URL.

## 7. Computational mathematics (P2)

| Paper / tool | Authors, year | ID / link | Why |
|---|---|---|---|
| *Interpretable Machine Learning for Science with PySR and SymbolicRegression.jl* | Miles Cranmer, 2023 | ✅ arXiv:2305.01582 | The PySR paper: multi-population evolutionary symbolic regression with an evolve–simplify–optimize loop, Julia backend, plus the EmpiricalBench benchmark of historical equation recovery. The practical tool for discovering closed-form laws from numerical data. |
| SymPy | — | Docs: https://docs.sympy.org 🔍 · code: https://github.com/sympy/sympy | Python computer-algebra system; the verifier backbone of math-verify and PySR export. `pip install sympy`. |
| PySR | — | Repo (moved): https://github.com/astroautomata/pysr 🔍 (original https://github.com/MilesCranmer/PySR still widely referenced) · PyPI: https://pypi.org/project/pysr/ | Symbolic regression, Python front-end over Julia SymbolicRegression.jl; scikit-learn-style API, exports to SymPy/JAX/PyTorch/LaTeX. |
| Z3 | Microsoft Research | https://github.com/Z3Prover/z3 🔍 | SMT solver; workhorse for checking constraints/identities in verifiers and program-search evaluators. |
| ToRA / PAL / PoT (Program-of-Thought) | — | ⚠️ No paper IDs established in this sweep — listed as terms to look up, no links given. | Tool-interleaved reasoning (Python/SymPy code interleaved with text). Worth one lookup session before using in a design. |

## 8. Multimodal mathematical reasoning (P3 — short section, lowest priority)

| Paper | Authors, year | ID / link | Why |
|---|---|---|---|
| *Solving olympiad geometry without human demonstrations* (AlphaGeometry) | Trinh et al., 2024 (*Nature* 625) | ⚠️ **No arXiv ID found** — Nature only: https://www.nature.com/articles/s41586-023-06747-5 (DOI 10.1038/s41586-023-06747-5). Guessed IDs 2311.07520 / 2401.02048 were checked and are unrelated. | Neuro-symbolic theorem proving: LLM proposes auxiliary constructions, symbolic engine does deduction; trained on 100M synthetic theorems, solved 25/30 IMO geometry problems. The canonical synthetic-data success story for formal math. |
| *Gold-medalist Performance in Solving Olympiad Geometry with AlphaGeometry2* | Chervonyi et al., 2025 (arXiv Feb 2025; JMLR 26(241)) | ✅ arXiv:2502.03544 | AG2: extended language, Gemini LM, knowledge-sharing across search trees; 84% of IMO 2000–2024 geometry problems (vs 54%), above average gold medalist. |
| *MathVista* | Lu et al., 2023 | ✅ arXiv:2310.02255 | 6,141 visual-math examples; the standard broad visual-math benchmark. Project: https://mathvista.github.io |
| *MathVerse* | Zhang et al., 2024 (ECCV) | 🔍 arXiv:2403.14624 | 2,612 problems × 6 versions varying text-vs-diagram information; shows most MLLMs rely on text, not diagrams. Project: https://mathverse-cuhk.github.io |
| *Geometry3K* | Lu et al., 2021 | 🔍 arXiv:2105.04165 | 3,002 geometry problems with dense formal-language annotation; the standard geometry-solving benchmark. |
| *GeoQA* | Chen et al., 2021 | 🔍 arXiv:2105.14517 | ~5,000 Chinese middle-school geometry problems with annotated solution programs. Code: https://github.com/chen-judge/GeoQA |
| *UniGeo* | Chen et al., 2022 (EMNLP) | 🔍 arXiv:2212.02746 | Unifies geometry: 4,998 calculation + 9,543 proving problems, with the Geoformer model. Code: https://github.com/chen-judge/UniGeo |

## 9. Benchmarks quick reference

| Benchmark | Level | Paper / link |
|---|---|---|
| GSM8K | Grade-school | ✅ arXiv:2110.14168 |
| MATH / MATH-500 | Competition | ✅ arXiv:2103.03874 |
| AIME | Competition (hard eval) | ⚠️ No verified dataset URL |
| OlympiadBench | Olympiad, multimodal | ✅ arXiv:2402.14008 |
| FrontierMath | Research-level | ✅ arXiv:2411.04872 |
| miniF2F | Formal, olympiad | ✅ arXiv:2109.00110 |
| PutnamBench | Formal, undergraduate | ✅ arXiv:2407.11214 |
| ProofNet | Formal, undergraduate | ✅ arXiv:2302.12433 |
| ProcessBench | Step-error localization | ✅ arXiv:2412.06559 |
| FormalMATH | Formal, broad | ✅ arXiv:2505.02735 |
| miniCTX | Formal, long-context | 🔍 arXiv:2408.03350 |
| FATE-M/H/X | Formal, abstract algebra to PhD-qualifying | 📋 arXiv:2511.02872 |
| ShadowBench | Autoformalization, semantic alignment | 🔍 arXiv:2608.29270 |
| MathVista / MathVerse | Multimodal | ✅ arXiv:2310.02255 / 🔍 arXiv:2403.14624 |

## 10. UNVERIFIED / do-not-cite list

Things that looked citable but are **not** established. Do not put these in notes or the repo without re-checking.

- **"FLean" as an autoformalization paper/dataset does not exist.** Closest real items: FormL4 (arXiv:2406.01940, §2) and FineLeanCorpus (§2.2); on the Lean Reservoir, `flean` is an unrelated floating-point formalization project.
- **AlphaProof has no arXiv ID** — cite the *Nature* DOI (10.1038/s41586-025-09833-y).
- **FunSearch and AlphaGeometry have no arXiv IDs** — cite the Nature DOIs.
- **ReProver has no standalone arXiv ID** — it is introduced inside the LeanDojo paper (arXiv:2306.15626).
- **Kimina-Autoformalizer has no standalone paper** — it is a model described inside the Kimina-Prover Preview paper (arXiv:2504.11354, §2.1/App. C.2).
- **FormalRx arXiv ID not established** — the paper itself is real (ICML 2026, project page verified); find the ID before citing one.
- **DeepMind blog slugs** for FunSearch / AlphaEvolve / AlphaGeometry — not direct-fetched; verify from the blog index first.
- **AIME dataset URL** — no verified Hugging Face / dataset URL established.
- **Lilian Weng post slugs** — blog home verified; individual post URLs not direct-fetched.
- **RLHFlow guessed ID 2408.04833 was not confirmed** — do not use it. Related work: *"RLHF Workflow: From Reward Modeling to Online RLHF"* (Dong, Xiong et al.), arXiv:2405.07863 per search — itself not direct-fetched.
- **Implicit PRM ("Free Process Rewards Without Process Labels", Yuan et al., 2024)** — title/authors confirmed via search; arXiv ID not established.
- **MMA dataset hosting URL** — paper verified (arXiv:2311.03755); hosting URL not verified.
- **NuminaMath dataset path `AI-MO/NuminaMath-1.5`** — as cited in HF's OpenR1 blog; dataset page not opened.
- **FineLeanCorpus size discrepancy** — paper says 285,957 entries; HF page shows 509k rows (likely an expanded version).
- **"Lean for the Curious Mathematician" is a workshop, not a blog** — see §1.4.
- **Software Foundations / Theorem Proving in Lean 4 exact volume URLs** — canonical sites verified; exact volume URLs not returned verbatim in the sweeps.

---
*Compiled 2026-12-01 from four parallel verification sweeps (Lean & formal proving; autoformalization + knowledge representation; informal reasoning / RLVR / benchmarks; discovery + computational math + data) plus the knowledge map in `../ai4math-knowledge-map-20261201-0545/`. Verification method per item is shown inline. New resources found while learning go here under the same rules: verify first, mark what you couldn't.*
