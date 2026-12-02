# ai4math (Lean project)

The Lean side of the [ai4math-learning](https://github.com/Papa-Panda/ai4math-learning)
90-day series: a `lake` + Mathlib project (Lean 4.36.0, Mathlib v4.36.0).

- `Ai4math/DayNN.lean` — one file per day that produces Lean code, imported
  from `Ai4math.lean`. Snippets quoted in `notes/day-NN-*.md` are copied from
  these files, never typed from memory.
- `day02_induction.lean` — standalone core-Lean file from Day 2 (pre-Mathlib);
  checked directly with `lean`, not part of the lake library.

Setup:

```bash
lake exe cache get   # prebuilt Mathlib oleans; without this the first build compiles Mathlib from source
lake build
```

Toolchain is pinned by `lean-toolchain`; Mathlib is pinned to `v4.36.0` in
`lakefile.toml`.
