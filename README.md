# Erdős Problem 934: h_3(4) ≥ 71 in Lean

Let `h_t(d)` be the least `m` such that every graph with at least `m` edges and maximum degree at
most `d` has two edges at distance at least `t`. This repository proves in Lean 4 that
`h_3(4) ≥ 71`, as stated in the formal-conjectures file
[`ErdosProblems/934.lean`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/934.lean)
(`erdos_934.variants.kmp_h_three_four`). The bound is due to Kumar, Mohar and Pragada
(arXiv:2607.02698, Lemma 3.1), who use the odd graph `KG(7,3)`.

- `Challenge.lean`: the statement (with `sorry`) and the two definitions it uses.
- `Solution.lean`: the proved statement. Axioms: `propext`, `Classical.choice`, `Quot.sound`. No `native_decide`.
- `E934.lean`: the proof. It builds `KG(7,3)` (3-subsets of a 7-set, adjacent when disjoint), proves by `decide` that it has
  35 vertices, 70 edges and maximum degree 4, and proves that any two edges are at distance less than 3. It transports the
  graph to `Fin 35`. It also shows that the set defining `h 3 4` is nonempty (200 is in it), so `sInf` is at least 71.
- `formalization.yaml`: provenance, authorship, AI disclosure and review status.

Written with AI assistance (an AI agent via Instinct, operated by @Kbuehler17). Checked by the Lean kernel;
`scripts/verify-comparator.sh` runs Lean's `lake comparator`.

Build: `lake exe cache get && lake build` (Lean v4.35.0-rc2).
