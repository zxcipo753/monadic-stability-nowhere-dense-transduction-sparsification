# Class-Independent Polynomial Sparsification of Monadically Stable Relational Structures and Tree-Order Obstructions

Standalone Lean 4 formalization prepared for Palomar submission.

- **Preprint (Zenodo Concept DOI)**: https://doi.org/10.5281/zenodo.25781700
- **Latest Manuscript Deposit**: https://doi.org/10.5281/zenodo.25869685 (v3.0.5, 30 December 2026)
- **Authors**: Qian Peng ([ORCID: 0009-0009-2486-2485](https://orcid.org/0009-0009-2486-2485)), Peiwei Wu
- **Correspondence**: `qianpeng@student.unimelb.edu.au`
- **Repository**: https://github.com/zxcipo753/monadic-stability-nowhere-dense-transduction-sparsification

## Mathematical Scope Summary

Self-contained Lean 4 specification and verified proof development covering structural first-order transduction sparsification for monadically stable classes of finite relational structures and the companion tree-order cover and obstruction theorems:

- **Almost-linear edge density (`SparseFO.almost_linear_edges`)**: For any nowhere dense graph class and any `η > 0`, sufficiently large finite graphs in the class have fewer than `|V|^(1 + η)` edges.
- **Direct uniform decoding and nowhere-dense hosts (`SparseFO.direct_uniform`, `SparseFO.direct_sparse`, `SparseFO.transduction_encoder`)**: Structural Theorem A: `direct_uniform` and `direct_sparse` establish uniform decoding at bounded schedule cutoff index `i : Fin (k + 2)` and nowhere-dense scheduled hosts conditional on both ladder bounds (`m`) and a uniform passing-description certificate (`u : ∀ X D, Gamma h X D → PassesAt S D k`), while `transduction_encoder` constructs a common universal-schedule decoder producing a nowhere-dense class of finite simple host graphs for every finite-structure class with half-stability.
- **Private tree-order obstruction criterion (`SparseFO.private_orders`)**: Theorem B, establishing monadic dependence of private relational and graph chain structures over nowhere dense base classes with nonempty finite witness (`NowhereDense G` and `HasVertex G`) and characterizing precisely when a hereditary family of forest orders covers them, together with the subcubic (`AllParallel T`) and degree-two (`Tall T`) thresholds.
- **Linear-order and twin-width equivalences (`SparseFO.linear_orders`)**: Theorem C, proving the equivalence of bounded twin-width, joint monadically dependent linear orders, linear matching covers, and linear covers on finite binary signatures (exposing existential matching width bounds without the separate `d + 2` estimate).
- **Tree-ordered reduct equivalence (`SparseFO.reduct_equivalence`)**: Theorem D, showing that monadically stable unordered reduct covers, sparse (nowhere dense) ordered covers, and matching ordered covers coincide.

Full proofs reside in `SparseFO/` and are re-exported by `SparseFOSolution.lean`.

## Structure

- `SparseFO/` and `SparseFO.lean`: Lean 4 proof development (`Lean 4.35.0`, pinned `mathlib4`).
- `SparseFOChallenge.lean`: standalone interface importing Mathlib only (`999` lines) and declaring the 7 `sorry`-stubbed comparator target theorems.
- `SparseFOSolution.lean`: solution module re-exporting `SparseFO`.
- `comparator.json`: comparator manifest (`propext`, `Quot.sound`, `Classical.choice` only).
- `formalization.yaml`: structured submission metadata, source links, scope boundaries, and known gaps (Palomar schema v0.4).
- `lakefile.toml`: Lake manifest with `warningAsError = true` on `SparseFO` and `SparseFOSolution`, and `warningAsError = false` + `weak.warn.sorry = false` on `SparseFOChallenge`.

## Exported Challenge Targets (7)

- `SparseFO.almost_linear_edges`: Almost-linear edge bound `EdgeNumber E s < |s|^(1 + η)` for nowhere dense graphs.
- `SparseFO.direct_uniform`: Conditional uniform first-order decoding at a bounded schedule cutoff index `i : Fin (k + 2)` assuming ladder bounds (`m`) and a uniform passing-description certificate (`u`).
- `SparseFO.direct_sparse`: Nowhere density of the scheduled host graph class `ScheduledHosts S K` under the same ladder and uniform certificate hypotheses.
- `SparseFO.transduction_encoder`: Structural Theorem A: half-stability implies existence of a common nowhere-dense universal-schedule decoder.
- `SparseFO.linear_orders`: Theorem C: equivalence of `BoundedTwinWidth K`, `JointLines K`, `LinearMatchingCover K`, and `LinearCover K` for binary signatures (without the quantitative `d + 2` construction).
- `SparseFO.reduct_equivalence`: Theorem D: equivalence of `StableReductCover H`, `SparseOrderCover H`, and `MatchingOrderCover H`.
- `SparseFO.private_orders`: Theorem B: exact criterion for covering private chains over a nowhere dense base class with nonempty finite witness (`NowhereDense G` and `HasVertex G`).

## Alignment & Exclusions

The 7 exported targets formalize the structural statements of Theorems A, B (assuming `NowhereDense G` and `HasVertex G`), C (equivalence without the `d + 2` bound), and D along with nowhere-dense almost-linear edge density (`almost_linear_edges`, edge-growth consequence of `lem:subdivision`) within the 1,000-line Challenge limit (`999` lines). Downstream quantitative polynomial host-size bounds, the `d + 2` contraction estimate, explicit runtime/oracle-probe model-checking theorems (`theorem_A`, `numbered_sparsification`, `theorem_9_2`, `operational_compiler`), and Appendix obstruction modules are omitted from `SparseFOChallenge.lean` solely for the 1,000-line Challenge budget and remain proved in `SparseFO/` and `SparseFOSolution.lean`. (The companion `SCOPE.md` reflects v3.0.4 whose structural targets align with live v3.0.5.)

## Author Contributions, AI Assistance, and License

Qian Peng and Peiwei Wu grant permission to use, copy, modify, merge, publish, distribute, sublicense, and/or sell this Lean 4 software under the [MIT License](LICENSE). The companion Zenodo manuscript and bundled upstream text remain under [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/).

Qian Peng and Peiwei Wu conceived the research program, shaped the theoretical framework and proof strategy, reviewed and revised the manuscript and the Lean 4 formalization scope, and take responsibility for its content. AI assistants (Antigravity and Codex) contributed to proof exploration, Lean 4 formalization, verification scripting, and manuscript drafting.
