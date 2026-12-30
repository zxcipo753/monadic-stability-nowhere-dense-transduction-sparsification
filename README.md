# Sparsification of Monadically Stable Graph Classes by First-Order Transductions

[Qian Peng](mailto:qianpeng@student.unimelb.edu.au) (corresponding author) and Peiwei Wu

[Repository](https://github.com/zxcipo753/monadic-stability-nowhere-dense-transduction-sparsification) · Version 1.0.0 · December 30, 2026

## Result

For every monadically stable class $\mathcal C$ of finite simple graphs, there
exist one nowhere dense class $\mathcal D$ and one first-order transduction
$T$ such that $\mathcal C\subseteq T(\mathcal D)$ up to isomorphism.
The decoder uses unary sort tags and requires no copying. The proof is
existential and gives no procedure for extracting the formulas from a
presentation of the class.

The manuscript also gives a height-two obstruction. With labels drawn from
boundedly many copies of the original vertices and both incidences excluding
a fixed biclique, no fixed number of marked rectangle removal rounds
suffices in general to reduce the ladder height to one.

## Reading the manuscript

[main.tex](main.tex) contains the complete LaTeX source, proofs and inline
bibliography. It has no external figures, data files or bibliography files.

- Sections 1–2 derive tuple stability and the independence rule for a single real vertex.
- Sections 3–4 construct the majority profiles and prove projection and component control for their tuple quotients.
- Sections 5–6 compare two projections and obtain a uniform first-order predictor at each level pair.
- Section 7 proves nowhere density for the entire host and recovers adjacency by XOR in descending order of the sum of the level indices.
- Section 8 proves the obstruction and explains how the higher levels give exact predictions on the same family.

## Reproducing the finite checks

Run this command from the directory containing [verify.py](verify.py) with
Python 3 and its standard library. No inputs, packages or network access
are required. Assertions must remain enabled.

```sh
OMP_NUM_THREADS=1 python3 -IB -W error verify.py
```

A successful run exits with status 0 and ends with
`PASS  all 8 finite test groups. No skipped checks.`

| Group | What is checked |
| --- | --- |
| Ladders | All 512 binary 3 × 3 matrices, disjoint blocks, newly created ladders and overlapping rectangles |
| Crowns | Seven sizes, matching corrections and failure of the incidence bound with duplicate hubs |
| Twin reduction | All 65,536 binary 4 × 4 matrices, including 35,872 of height at most two |
| Joint minors | A depth-one $K_{9,9}$, a depth-two $K_9$ and detection of a missing contact |
| Words and density | 1,534 reduced words and all 2,187 label colorings on a 21-edge example |
| Majorities | 248,832 row-admissible 5 × 5 arrays, 5,712 also column-admissible, and 1,000 threshold checks |
| Projections | 50,625 four-arm diagrams through length four and alternating coefficients through 64 |
| Decoding | Nine relations, all 390,625 ordered pairs on 625 output vertices, and joint $K_{3,3}$ exclusion |

These finite computations test the stated examples and identities. The
uniform bounds are proved in the manuscript. This release includes no
formal proof checking.

## Citation and archive metadata

[CITATION.cff](CITATION.cff) identifies the verification software.
[.zenodo.json](.zenodo.json) describes the paper as a preprint and links
it to the software repository.

## Author contributions and AI disclosure

Qian Peng and Peiwei Wu conceived the research program, shaped the theoretical framework and proof strategy, reviewed and revised the manuscript, and take responsibility for the content of the paper. AI assistants (Antigravity and Codex) contributed to proof exploration, verification scripting, and manuscript drafting.
