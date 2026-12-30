# Constructive Sparsification of Monadically Stable Relational Structures by First-Order Transductions

[Qian Peng](mailto:qianpeng@student.unimelb.edu.au) (corresponding author) and Peiwei Wu

[Repository](https://github.com/zxcipo753/monadic-stability-nowhere-dense-transduction-sparsification) · [v2.0.1](https://github.com/zxcipo753/monadic-stability-nowhere-dense-transduction-sparsification/releases/tag/v2.0.1) · December 30, 2026

## Result

For every finite relational vocabulary $\Sigma$ and every monadically stable
class $\mathcal C$ of finite $\Sigma$-structures, there are a nowhere dense
class $\mathcal D$ of finite simple graphs and a single copying-free
first-order transduction $T$ with $\mathcal C\subseteq T(\mathcal D)$ up
to isomorphism. This one-way coverage allows ordered tuples, repeated
entries, empty universes and nullary relations. Only for simple graph
outputs do we require distinct endpoints and both directions of the
decoded edge test, so every marking gives a simple graph.

A deterministic encoder constructs the marked host from the input alone.
On each promised class its running time is polynomial, with an exponent
that may depend on the class and vocabulary. Given numerical ladder
bounds for formulas on two single elements with unary marks, a uniform
terminating compiler produces a fixed encoding, its decoder, a search
cutoff and a polynomial bound. It also computes a shallow clique exclusion
for each requested depth. No class-independent exponent or near-linear
time bound is claimed. The bound in universe size assumes ordinary
binary indices and bit tables or lists of distinct true tuples.

## Version history and citation

[v1.0.0](https://doi.org/10.5281/zenodo.25781701), *Sparsification of
Monadically Stable Graph Classes by First-Order Transductions*, proved
the structural theorem for finite simple graphs and included the
height-two obstruction to marked rectangle removal retained in the
appendix. Sections 4–9 of the relational paper extend the construction
to arbitrary finite arities, compare different pairs of varying
positions and give the encoder and compiler.

For the mathematical results, cite the [archived v2.0.0 preprint](https://doi.org/10.5281/zenodo.25782520)
([matching release](https://github.com/zxcipo753/monadic-stability-nowhere-dense-transduction-sparsification/releases/tag/v2.0.0)).
For the finite checks, cite the v2.0.1 software record in
[`CITATION.cff`](CITATION.cff). Zenodo lists the archived preprint
under CC BY 4.0. This package specifies no separate software license
for `verify.py`.

## Manuscript and finite checks

[main.tex](main.tex) contains the self-contained proof and bibliography.
Sections 1–5 establish the logical and rank bounds, Sections 6–8 prove
agreement and construct the graph, and Sections 9–10 give the algorithms
and their limitations.

Run [verify.py](verify.py) from this directory with Python 3 and its
standard library. Keep assertions enabled.

~~~sh
OMP_NUM_THREADS=1 python3 -IB -W error verify.py
~~~

A successful run ends with `All finite checks passed.` The program checks
finite support and majority inequalities, ternary promotions and ranks,
different presentations of one profile per group in a four-argument
relation, conditional component intersections, shallow minor witnesses
and the path formula. It also checks a Gaifman graph example, ordered
queries and the simple graph convention, and tries three local
descriptions on every two-element ternary table. These are finite
examples. The general compiler and the proofs of agreement and
termination are in the paper.

## Acknowledgments and AI Assistance Disclosure

Qian Peng and Peiwei Wu conceived the research program, shaped the mathematical framework and proof strategy, reviewed and revised the manuscript, and take responsibility for the content of the paper. AI assistants (Antigravity and Codex) contributed to proof exploration, verification scripting, and manuscript drafting.
