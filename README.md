# Constructive Sparsification of Monadically Stable Relational Structures by First-Order Transductions

[Qian Peng](mailto:qianpeng@student.unimelb.edu.au) (corresponding author) and Peiwei Wu

[Repository](https://github.com/zxcipo753/monadic-stability-nowhere-dense-transduction-sparsification) · v2.0.0 · December 30, 2026

## Result

For every finite relational vocabulary $\Sigma$ and every monadically stable
class $\mathcal C$ of finite $\Sigma$-structures, there are a nowhere dense
class $\mathcal D$ of finite simple graphs and a single copying-free
first-order transduction $T$ with $\mathcal C\subseteq T(\mathcal D)$ up
to isomorphism.

The former title of v1.0.0 was *Sparsification of Monadically Stable Graph Classes by First-Order Transductions*.
Its structural result concerned simple graphs. The proof now handles
arbitrary finite arities, ordered tuples, repeated entries, empty
universes and nullary relations. It uses majority profiles in several
coordinates and compares realizations even when their independently
varying positions differ. The appendix retains the height-two
obstruction to marked rectangle removal.

A deterministic encoder constructs the marked host from the input alone.
On each promised class its running time is polynomial, with an exponent
that may depend on the class and vocabulary. Given numerical ladder
bounds for formulas on two single elements with unary marks, a uniform
terminating compiler produces a fixed encoding, its decoder, a search
cutoff and a polynomial bound. It also computes a shallow clique exclusion
for each requested depth. No class-independent exponent or near-linear
time bound is claimed.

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
component intersections, shallow minor witnesses, a Gaifman graph
example and exact decoding of ordered queries. It also tries three local
descriptions on every two-element ternary table. The general compiler
and its termination proof are in the paper. The script implements only
the finite examples. No Lean 4 formalization is included.

## Acknowledgments and AI Assistance Disclosure

Qian Peng and Peiwei Wu conceived the research program, shaped the mathematical framework and proof strategy, reviewed and revised the manuscript, and take responsibility for the content of the paper. AI assistants (Antigravity and Codex) contributed to proof exploration, verification scripting, and manuscript drafting.
