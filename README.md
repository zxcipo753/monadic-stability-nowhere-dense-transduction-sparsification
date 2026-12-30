# Class-Independent Polynomial Sparsification of Monadically Stable Relational Structures and Tree-Order Obstructions

[Qian Peng](mailto:qianpeng@student.unimelb.edu.au) (sole corresponding author) and Peiwei Wu

December 30, 2026 · [Repository](https://github.com/zxcipo753/monadic-stability-nowhere-dense-transduction-sparsification) · [Archived mathematical text](https://doi.org/10.5281/zenodo.25792318) · [Zenodo Concept DOI 10.5281/zenodo.25781700](https://doi.org/10.5281/zenodo.25781700)

[Read the manuscript](main.tex) · [Finite checks](#finite-checks) · [Citation metadata](CITATION.cff)

## Sparsification and model checking

**Theorem A.** Fix a finite relational vocabulary $\Sigma$ of maximum
arity at most $a$, with $a\ge 2$. A deterministic encoder takes the input
structure alone. For each monadically stable input class $\mathcal C$,
its marked simple graphs lie in one nowhere dense class depending on
$\mathcal C$ and fixed across all depths. A finite palette and a
copying-free first-order (FO) decoder for $\mathcal C$ recover the input up to
isomorphism on designated vertices. Ordered tuples, repeated arguments,
nullary symbols and empty universes are allowed.

For $n$ elements and every $\epsilon>0$, the time is
$O_{\mathcal C,\Sigma,\epsilon}((n+2)^{a+1+\epsilon})$.
The numbers of vertices and edges are each
$O_{\mathcal C,\Sigma,\epsilon}((n+2)^{1+\epsilon})$ for every $\epsilon>0$.
Deterministic FO model checking has the same exponent, with the sentence
also entering the constant. Computable ladder bounds on unary expansions
give effective parameter dependence. The encoder requires no class advice.

Sections A1–A7 prove these bounds. The algorithm adds one element at a
time, builds one graph for the lower-arity slices together with the
preceding host, and reuses it for all queries at that step. On the shared
graph, preprocessing for a fixed FO test takes $(n+2)^{2+o(1)}$ time
and each new unary assignment takes $(n+2)^{1+o(1)}$ time. Interval
search enumerates the quotient vertices and their incident pairs in
$(n+2)^{1+o(1)}$ queries per prefix. Appendix S proves the structural
encoding and local certification results. For a list in which any
$t$ positions determine the point, the sufficient length $2t-1$
is sharp for this rule alone.
Appendix R retains the height-two obstruction to marked rectangle removal.

**Why arity enters the exponent.** With an actual maximum-arity dense
table, $L\ge n^a$ gives time at most $(L+2)^{1+1/a+o(1)}$.
Section A8 gives exact deterministic worst-case probe bounds for encoders
returning marked hosts for a fixed decoder.

| Input promise for a single $k$-ary relation | Required probes |
| --- | --- |
| Dense bit table, empty or one ordered tuple, with repetitions allowed | $n^k$ bits |
| Unindexed list of distinct tuples in arbitrary order, all tuples starting in $S$, with at most one replacement | $\lfloor n/2\rfloor n^{k-1}$ tuples |
| Arbitrary-order lists of any length $0<m<n^k$ on a fixed class for each $k$ | $m$ tuples |

Choose $S$ of size $\lfloor n/2\rfloor$. A replacement deletes one tuple
and inserts a tuple starting outside $S$. The second row uses $n\ge4$
and $k\ge2$ and concerns dense lists. The third uses $n,k\ge2$ and
duplicate-free lists. The oracle gives $n,k$, the tuple
count and the whole tuple at each queried position. Serialized byte
lengths and offsets are hidden. The bounds exclude a single encoding
exponent in the number of elements over all arities. The lower bounds also apply
to fixed FO sentences. The first two test nonemptiness and the existence
of an intermediate first-coordinate fiber, respectively. For the third,
put all diagonal tuples first and compare a prefix with the result of
replacing the first tuple by the last tuple of the full order. The two
lists share $m-1$ tuples, but only the prefix is comparable by inclusion
with the diagonal. At either endpoint $m=0$ or $m=n^k$ the count alone
determines the relation. The dense examples leave one power of $n$
between probe and time bounds, up to subpolynomial factors.

## Tree orders

Sparsity is measured after forgetting the order. Joint dependence means
monadic dependence with the order present. The results impose no bound
on host size. Tree orders allow several minimal points, as required for
closure under induced suborders.

- **Theorem B** attaches an arbitrary nonempty private linear order to
  each vertex of a nowhere dense base graph. For a base class containing
  a nonempty graph, a hereditary order family suffices exactly when it
  has unbounded height and either contains every $D(w,h)$ or the base
  class admits jointly dependent linear orderings. Here $D(w,h)$ is a
  disjoint union of $w$ chains of $h$ points each. For the class of all
  subcubic graphs every such pattern is necessary. For maximum degree
  two, unbounded height suffices. A simple-graph encoding gives the same
  criterion.
- **Theorem C** characterizes binary output classes covered by jointly
  dependent linearly ordered hosts. They are exactly the classes of
  bounded twin-width. The cover by linearly ordered matchings of
  bounded joint twin-width follows from the
  [permutation representation, Theorem 7.2](https://lmcs.episciences.org/13880).
  For width $d$ and $n>0$, Section C4 gives a direct copying-free decoder
  on a word of length at most $2+(4d+6)(n-1)$ and joint width at most $d+2$, measured from the original contraction.
- **Theorem D** proves that under joint dependence and arbitrary tree
  orders, monadically stable relational reducts, nowhere dense graph
  reducts and matching reducts give equivalent covers. The same holds
  for relational reducts with weakly sparse Gaifman graphs. The
  [ordered incidence theorem](https://arxiv.org/abs/2601.16039v2) already
  gives the sparse reductions. Section D extends them to stable reducts
  even when the Gaifman graphs are complete. Sections D2–D5 also give
  a direct proof of the reductions using finite satisfiability and the
  marking lemma.

**Scope.** [Ossona de Mendez, Conjecture 4.3](https://doi.org/10.4230/LIPIcs.STACS.2021.2)
asks for tree-ordered graph hosts with monadically stable graph reducts.
[Buffière–Ossona de Mendez, Conjecture 7.1](https://arxiv.org/abs/2505.00594v2)
asks for nowhere dense reducts and hereditary classes on both sides.
With induced suborders allowed, Section D6 relates these two questions
and shows how to absorb a fixed number of copies into a matching host.
Theorem D transports an existing order. Whether every monadically
dependent graph class has such a representation remains unresolved
here. The subcubic obstruction in Theorem B itself admits a cover by
a tree-ordered matching.

## Partial Lean 4 formalization

The separate Stage-1 archive `SparseFO-lean4-stage1-v303.tar.gz` contains
the Lean sources, proof export and recorded checks. The result index
in `SCOPE.md` and `verification.json` distinguishes 12 proved results,
two partial results and 42 results without a Lean proof. Theorems A–D
have not been formalized.

The proofs cover A.7–A.9, S2.1, S3.6–S3.7, S5.2–S5.3, S10.2–S10.3
and R.4–R.5. For A.8, the proof uses the promise of A.9 at the specified
length. The fiber-majority construction in the text is a different witness.
For S3.5 the formal argument assumes a ladder exclusion. For S8.3 it
starts with stored predicates and proves the graph and formula translation.
The steps establishing the exclusion, producing the predicates and proving
joint nowhere density remain outside the formalization.

## Finite checks

Run [verify.py](verify.py) from this directory with Python 3 and the
standard library. Keep assertions enabled.

~~~sh
OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 python3 -IB -W error verify.py
~~~

A successful run ends with `All finite checks passed.` The program
compares the interval implementation of weighted pair selection with
direct evaluation, including repeated restrictions of balls. It tests
representative searches against explicit enumeration, reconstructs
slices and checks examples of decoding, contraction, order obstructions
and rank descent. The full encoder, compiler and general proofs are
given in the manuscript.

## Version history and citation

| Version | Zenodo record | Scope |
| --- | --- | --- |
| v1.0.0 | [10.5281/zenodo.25781701](https://doi.org/10.5281/zenodo.25781701) | Structural sparsification for finite simple graphs and the marked rectangle obstruction. |
| v2.0.0 | [10.5281/zenodo.25782520](https://doi.org/10.5281/zenodo.25782520) | Arbitrary finite relational vocabularies, comparison of varying positions, advice-free polynomial search with a class-dependent exponent, and compilation from ladder bounds. |
| v2.0.1 | [10.5281/zenodo.25784689](https://doi.org/10.5281/zenodo.25784689) | Literature attributions and comparisons, provenance and finite verification of the relational construction. |
| v3.0.0 | [10.5281/zenodo.25786953](https://doi.org/10.5281/zenodo.25786953) | Class-independent exponent $a+14$, FO model checking, arity lower bounds and Theorems B–D on ordered hosts. |
| v3.0.1 | [10.5281/zenodo.25788535](https://doi.org/10.5281/zenodo.25788535) | Corrected singleton costs in C3, prior work and scope clarifications, and expanded finite checks. |
| v3.0.2 | [10.5281/zenodo.25792318](https://doi.org/10.5281/zenodo.25792318) | Shared preprocessing, the exponent $a+1+o(1)$, all nontrivial list lengths and the sharp support threshold. |

The v3.0.3 candidate adds the formalization scope and corrects the citation metadata.

For the results, cite Qian Peng and Peiwei Wu, *Class-Independent Polynomial Sparsification of Monadically Stable Relational Structures and Tree-Order Obstructions* (2026).
The [Concept DOI](https://doi.org/10.5281/zenodo.25781700) identifies
the series. The mathematical statements agree with the archived manuscript
[10.5281/zenodo.25792318](https://doi.org/10.5281/zenodo.25792318).
For the finite checks use [CITATION.cff](CITATION.cff).
The preprint is open access under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
The citation record lists the same license for this companion software.

## Acknowledgments and AI Assistance Disclosure

Qian Peng and Peiwei Wu conceived the research program, shaped the mathematical framework and proof strategy, reviewed and revised the manuscript and the Lean 4 formalization scope, and take responsibility for the content of the paper. AI assistants (Antigravity and Codex) contributed to proof exploration, verification scripting, Lean 4 formalization, and manuscript drafting.
