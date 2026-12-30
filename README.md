# Class-Independent Polynomial Sparsification of Monadically Stable Relational Structures and Tree-Order Obstructions

[Qian Peng](mailto:qianpeng@student.unimelb.edu.au) (sole corresponding author) and Peiwei Wu

**v3.0.1** · December 30, 2026 · [Repository](https://github.com/zxcipo753/monadic-stability-nowhere-dense-transduction-sparsification) · [Zenodo Concept DOI 10.5281/zenodo.25781700](https://doi.org/10.5281/zenodo.25781700)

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

For $n$ elements the time is $O_{\mathcal C,\Sigma}((n+2)^{a+14})$.
The numbers of vertices and edges are each
$O_{\mathcal C,\Sigma,\epsilon}((n+2)^{1+\epsilon})$ for every $\epsilon>0$.
Deterministic FO model checking has the same exponent, with the sentence
also entering the constant. Computable ladder bounds on unary expansions
give effective parameter dependence. The encoder requires no class advice.

Sections A1–A7 prove these bounds. The algorithm adds one element at a
time, builds one graph for the lower-arity slices together with the
preceding host, and reuses it for all queries at that step. Appendix S
proves the structural encoding and local certification results.
Appendix R retains the height-two obstruction to marked rectangle removal.

**Why arity enters the exponent.** With an actual maximum-arity dense
table, $L\ge n^a$ gives time $O_{\mathcal C,\Sigma}((L+2)^8)$.
Section A8 gives two exact deterministic worst-case bounds for encoders
returning marked hosts for a fixed decoder.

| Input promise for a single $k$-ary relation | Required probes |
| --- | --- |
| Dense bit table, empty or one ordered tuple, with repetitions allowed | $n^k$ bits |
| Unindexed list of distinct tuples in arbitrary order, all tuples starting in $S$, with at most one replacement | $\lfloor n/2\rfloor n^{k-1}$ tuples |

Choose $S$ of size $\lfloor n/2\rfloor$. A replacement deletes one tuple
and inserts a tuple starting outside $S$. The list example uses $n\ge4$
and $k\ge2$ and concerns dense lists. The oracle gives $n,k$, the tuple
count and the whole tuple at each queried position. Serialized byte
lengths and offsets are hidden. The bounds exclude a single encoding
exponent in the number of elements over all arities. They establish
neither optimal running times nor lower bounds for FO model checking.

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
  Section C4 gives a direct copying-free decoder and contraction bound.
- **Theorem D** proves that under joint dependence and arbitrary tree
  orders, monadically stable relational reducts, nowhere dense graph
  reducts and matching reducts give equivalent covers. The same holds
  for relational reducts with weakly sparse Gaifman graphs. The
  [ordered incidence theorem](https://arxiv.org/abs/2601.16039v2) already
  gives the sparse reductions. Section D extends them to stable reducts
  even when the Gaifman graphs are complete.

**Open question.** The general forward implication of
[Buffière–Ossona de Mendez, Conjecture 7.1](https://arxiv.org/abs/2505.00594v2)
remains open. Does every monadically NIP hereditary graph class arise by
FO transduction from a jointly dependent hereditary class of nowhere
dense graphs expanded by arbitrary tree orders? Theorem D starts with
an existing order. The subcubic obstruction in Theorem B itself admits
a cover by a tree-ordered matching.

## Finite checks

Run [verify.py](verify.py) from this directory with Python 3 and the
standard library. Keep assertions enabled.

~~~sh
OMP_NUM_THREADS=1 python3 -IB -W error verify.py
~~~

A successful run exits with status 0 and prints 25 result lines followed
by `All finite checks passed.` The checks include deletion and
localization, rank prediction, all 21,147 partial equivalences on the
Boolean triples, prefix slices, shared queries, tree-order decompositions,
ordered matching contractions, directional splitting, incidence and
the input examples. The star-on-odds regression checks positive center
cost at threshold two and zero singleton costs above the color count.
Other tests cover majority profiles (including 580 four-argument lists),
conditional component contacts, two explicit order-nine minor models,
decoding, the simple graph rule on all 512 binary relations on three
points and finite description search.
The program tests finite examples and identities. The full encoder,
the compiler and the universal mathematical arguments are given in
the manuscript.

## Version history and citation

| Version | Zenodo record | Scope |
| --- | --- | --- |
| v1.0.0 | [10.5281/zenodo.25781701](https://doi.org/10.5281/zenodo.25781701) | Structural sparsification for finite simple graphs and the marked rectangle obstruction. |
| v2.0.0 | [10.5281/zenodo.25782520](https://doi.org/10.5281/zenodo.25782520) | Arbitrary finite relational vocabularies, comparison of varying positions, advice-free polynomial search with a class-dependent exponent, and compilation from ladder bounds. |
| v2.0.1 | [10.5281/zenodo.25784689](https://doi.org/10.5281/zenodo.25784689) | Literature attributions and comparisons, provenance and finite verification of the relational construction. |
| v3.0.0 | [10.5281/zenodo.25786953](https://doi.org/10.5281/zenodo.25786953) | Class-independent exponent $a+14$, FO model checking, arity lower bounds and Theorems B–D on ordered hosts. |
| v3.0.1 | Version DOI pending | Corrected singleton costs in C3, prior work and scope clarifications, and expanded finite checks. |

For the results, cite Qian Peng and Peiwei Wu, *Class-Independent Polynomial Sparsification of Monadically Stable Relational Structures and Tree-Order Obstructions*, v3.0.1 (2026).
The [Concept DOI](https://doi.org/10.5281/zenodo.25781700) identifies
the series. Include v3.0.1 to identify this patch. The immutable DOI
in the v3.0.0 row identifies that earlier release.
For the finite checks use [CITATION.cff](CITATION.cff).
The preprint is open access under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
This package specifies no separate software license for `verify.py`.

## Acknowledgments and AI Assistance Disclosure

Qian Peng and Peiwei Wu conceived the research program, shaped the mathematical framework and proof strategy, reviewed and revised the manuscript, and take responsibility for the content of the paper. AI assistants (Antigravity and Codex) contributed to proof exploration, verification scripting, and manuscript drafting.
