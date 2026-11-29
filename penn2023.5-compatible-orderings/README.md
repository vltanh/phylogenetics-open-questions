# Compatible Phylo2Vec orderings

This directory addresses **`penn2023.5`**: the conjecture in the Methods
subsection “Orderings” of Penn et al., [*Leaping through Tree Space*
(2023)](https://doi.org/10.1093/gbe/evad213), that flat, balanced trees have
factorially many compatible taxon orderings.

## Result

For **every rooted binary tree with distinguishable tips**, let `n` be its
number of tips and let `nᵥ` be the number below an internal vertex `v`. The
number of compatible terminal-attachment orderings is exactly

\[
C(T)=\frac{2^{n-1}(n-1)!}{\prod_{v\text{ internal}}(n_v-1)}.
\]

Equivalently, if the child subtrees have `a` and `b` internal vertices,

\[
C((L,R))=2\binom{a+b}{a}C(L)C(R),\qquad C(\text{tip})=1.
\]

For a complete balanced tree `Bₕ` on `n = 2ʰ` tips, the verified bounds are

\[
\frac{n!}{2^{n-1}}\le C(B_h)\le n!.
\]

Thus the balanced-tree conjecture holds in a precise factorial-scale sense.
The formula also supplies a shape-sensitive exact count for arbitrary trees
and a recursive uniform sampler over all compatible orderings.

**The hook-length formula is classical.** This is an application to the
specific Phylo2Vec ordering question, with an explicit permutation bijection
and formal verification. Fuchs, [*Shape parameters of evolutionary trees in
theoretical computer science* (2025)](https://doi.org/10.1098/rstb.2023.0304),
equations (2.2)–(2.3), gives the underlying history recurrence and product
formula. No new hook-length identity or exhaustive priority claim is made.

## Paper and exact formal scope

- [Draft paper](docs/paper.pdf) and [LaTeX source](docs/paper.tex).
- [Definitions](lean/CompatibleOrderings/Defs.lean): actual tip permutations,
  the recursive terminal-birth map, and compatibility.
- [Proofs](lean/CompatibleOrderings/Main.lean): injectivity, counting,
  factorial bounds, and exact balanced-tree examples.

`Tip T` consists of distinct tip positions in a fixed rooted binary tree.
`labeling T` executes the source's recursive terminal-birth procedure as a
bijection from these tips to arrival ranks. `Compatible T` is its range.
The crucial theorem proves that **different birth descriptions cannot produce
the same permutation**; the count therefore does not count duplicate histories.

```lean
theorem labeling_injective (t : Tree) : Function.Injective (labeling t)

theorem count_mul_hooks (t : Tree) :
    count t * hooks t = 2 ^ t.internal * t.internal.factorial

theorem perfect_factorial_lower_bound (h : ℕ) :
    ((perfect h).internal + 1).factorial ≤
      2 ^ (perfect h).internal * count (perfect h)
```

All numbered paper theorems and lemmas have the same statements and arguments
in Lean. Compatibility is not assumed to have the desired count. The passage
from the source's procedural description to the recursive mathematical model
is explained in Section 2 of the paper. The general Phylo2Vec software encoder,
Python implementation, and probability-space formulation of the sampler are
outside the formal verification boundary.

## Reference implementation and independent checks

`checks/verify.py` contains `count(tree)`, `hook_product(tree)`, and
`sample_order(tree, rng)`. Trees are nested pairs with distinct integer tips.
The sampler chooses a fair continuation bit and a uniform subset of later
birth ranks at each fork, then samples both children independently. It has
full support and requires no rejection.

```sh
python checks/verify.py
```

The independent checker recognizes an ordering by repeatedly deleting its
last arriving tip, requiring that tip's sibling to be a tip, and suppressing
their parent. This directly tests terminal attachment in reverse, rather
than reusing the counting recurrence. It checks **100,497 permutations across
26 named topologies**: every non-plane binary shape through seven tips and the
complete eight-tip tree. All pass. Complete balanced trees with `1, 2, 4, 8,
16` tips have counts `1, 2, 16, 10240, 719742566400`; Lean also verifies this
table.

## Reproduce the proof and paper

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
python scripts/sync_challenge_defs.py
lake env lake comparator --config=palomar/CompatibleOrderings/comparator.json
cd ../docs
latexmk -pdf -interaction=nonstopmode -halt-on-error paper.tex
```

Lean is pinned to `v4.37.0-rc1` and Mathlib to commit
`31ce06eaadf4a200c0e1407c5f10953cf606b8f8` in the committed manifest. The
strict audit checks every local declaration, every paper result, and all ten
Palomar Solution theorems; it rejects axioms outside `propext`,
`Classical.choice`, and `Quot.sound`. Intentional proof holes occur only in
the independent Challenge. The synchronization check compares shared
definitions literally and checks all ten Challenge/Solution statements and
the comparator target list.

Actual verification results are recorded in [checks/verification.txt](checks/verification.txt).
The comparator needs an installed runner and working sandbox support; its
configuration is included. No successful comparator execution or Palomar
submission is claimed when that runner is unavailable.

## Palomar package

Use project path `penn2023.5-compatible-orderings/lean` and the files in
[lean/palomar/CompatibleOrderings](lean/palomar/CompatibleOrderings/):
standalone `Challenge.lean`, proved `Solution.lean`, `comparator.json`, and
`formalization.yaml`.

## Remaining scope and provenance

The result settles the counting question for rooted binary trees in the
terminal-attachment model and proves an explicit factorial bound for complete
balanced trees of every height. It does not assert the same bound for every
informal notion of “flat”, cover unrooted or nonbinary trees, or establish an
empirical improvement to GradME. Whether the full-support sampler improves
optimization remains open.

The draft, code, and proof were prepared using OpenAI Codex and GPT-6 Astra Pro
under The-Anh Vu-Le's direction. A second agent checked the source-model
correspondence and the no-collision argument. This is not human peer review or
source-author endorsement.

License: [Apache-2.0](../LICENSE).
