# Optimal coloring does not bound the error of BUILD

Question [`jansson2012-complexity.5`](https://github.com/vltanh/phylogenetics-open-questions/blob/f1b72f26a0a0763302ac7caf90e0f060fc6fd719/questions.tsv), posed by Jansson, Lemence,
and Lingas in 2012, asks whether their coloring-augmented BUILD algorithm can
perform worse than their asymptotic factor-two example for minimally resolved
supertrees.

This directory gives an **unbounded family**, covering **every minimum-coloring
tie-breaking rule**. For all `k,p ≥ 2`, an explicitly defined consistent triplet
instance on `2k(p+1)` taxa has the following properties:

| Quantity | Result |
| --- | --- |
| Internal nodes created by every completed execution | `1 + k(p+1)` |
| Internal nodes of an explicit feasible tree | at most `k+p+2` |
| Witness exceeding any integer factor `r` | `k=p=2r+2` |

The exact MinRS optimum and the tight worst-case growth rate are not claimed.
The proof is unconditional. It does not rely on `P ≠ NP`.

## Paper and formal statements

- [Draft paper](docs/paper.pdf) · [LaTeX source](docs/paper.tex).
- [Combined theorem](lean/ColorBuild/Main.lean): `ColorBuild.separation`.
- [Unbounded approximation ratio](lean/ColorBuild/Main.lean): `ColorBuild.unbounded_ratio`.
- [Independent Palomar statements](lean/palomar/ColorBuild/Challenge.lean).
- [Palomar solutions](lean/palomar/ColorBuild/Solution.lean).

The definitions contain the actual three input-triplet families, Aho graph
connectivity, valid colorings of the component conflict graph, the condition
that a coloring has minimum cardinality, and an inductive execution relation
that counts one internal node per non-leaf recursive call. The comparison
tree is an explicitly constructed finite laminar hierarchy. Triplet display
means that a clade contains the paired leaves and excludes the outgroup.
No statement assumes the claimed component structure or execution count.

The source follows the paper's proof. `Defs.lean` contains definitions only;
`Proofs.lean` establishes connectivity, classifies all optimal colorings, proves
the exact execution cost and existence, and verifies the feasible hierarchy and
its size. `Main.lean` assembles the separation and unbounded-ratio theorem.

## Construction

There are `k` anchor pairs and `k` cargo sets, each with `p` doubled taxa.
The first conflict graph has an anchor clique. Each cargo component is
adjacent to every anchor except its own, forcing it into its owner's color
in every minimum coloring. This separates `k` subproblems, each costing
`p+1` nodes. A different first partition groups all cargo components and
shares their `p` column clades, producing the much smaller feasible tree.

## Reproduction

Lean and Mathlib are pinned to `v4.37.0-rc1`.

```sh
cd lean
lake exe cache get
lake build
lake build Palomar
lake env lean scripts/Audit.lean
python3 scripts/sync_challenge_defs.py --check
bash scripts/verify-comparator.sh
cd ..
python3 checks/verify.py
cd docs
pdflatex paper.tex
pdflatex paper.tex
```

The Challenge contains two intentional proof placeholders. The proof library
and Solution contain none. The axiom audit uses `import all` on every project
module and checks all 158 declarations, including generated auxiliaries and
the Solution. It permits only `propext`, `Classical.choice`, and `Quot.sound`.
The Comparator has passed statement comparison and proof replay with Lean,
NanoDa, and con-ron; see the [verification record](checks/verification-status.md)
for the tested revision and CI evidence.

The independent Python checker builds actual triplet sets, recomputes Aho
components, enumerates all minimum-color partitions, and checks both the
minimum and maximum execution counts. It also checks the competing hierarchy
and every input triplet. It is a finite regression check, not the proof of
the unrestricted theorem.

## Prior work and scope

The original question and algorithm are in Sections 5.1 and 6 of
[Jansson, Lemence, and Lingas (2012)](https://doi.org/10.1137/100811489)
([author PDF](https://www.df.lth.se/~jj/Publications/minimally_resolved_tr8_SICOMP_2012.pdf)).
Their example gives costs `2p+3` versus `p+4`; our parameter `k` makes the
separation unbounded. [Jansson and Rajaby (2018)](https://doi.org/10.3934/medsci.2018.2.181)
study exact MinRS algorithms and ordinary BUILD in local-consensus settings.
The manuscript distinguishes these problems and includes the earlier BUILD,
minor-minimality, and supertree literature.

A possible recursive amplification is not included in the proved result.
The package makes no claim about empirical accuracy, biological frequency of
these worst cases, an optimal exact MinRS algorithm, or a tight asymptotic
worst-case bound.

## Unverified continuation: recursive amplification

The original constant-factor question is settled by the verified family above.
A stronger growth-rate construction remains to be formalized; it is **not a
result of this paper or the Palomar Challenge**.

Start with two doubled taxa, with each pair required to lie below the other
pair's outgroup. At step `h+1`, take two renamed copies of the step-`h` instance,
two new anchor pairs, the anchor-clique triplets, and every linking triplet
`xy | a_(1-i)^0` for distinct leaves `x,y` in copy `i`. The proposed induction
must allow an arbitrary additional set of leaves occurring in no triplet.
These extra leaves are isolated in the Aho/conflict graphs and may join any
minimum color. The four core components force the two recursive classes;
each sees a copy of the preceding instance together with its own anchor pair
and some of the isolated leaves. The base case's two original pairs ensure
that every terminal class is a star with at least two original leaves.

The expected recurrences are

- `n_0=4`, `n_(h+1)=2(n_h+2)`, hence `n_h=8·2^h−4`;
- `B_0=3`, `B_(h+1)=1+2B_h`, hence `B_h=4·2^h−1`;
- `O_0=3`, `O_(h+1)=O_h+3`, hence `O_h=3h+3`.

The comparison tree lifts every clade of one preceding comparison tree over
both copies at once and adds the new root and two anchor clades. Completing
this extension requires a Lean proof of transport under leaf renaming and the
induction with arbitrary isolated leaves; a proof of the numerical recurrences
alone would not verify the claimed algorithmic behavior. If established, it
would improve the growth-rate lower bound while leaving the already-proved
answer to the constant-factor question unchanged.

## Palomar package

Use this directory's `lean` subdirectory as the project path. The package is
`lean/palomar/ColorBuild/`, containing `Challenge.lean`, `Solution.lean`,
`comparator.json`, and `formalization.yaml`. The Challenge definitions are
copied verbatim from the library and checked by the synchronization script.
This package is prepared for review and submission; it has not been submitted.

## Credits

The-Anh Vu-Le directed the work. OpenAI ChatGPT generated the construction,
proofs, Lean code, manuscript, and computational checks in a parallel-agent
workflow. Independent human review has not been performed.

Apache-2.0, under the repository's [license](../../../LICENSE).
