# Weighted level-one triplet estimation encodes maximum acyclic subgraph

**Question:** [`vaniersel2009-uniqueness.6`](https://github.com/vltanh/phylogenetics-open-questions/blob/main/questions.tsv), the 2009 request to extend APX-completeness of MaxCL-0 to positive levels.

**Result:** an explicit L-reduction from maximum acyclic subgraph to **weighted MaxCL-1**, with constants `(17,1)`. For a loopless nonnegative weighted digraph of total arc weight `M`, the triplet instance has

`OPT_network = 8 M + OPT_MAS`.

Every competitor, including networks with many galls, can be decoded to a strict ordering without increasing additive loss. An optimum is attained by a simple one-gall network. On the constructed family, `17/18` approximation is attainable in polynomial time, and improving this constant is Unique Games-hard. With degree-three unweighted source instances, only four anchor observations have weight greater than three. The weighted problem is also in APX by a standard caterpillar averaging argument.

**Scope:** this is a weighted extension. Polynomially many repeated observations give a unary multiset, not a set of distinct unweighted triplets. The original distinct-set question remains open, as does the extension of this reduction to higher fixed levels.

## Files

- [Draft paper](docs/paper.pdf), with [LaTeX source](docs/paper.tex).
- [Lean proof library](lean/TripletHardness/Main.lean): concrete port semantics, forcing lemmas, repair, exact optimum, tie refinement, and approximation arithmetic.
- [Standalone Challenge](lean/palomar/TripletHardness/Challenge.lean) and [Solution](lean/palomar/TripletHardness/Solution.lean), [Comparator configuration](lean/palomar/TripletHardness/comparator.json), and [formalization metadata](lean/palomar/TripletHardness/formalization.yaml).
- [Executable reduction](checks/reduction.py), [rational arithmetic checks](checks/verify.py), and [independent graph-switching audit](checks/dag_audit.py).
- [Fidelity and review record](docs/review.md), [source and novelty notes](docs/sources.md), and [submission archive](palomar-submission.zip).

## Proof idea

Four anchors `ab|z, az|c, bz|a, cz|b` force `a,b` in order on one side of a gall, `c` on its opposite side, and `z` below the reticulation. The two guards `vb|a` and `bz|v` force a variable `v` into the open `a–b` interval. Among guarded variables, displaying `zv|u` then forces `u` to precede `v`.

Each anchor gets weight `M`. Each of a vertex's two guards gets its incident arc weight, and a source arc `u→v` gives `zv|u` of that arc's weight. A missing anchor loses at least all potentially useful data weight. A failed variable guard pays for any incident data triplet that no longer follows the decoded order. The exact baseline is four anchor weights plus four guard weights, hence `8 M`.

The Lean definition of a gall code contains only a height and finite port addresses. It has no assumed extraction or repair property. All real binary level-one networks have such codes by the standard tree-of-galls decomposition; canonical codes expand explicitly to actual networks. Arbitrary nonrealizable codes are allowed for the upper bound. The graph encoding and external complexity results are clearly distinguished from the formal core.

## Verification status

This is a **manually audited Lean draft**, not a kernel-verified development. No Lean compilation, Comparator execution, or NanoDa execution was performed. The library and Solution contain no `sorry`, `admit`, or introduced `axiom`; the Challenge's placeholders are intentional submission targets. Independent agents reviewed the mathematics and the draft source. No human line-by-line review is asserted.

Textual checks establish that definitions in Challenge and library match exactly, and that all target signatures agree across Challenge, Solution, and the library. They do not establish Lean elaboration.

The independent graph audit expanded actual DAGs, enumerated reticulation switchings, and computed triplets from lowest common ancestors. It checked **21,043** graph representatives with at most five taxa, covering **205,728** three-taxon restrictions. The decomposition grammar permits redundant three-cycles; these are representative counts under that grammar. Its results are in [dag_audit.json](checks/dag_audit.json).

Additional exact-rational checks passed for **6,561** local port quadruples, **108** guard equivalences, **560** canonical/weight instances, **2,800** arbitrary-code repairs, **48** exhaustive small MAS optima, and **105** actual-DAG score/repair examples. Results are in [verification.json](checks/verification.json). Finite tests support the uniform proof; they do not prove it.

## Reproduce

From this directory:

```sh
python checks/verify.py
python checks/dag_audit.py
python lean/scripts/sync_challenge_defs.py --check
pdflatex -interaction=nonstopmode -halt-on-error -output-directory=docs docs/paper.tex
pdflatex -interaction=nonstopmode -halt-on-error -output-directory=docs docs/paper.tex
python checks/package.py
```

The Python scripts use only the standard library. The manuscript uses standard LaTeX packages and TikZ. The Lean toolchain and Mathlib revision are pinned to the reference layout. When compilation is desired, run these from `lean/`:

```sh
lake build
lake env lean scripts/Audit.lean
```

Then run Palomar's Comparator using `palomar/TripletHardness/comparator.json`. The configuration requests NanoDa, but this archive contains **no successful build or verification receipt**. It contains the files required to submit the draft for that checking; it has not been submitted externally.

## Provenance and limitations

The paper and code were prepared by collaborating AI agents for the repository maintainer. The original authors were not contacted. A targeted primary-literature search did not find a previous resolution of this weighted variant; that is a search finding, not a guarantee of novelty.

The initial attempt to improve the exponential base of the 2009 exact algorithm was stopped after its cross-partition interaction prevented a justified subset-convolution speedup. No improvement to that algorithm is claimed. The completed result concerns the separate approximability question identified above.
