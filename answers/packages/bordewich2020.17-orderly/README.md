# Orderly split bases are exactly the circular bases

[Theorem 1](docs/paper.pdf) answers [Moulton’s Problem 4](../../../questions/bordewich2020.17.json). A maximum linearly independent split system is orderly exactly when it is circular, for every finite taxon set. With at least five taxa, the pairwise closedness condition is equivalent as well. In any orderly independent system a crossing triple requires equally sized blocks and excludes every corner split. Walsh characters give noncircular examples below full rank.

The order distance [defined by Moulton and Spillner](https://doi.org/10.1007/s11083-021-09579-y) assigns one disagreement to a strict comparison versus a tie. Section 3 gives the four-taxon calculation for the remark following Proposition 2 ([Proposition 9 in the preprint](https://arxiv.org/pdf/1910.10119#page=15)). On taxa A, B, C, D, omitting the singleton A gives a closed noncircular basis. Give AB weight 3, give AC, BC and D weight 1 each and give the remaining splits weight zero. The order distance has coefficient $-1$ on C in that basis.

## Reading the proof

* [Results](lean/OrderlySplits/Results.lean) proves `full_classification` for any finite taxon type. [Defs](lean/OrderlySplits/Defs.lean) fixes the cut cone, the strict comparison sets and closedness.
* [Closure](lean/OrderlySplits/Closure.lean) compares contributions of the corners. [Probe](lean/OrderlySplits/Probe.lean) and [Balanced](lean/OrderlySplits/Balanced.lean) handle the weighting with ties. [Triples](lean/OrderlySplits/Triples.lean) treats systems of arbitrary rank by recursive ordering.
* [Span](lean/OrderlySplits/Span.lean) and [Pair](lean/OrderlySplits/Pair.lean) force a two-taxon side. [Tips](lean/OrderlySplits/Tips.lean) excludes exchanges. [Nested](lean/OrderlySplits/Nested.lean) and [Order](lean/OrderlySplits/Order.lean) construct the order. [Classify](lean/OrderlySplits/Classify.lean) proves the converse and the recognition test.
* [Witness](lean/OrderlySplits/Witness.lean) preserves the comparison pattern with integral weights. [Walsh](lean/OrderlySplits/Walsh.lean) gives the independent examples. [Restriction](lean/OrderlySplits/Restriction.lean) bounds the number of split types on an arbitrary subset.

The [TeX source](docs/paper.tex) and [alignment table](lean/palomar/OrderlySplits/formalization.yaml) identify the statements. Lean proves the all-size equivalence, the closedness test for at least five taxa, the crossing-triple criterion, the restriction rank bound, the integral witness bound and the Walsh examples. The paper gives the complexity consequences. Finite SAT refutations and direct enumeration serve as separate checks.

## Local verification

The pinned Lake build and axiom audit pass for the library and Solution. Local Comparator accepts the Solution against the independent Challenge with Lean, NanoDa and verified Con-Ron. The library and Solution use only propositional extensionality, classical choice and quotient soundness. The [comparison configuration](lean/palomar/OrderlySplits/comparator.json) lists the targets. From the package directory, run the following with Python, Python-SAT and the pinned Lean toolchain.

```sh
python3 -B checks/verify.py
cd lean
python3 -B scripts/sync_challenge_defs.py --check
lake build
lake env lean scripts/Audit.lean
```

## Finite checks

[Direct enumeration](checks/verify.py) tests the quartet coefficient and the five-taxon classification. [The SAT generator](checks/certify.py) emits the constraints in Section 10 and replays a Glucose proof using DRAT-trim with reverse unit propagation only. The [recorded digests](checks/certificates.tsv) use Python-SAT 1.9.dev25, Glucose 4 and [DRAT-trim at the pinned revision](https://github.com/marijnheule/drat-trim/tree/2e3b2dc0ecf938addbd779d42877b6ed69d9a985). For optional replay, start in the package directory with DRAT-trim on the search path and use a fresh directory on disk.

```sh
mkdir -p "$HOME/.local/state/agent-scratch"
out=$(mktemp -d -p "$HOME/.local/state/agent-scratch" orderly.XXXXXXXX)
for n in 5 6 7 8 9 10 11
do
  python3 -B checks/certify.py "$n" --work "$out" --checker "$(command -v drat-trim)" || exit 1
done
```
