# High-confidence expected rooted subtrees are NP-complete

**Question:** `ng2000.3` (Ng, Steel and Wormald, 2000, Section 4, p. 234).

For rationally encoded probabilities, every fixed rational confidence **0 < c < 1** gives an NP-complete expected-subtrees problem. The **c = 1** endpoint is the known polynomial rooted-compatibility problem. For an arbitrary fixed real c < 1, the reduction also gives hardness on promised rational inputs by choosing a fixed rational a with c ≤ a < 1.

This is a research draft. The new finite reduction and its promises are verified in Lean. Classical graph-three-coloring hardness, polynomial encodings, rational linear-programming certificate bounds and the known endpoint algorithm remain explicitly external complexity facts. Publication priority and human review remain outstanding.

## Strength of the result

The reduction works even when:

- Every queried subtree has **three or six distinct leaves**.
- **All input subtrees are jointly compatible**, with one explicit common displaying tree.
- **Every taxon occurs in an input subtree**.
- The only prescribed probabilities are **a, (1+2a)/3 and 1**, for fixed c ≤ a < 1.
- Every constructed yes-instance admits a distribution on **at most four trees sharing a fixed backbone**.

An n-vertex source graph gives **9n+4 taxa**. The concrete input list has at most `27(3n+1)^2 + 15n + 3n^2 + 2` records. Repeated records assign the same probability, even after identifying independent child swaps.

The problem prescribes **exact marginal probabilities**. The confidence condition is an input restriction, not a replacement of equality by a lower-bound constraint.

## Construction

Use a gate Z and indicators X(v,k) for the three possible colors at each vertex. Give each indicator probability a+(1−a)/3; prescribe probability a for the gate and for gate-indicator, different-color-at-one-vertex, and same-color-across-an-edge intersections.

A proper coloring yields four outcomes: one all-true outcome of weight a and three cyclic colorings of weight (1−a)/3. Conversely, the moment equations force every positive outcome outside the gate to choose exactly one color at every vertex and to respect every edge. Since a < 1, one such outcome exists.

Each Boolean indicator is a displayed rooted triple on its own three-leaf block. Certainty triples separate blocks; one six-leaf query then represents the conjunction of two indicators. The reverse reduction quantifies arbitrary complete-tree distributions. It does not assume candidate trees have the constructed backbone.

## Files and formal scope

- [Paper source](docs/paper.tex) and [six-page PDF](docs/paper.pdf).
- [Main finite-list reduction](lean/ExpectedSubtrees/Input.lean): `inputList_feasible_iff_colorable`.
- [Boolean probability proof](lean/ExpectedSubtrees/Coloring.lean): arbitrary positive-weight extraction and the four-outcome construction.
- [Tree integration](lean/ExpectedSubtrees/Reduction.lean): literal tree queries and arbitrary distribution witnesses.
- [Restriction semantics](lean/ExpectedSubtrees/Restriction.lean): `BTree.displays_iff_restriction` proves equivalence with actual deletion, unary suppression and child swaps.
- [Input promises](lean/ExpectedSubtrees/Promises.lean), [size bound](lean/ExpectedSubtrees/Size.lean), and [unordered duplicate consistency](lean/ExpectedSubtrees/QueryIdentity.lean).
- [Independent Palomar package](lean/palomar/ExpectedSubtrees/): Challenge, Solution, metadata and comparator configuration.
- [Independent computational audit](checks/independent_audit.py), using literal pruning rather than the Lean display predicate.

The Lean scalar type is an arbitrary linearly ordered field, covering rational and real finite weights. Repeated weighted outcomes are allowed and may be merged. A distribution is explicitly nonnegative and normalized.

## Reproduce verification

The project pins **Lean 4.37.0-rc1** and the matching Mathlib commit in its manifest. From `lean/`, fetch dependencies and their cache on a normal host, then run:

```bash
lake exe cache get Mathlib.Data.Rat.Lemmas Mathlib.Tactic.Linarith
lake env python3 scripts/verify.py
python3 scripts/check_package.py
lake env lake comparator --config=palomar/ExpectedSubtrees/comparator.json
```

The Python package checker uses PyYAML; add `--schema /path/to/formalization.schema.json` to validate against the published v0.4 metadata schema. It also checks every Challenge/Solution theorem header, metadata mapping, copied definition and proof-hole boundary. A conventional `lake build` is supported; the verification script compiles sequentially to keep resource use bounded.

From this directory, run the independent audit with:

```bash
python3 checks/independent_audit.py
```

The manuscript uses standard LaTeX packages; run `pdflatex paper.tex` twice from `docs/`.

## Observed verification

- All **10 library modules**, independent Challenge and Solution compiled with `autoImplicit=false`.
- The audit checked **486 library/Solution declarations** and found only `propext`, `Classical.choice` and `Quot.sound`.
- **58 independent copied definitions** match their library sources exactly.
- All **12 Challenge/Solution theorem headers and metadata mappings** match; the v0.4 metadata schema passes.
- The proof libraries and Solution contain no admitted proof. The Challenge's 12 theorem placeholders are intentional.
- Independent checks passed on **10,395 seven-leaf binary trees**, including all 99 separated trees; **18 exact rational four-tree distributions**; **15,138 marginal equations**; joint compatibility, all-taxa activity and the K4 obstruction.
- The six-page PDF was rendered and every page visually inspected.

See [Lean verification log](docs/lean-verification.log).

### Comparator execution boundary

The normal comparator resolved dependencies and began building the independent Challenge, then stopped before comparison with:

```text
bwrap: loopback: Failed to create NETLINK_ROUTE socket: Operation not permitted
```

The [exact comparator log](docs/comparator-log.txt) records the command and exit status. No sandbox relaxation was used. **Comparator/NanoDa acceptance has not been established**, and no Palomar submission has been made. Rerun the supplied configuration on a compatible host.

## Sources

- [Ng, Steel and Wormald (2000)](https://doi.org/10.1016/S0166-218X(99)00160-2), [author PDF](https://www.math.canterbury.ac.nz/~m.steel/Non_UC/files/research/two-root.pdf), original confidence question on p. 234.
- [Garey, Johnson and Stockmeyer (1976)](https://doi.org/10.1016/0304-3975(76)90059-1), classical graph-three-coloring hardness.
- Aho, Sagiv, Szymanski and Ullman (1981), *Inferring a tree from lowest common ancestors with an application to the optimization of relational expressions*, SIAM Journal on Computing 10, 405–421, the known rooted-compatibility endpoint.
