# FastTree: exact reflective recovery and unbounded compatible-input loss

**Question:** `tazehkand2012.4`, from Tazehkand, Hashemi, and Poormohammadi, *New heuristics on rooted triplet consistency* (2012 preprint; 2013 journal article).

This package analyzes their rooted-triplet **Algorithm 1**, using its static `+1, −1, −1` refined-closeness scores and one-time sorting of every unordered pair. It is unrelated to the likelihood software called FastTree by Price and collaborators.

## Results

**Reflective inputs are recovered exactly, for every tie order.** If the input is the full displayed-triplet set of a rooted binary tree on `N` taxa, the score of pair `x,y` is

\[
C(x,y)=N+2-2|\operatorname{LCAcluster}(x,y)|.
\]

Every within-cluster pair strictly precedes every crossing pair. The output has exactly the source tree's full triplet relation. The approximation factor is one. The original authors' correctness discussion for unrefined closeness is credited; the supplied proof covers the published refined rule and all ties.

**There is no constant approximation factor in general, even on compatible input, for every tie order.** For each `n ≥ 3`, use `N = 3n+1` taxa: anchor `a`, main leaves `x0,…,x(n−1)`, and witnesses `d0,…,d(2n−1)`.

- Bulk requests: `xi xj | xk` for `k < i < j`, numbering `Q = choose(n,3)`.
- Boosters: `a xi | dj` for `j < 2n−i`, numbering `B = n(3n+1)/2`.

Every declared taxon occurs. An explicit binary caterpillar displays all `Q+B` requests. Every FastTree run displays exactly the boosters and none of the bulk requests. Hence

\[
\frac{\mathrm{ALG}}{\mathrm{OPT}}=\frac{3(3n+1)}{n^2+6n+5},\qquad
\frac{\mathrm{OPT}}{\mathrm{ALG}}=\frac N{27}+\frac{16}{27}+\frac{28}{27N}.
\]

This is a complete answer to the reflective subquestion and a uniform approximation obstruction for the general subquestion. **The tight general worst-case ratio as a function of `N` remains open here.** No matching universal `O(N)` approximation guarantee, hardness theorem for other algorithms, or publication-priority certification is claimed.

## Deliverables and formal boundary

- `docs/paper.tex` and `docs/paper.pdf`: manuscript with full proofs and the declaration map.
- `lean/FastTree/`: eight modules containing the concrete definitions and Lean proof draft.
- `lean/palomar/FastTree/`: independent Challenge/Solution, Comparator configuration, and official v0.4 metadata with **32 targets**.
- `docs/theorem-map.md`: complete target-by-target map.
- `docs/sources.md`: primary-source audit, screening, and remaining boundary.
- `fasttree.py`: literal executable algorithm, counterexample generator, Newick output, and optimum witness for the family.
- `checks/verify.py`: independent finite checks, including literal graph-prefix components and all small reflective tie orders.

The formalization defines actual symmetric input triplets, their integer pair scores, a bijection ranking all unordered pairs, and the connected components of every processed-edge prefix. Sorted orders are proved to exist. The output includes all prefix components; its rooted-hierarchy property, singleton initialization, exact one-edge steps, and display criterion are proved. Both result families quantify over **every** score-compatible order. The optimum witness, all input counts, and the least reflective cluster are constructed rather than supplied as assumptions.

The tree model consists of nonempty laminar descendant-cluster families containing the full taxon set; singletons are implicit unless explicitly included. The manuscript explains the usual graph-tree correspondence and the induction identifying graph-prefix components with mutable union-find states. Those implementation/representation bridges, Python execution, and runtime analysis are outside Lean. The main finite mathematical statements have matching proof source.

**Verification status: source-reviewed Lean draft, not compiled.** No Lean kernel, Comparator, NanoDa, axiom audit, or Palomar submission has been run. Challenge placeholders are deliberate; the library and Solution contain no `sorry`, `admit`, new `axiom`, or `unsafe` declarations. Lean and Mathlib are pinned to `v4.37.0-rc1`; the dependency manifest is included. Comparator permits only the standard listed Lean axioms, but no axiom audit is claimed.

## Run the algorithm and checks

From this directory:

```sh
python fasttree.py --family 10
python fasttree.py --family 10 --seed 19 --reverse-ties
python fasttree.py --family 5 --emit-input
python fasttree.py --input examples/family-5.json
python checks/verify.py
python lean/scripts/check_package.py
```

JSON input has `taxa` (distinct strings) and `triplets` (`[x,y,z]` means `xy|z`). Reversed pair orientations are recognized as duplicates. Invalid labels, repeated taxa within a triplet, duplicate triplets, and unused declared taxa are rejected. A tie seed changes only equal-score ordering. Output includes the Newick tree, successful merge trace, and actual input score. Family mode also returns the exact optimum and an explicit compatible Newick witness.

At `n=10`, there are 31 taxa, 120 bulk requests, and 155 boosters. Every run displays exactly 155 of 275 input requests; the provided optimum witness displays all 275.

Finite checks passed for 22 family parameters and 264 runs, 22,473 family pair scores, all 1,068 rooted binary source trees on three through six labelled leaves with 4,272 reflective runs, 15,324 LCA score identities, all 294 reflective tie orders through four leaves, 54 graph-prefix/tree comparisons, and seven invalid-input cases. These experiments supplement the uniform proofs.

The package is prepared for later Palomar validation and submission; it has not been submitted. `lean/scripts/generate_interface.py` reproducibly regenerates the independent interface and metadata, and `lean/scripts/Audit.lean` contains optional future axiom-audit commands.
