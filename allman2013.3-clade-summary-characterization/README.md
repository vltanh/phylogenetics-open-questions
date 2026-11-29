# An exact information boundary for clade-summary STAR

**Question:** `allman2013.3`, with implications for `allman2013.1` and `allman2013.5`.

**Result:** Marginal clade probabilities recover generalized STAR distances on every finite gene-tree law **exactly when the node numbering is affine in depth**. The usual STAR numbering is therefore the only nonconstant choice, up to scale and offset, that survives this compression without extra information.

**Status:** Original structural progress and a working exact algorithm. The paper and Lean proof draft have been reviewed at source level. **Lean compilation, kernel verification, an executed axiom audit, and Palomar Comparator acceptance have not been performed.** The proof library and Solution have no `sorry`, `admit`, or custom axiom. The eleven Challenge holes are intentional.

## What is established

For a rooted binary tree with one leaf per taxon, let `depth(i,j)` be the literal root-to-MRCA depth. Every node numbering gives distance `2 * a[depth(i,j)]`.

The proof supplies two samples of three actual gene trees with identical frequencies for **every clade**. For one taxon pair, their depths are `(d+2,d,d)` and `(d+1,d,d+1)`. Their mean-distance difference is

\[
\frac{2}{3}\bigl(a_d-2a_{d+1}+a_{d+2}\bigr).
\]

Grafting at depth `d` and enlarging a fourth subtree realizes this witness at every reachable depth on any fixed number of taxa. Thus all second differences must vanish if clade marginals determine the mean distance. The converse follows from the exact count of shared clades along the MRCA-to-root path.

For `n >= 4`, retain these `n-3` additional statistics for each pair:

\[
H_r(i,j)=\mathbb E\,[\operatorname{depth}(i,j)-r-1]_+,
\qquad 0\le r\le n-4.
\]

Let `z(i,j)` be the sum of probabilities of proper non-singleton clades containing the pair. Then **every** numbering is recovered by

\[
D_a(i,j)=2\left[a_0+(a_1-a_0)z(i,j)
+\sum_{r=0}^{n-4}(a_r-2a_{r+1}+a_{r+2})H_r(i,j)\right].
\]

Each extra coordinate is indispensable even given all the others and the entire marginal-clade vector. The witnesses are a diagonal family of ambiguity directions. We also prove that any family of scalar feature expectations allowing **affine-linear reconstruction** of the whole hinge vector for a fixed pair must have at least `n-3` members. The bound does not concern arbitrary nonlinear encodings, or global minimality across different taxon pairs.

The authors' alternative numbering `(4,3,1)` provides a direct topology consequence. The two equal-clade samples force UPGMA to return `((0,1),(2,3))` and `((0,2),(1,3))`, respectively, for every choice between tied minima. Exact distance tables and both second-merge inequalities are included in Lean.

## Source question and novelty boundary

Allman, Degnan and Rhodes, *Species tree inference by the STAR method and its generalizations*, JCB 20 (2013), 50–61, [DOI 10.1089/cmb.2012.0101](https://doi.org/10.1089/cmb.2012.0101), already established the ordinary STAR clade formula and MSC consistency. Their Section 5 proposes using estimated clade probabilities to construct a concordance tree. Those results are credited background.

Degnan's [2013 follow-up](https://psb.stanford.edu/psb-online/proceedings/psb13/degnan.pdf) already compares alternative numberings using moments and approximate sample sizes. This package develops a different result: the exact information retained or lost by the clade-summary interface, and an augmentation permitting later changes of numbering.

The classification applies to arbitrary finite gene-tree laws and empirical samples. It **does not** assert nonidentifiability within the MSC species-tree model. It does not resolve optimal finite-sample numbering, missing taxa, multisample balancing, gene-tree estimation error, or uniform superiority in topology error. The original authors have not been contacted and have not endorsed the draft.

## Files and formal correspondence

| Deliverable | Location |
|---|---|
| Draft manuscript | `docs/paper.tex`, `docs/paper.pdf` |
| Exact implementation | `clade_star.py` |
| Independent exact enumeration and results | `checks/verify.py`, `checks/results.json` |
| Theorem-free canonical definitions | `lean/CladeSummary/Defs.lean` |
| Literal tree, clade and MRCA bridge | `lean/CladeSummary/Trees.lean` |
| Actual six-tree witnesses at every depth | `lean/CladeSummary/Witness.lean` |
| Affine characterization | `lean/CladeSummary/Characterization.lean` |
| Hinge reconstruction and diagonal witnesses | `lean/CladeSummary/Hinges.lean` |
| Sharp bound for linear reconstruction | `lean/CladeSummary/Minimality.lean` |
| Exact distance tables and UPGMA certificates | `lean/CladeSummary/Example.lean` |
| Independent Palomar targets and supplied proofs | `lean/palomar/CladeSummary/` |
| Static source checks and optional later axiom audit | `lean/scripts/` |

The formal tree is inductive, with actual leaf sets and recursive MRCA depth. Validity requires disjoint child leaf sets, so every label occurs once. The proof shows that counting vertices is counting distinct clades. Formal clades include singleton and full-set clades; the shared sum minus one equals the sum of proper shared clade probabilities used by the Python interface. No tree statistic or coalescent conclusion is assumed through an abstract interface.

The numbered paper statements map to the eleven independent Palomar targets in `comparator.json`. The Challenge imports only theorem-free definitions; the Solution imports the proof library and never imports the Challenge. Lean/Mathlib are pinned to `v4.37.0-rc1`. The manifest is included for reproducibility; no dependencies were installed during this work.

## Running the algorithm

Only Python's standard library is needed. All arithmetic uses exact rational numbers.

```sh
python clade_star.py summarize --trees examples/positive.nwk --hinges > /tmp/positive_summary.json
python clade_star.py infer --summary /tmp/positive_summary.json --numbering 4,3,1
python clade_star.py infer --summary examples/clades_only.json
python clade_star.py witness --taxa 8 --depth 3
```

Without `--numbering`, inference uses ordinary STAR `(n,n-1,...,2)`. Without `--hinges`, summarization stores only proper non-singleton clade probabilities. A non-affine query on that compressed summary is rejected with a specific information-loss explanation. An affine query needs no augmentation.

Newick input must be rooted, binary, and complete, with each taxon appearing once. Branch lengths and internal node support labels are ignored. `--weights` accepts a JSON list of nonnegative rational locus weights with positive total. The tool normalizes the weights. Independently supplied probability estimates are accepted as estimates; joint realizability is not certified.

For `L` gene trees, dense profile construction takes `O(L n²+n³)` arithmetic operations and `O(n³)` numeric storage plus the sparse clade table. Affine inference from a supplied sparse clade table takes `O(n²+Σ|C|²)` arithmetic operations, followed by `O(n³)` for this straightforward UPGMA implementation. These are not rational bit-complexity bounds and are not formalized in Lean.

## Checks performed

```sh
python checks/verify.py
python lean/scripts/check_package.py
```

The independent exact checks passed:

- All **11,464** rooted binary labelled trees on two through seven taxa for the literal clade/depth bridge.
- All numbering basis vectors on all **1,069** trees through six taxa for augmented reconstruction.
- **253** all-depth witness embeddings through 25 taxa, including the diagonal hinge differences.
- Exact rational clade/depth information ranks on four, five and six taxa: respectively **1, 2 and 3** missing directions.
- **40** rationally weighted laws, including zero weights.
- The different-topology example, insufficient-information rejection, and Newick round trip.

Static checks verify identical Challenge/Solution signatures, the theorem-free import boundary, and absence of admitted proofs or custom axioms. Source hashes are recorded in `checks/static_package.json`.

For a later verification environment, the package includes ordinary Lake configuration, an optional `Audit.lean`, and the Comparator configuration. No kernel acceptance is inferred from the independent Python checks or from source review.

## Next work

The information boundary under a restricted MSC family may differ from the unrestricted-law boundary proved here. Other open directions include robustly estimating the hinge profile from uncertain trees, selecting numberings for topology accuracy, missing-taxon summaries, and cross-pair compression. The new profile makes it possible to compare numberings after discarding the original trees; it does not itself select the statistically best numbering.

## Prepared archive

`submission.zip` contains the complete source package, paper, checks, examples where applicable, and the repository license. `MANIFEST.json` lists file hashes. See `SUBMISSION.md` for the entry points and pending validation steps. The archive has not been submitted externally.
