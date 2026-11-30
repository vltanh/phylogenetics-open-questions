# Exact one-NNI correction with unrestricted gene rooting

**Question:** `gorecki2012-deep.2` — extend deep-coalescence reconciliation to error correction in unrooted gene trees.

**Status: partial progress; source-reviewed Lean draft, not compiled.** This package settles the complete one-NNI correction neighborhood against a fixed rooted species tree. Each neighbor receives its own optimal root. Larger correction neighborhoods and species-tree optimization remain open here.

## Result

For an original internal edge with four arbitrary-size arms `AB | CD`, the NNI `AC | BD` has optimal score

\[
\min\left\{C((A,C),(B,D)),\;
b_X+C(N_X)-C(O_X):X\in\{A,B,C,D\}\right\}.
\]

Here `b_X` is the original minimum over root edges inside arm `X`, **including its attachment edge**; `O_X` and `N_X` are its original and new exterior trees. Their taxon sets agree. Replacing the exterior therefore adds the same score difference to every root in that arm. The fifth case is the central root.

The sweep returns one attaining root-edge identifier for each neighbor. It supports missing species, repeated gene labels, weak-edge masks, and move penalties. It does not enumerate all optimal roots, whose total output could be quadratic.

All directed component summaries and root minima are computed once. A neighbor then requires seven LCA queries. For `n` gene leaves and `w` permitted internal edges, the exact count is `5n − 9 + 14w`. With constant-time LCA queries, the sweep takes **O(n)** time and space. The prototype's Euler-tour sparse table takes **O(m log m)** preprocessing and storage for `m` species vertices, so its actual overall bound is **O(m log m + n)**.

The proof permits arbitrary integer local joining costs that depend on child taxon sets. Actual weighted species-tree distances are a specialization. The linear bound additionally requires constant-time summary and cost operations; it does not follow for an arbitrary set function. The executable currently implements unit species-edge weights.

## Run

```sh
python3 prototype/nni.py checks/example.json
python3 checks/verify.py
python3 lean/scripts/check_alignment.py
```

Input trees are nested binary JSON arrays with string species labels. The top-level gene root is only an encoding and is suppressed. The species root is fixed. Species labels must be distinct; gene labels can repeat.

The output lists every candidate's corrected central edge, swapped arm vertices, optimal root edge, raw DC score, normalized extra lineages, and penalized objective. `weak_edges` optionally restricts the original internal edge IDs; `penalties` accepts objects `{"edge": [u, v], "cost": nonnegative_integer}`. The unchanged topology is always an available candidate. Use a first unrestricted run to inspect vertex IDs.

The raw score is the sum of sibling-LCA path lengths, matching Equation (1) of the original 2012 paper. The standard extra-lineage score subtracts the number of species edges in the minimal subtree joining the sampled species. This offset is independent of gene topology and root. The checker counts crossed species edges directly, including for repeated and missing labels.

## Evidence and limits

Independent graph/root enumeration passed **1,792 tree pairs, 11,670 candidate optima, 187,626 root scores, 32,936 directional minima, and 187,626 normalization checks**. It includes exhaustive pairs through five taxa plus deterministic random cases with missing species, repeated labels, edge masks, and penalties. Every returned witness attains the independently enumerated minimum. The exact query count was checked for every instance.

The [paper source](docs/paper.tex) has seven numbered statements mapped to eleven Palomar targets. The [Lean library](lean/NNICorrection/) uses actual inductive binary trees, actual recursively enumerated edge roots, and actual species-tree LCA paths. It proves an attained minimum, not a theorem conditional on an assumed score table. The standalone [Challenge](lean/palomar/NNICorrection/Challenge.lean) imports only Mathlib and repeats the canonical definitions; the [Solution](lean/palomar/NNICorrection/Solution.lean) has exactly matching target headers.

**No Lean compiler, kernel axiom audit, or Comparator run was performed.** The library and Solution contain no admitted proofs or added axioms; only Challenge targets contain deliberate holes. Compilation may reveal elaboration errors. The Python program, full graph-to-syntax refinement, RMQ implementation, and whole-program complexity are outside the Lean claims. The standard MRCA/coalescent-history equivalence is cited background, with the normalization argument explained in the paper. No stochastic consistency result is claimed.

## Prior art

The original [2012 DC rooting algorithm](https://doi.org/10.1007/978-3-642-32241-9_45) is background. [Simultaneous NNI correction and rooting for duplication/loss](https://doi.org/10.1186/1471-2105-13-S10-S14) was already established in 2012; this draft supplies the DC extension and a generic exterior argument. [Rooted SPR/TBR correction](https://doi.org/10.1186/1471-2105-13-S10-S11), [unrooted polytomy refinement](https://doi.org/10.1186/1471-2105-15-S13-S3), and [NNI species-supertree search](https://doi.org/10.1007/978-3-642-30191-9_11) are distinct close antecedents. No priority claim beyond this literature audit is made.

The package follows the Fischer reference layout and pins Lean/Mathlib `v4.37.0-rc1`. [Palomar metadata and comparator configuration](lean/palomar/NNICorrection/) are ready for review and later compilation. There has been no submission, acceptance, or author endorsement. AI systems prepared the research, code, and manuscript; no human mathematical review is claimed.

## Submission files

- [Rendered draft paper](docs/paper.pdf) and [LaTeX source](docs/paper.tex).
- [Submission archive](submission.zip), [archive checksum](submission.sha256), and [file manifest](MANIFEST.sha256).
- [Verification record](checks/verification.json).

Run `python3 checks/package.py` to reproduce and verify the archive after rendering the paper. The package is ready for submission review; compilation and external submission remain separate.
