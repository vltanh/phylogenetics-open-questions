# Selection and novelty record

## Exact question and scope

The repository's `questions.tsv` identifies `mossel2001.1` as a theoretical
question in “Fast convergence and information-theoretic sample complexity,”
sourced to Mossel (2001), Remark 13, page 293. It asks whether Theorems 1 and 2
extend to general trees with the branching number replacing `d`. The author
states that he believes they do not.

The original manuscript was read, including Theorems 1 and 2, the definitions
of reconstruction, and Remark 13. These concern ancestral-state reconstruction
on general locally finite rooted trees. They do not impose a minimum number of
children. The present construction uses unary vertices and remains within that
scope. Suppressing those vertices would change the edge channels and is not an
equivalent instance of the homogeneous-channel question.

## Repository audit

The coordinating agent audited the main tree at commit `0960bcc7` and the bodies
of all 286 pull requests available in the repository audit. It found no prior
approach to `mossel2001.1` or a directory addressing the present construction.
The check used question identifiers, source names, branching-number terms and
theorem-specific descriptions, not only directory names.

Two initially considered questions were rejected because of existing work:

- [`janson2004.3`, PR #9](https://github.com/vltanh/phylogenetics-open-questions/pull/9)
  already gives an exclusion recursion deciding eventual common support,
  a blocking certificate, an algorithm and Lean material.
- [`janson2004.2`, PR #32](https://github.com/vltanh/phylogenetics-open-questions/pull/32)
  already develops a partial quadratic-contraction erasure basin.

No work on either question is included here. The catalogue is not edited by
this directory. The repository audit is a search record at the stated revision,
not a claim about later submissions.

## Primary literature reviewed

| Source | Relevant content and disposition |
| --- | --- |
| E. Mossel, *Reconstruction on trees: Beating the second eigenvalue*, Ann. Appl. Probab. 11 (2001), 285–300, [DOI](https://doi.org/10.1214/aoap/998926994), [author PDF](https://www.stat.berkeley.edu/~mossel/publications/second.pdf) | Theorems 1 and 2 give the positive regular-tree examples. Remark 13 anticipates that replacing `d` by branching number fails. Neither these positive results nor that prediction is claimed as new. |
| R. Lyons, *Random walks and percolation on trees*, Ann. Probab. 18 (1990), 931–958, [DOI](https://doi.org/10.1214/aop/1176990730) | Standard branching-number flow and cutset characterizations. Used only as background. |
| E. Mossel and Y. Peres, *Information flow on trees*, Ann. Appl. Probab. 13 (2003), 817–844, [DOI](https://doi.org/10.1214/aoap/1060202828), [author PDF](https://www.stat.berkeley.edu/~mossel/publications/inf_flow.pdf) | General-tree reconstruction above the squared-eigenvalue threshold. Does not supply the claimed fixed bounded-degree counterexample below it. |
| S. Janson and E. Mossel, *Robust reconstruction on trees is determined by the second eigenvalue*, Ann. Probab. 32 (2004), 2630–2649, [DOI](https://doi.org/10.1214/009117904000000153), [author PDF](https://www.stat.berkeley.edu/~mossel/publications/robust.pdf) | Boundary-noise robustness and the squared-eigenvalue threshold on general trees. Here loss of information is implemented by unary paths inside the tree, without extra boundary noise. |
| E. Mossel, *Survey: Information flow on trees*, DIMACS Series 63 (2004), 155–170, [author PDF](https://www.stat.berkeley.edu/~mossel/publications/inf_survey.pdf) | Survey of regular-tree and general-tree reconstruction and related open questions. No answer of the stated fixed-tree strength was located. |

The general-tree literature on roughly symmetric binary channels was also
screened, including the work of Borgs, Chayes, Mossel and Roch. Its positive or
nonreconstruction results for those channel ranges were not substituted for a
resolution of the highly asymmetric/large-alphabet question.

## Searches and conclusion

Both available web search engines were used. Searches combined exact source
phrases and theorem labels with variants of:

- `Mossel Remark 13 general trees branching number Theorems 1 2`;
- `reconstruction beating second eigenvalue general trees counterexample`;
- `asymmetric binary reconstruction branching number general tree`;
- `large alphabet Potts reconstruction branching number`;
- `spherically symmetric tree reconstruction pipes stretched subdivision`;
- `nonreconstruction bounded degree branching number long unary paths`.

The reviewed primary sources and search results did not locate a published
solution with one fixed bounded-degree tree working for every finite alphabet
and every positive stationary vector. This is a bounded literature-search
finding, not a guarantee of priority. A later reader who locates an earlier
proof should update the attribution and PR description. The negative prediction
is explicitly attributed to the original author.

## Why this result was pursued first

The question is from 2001, has an explicit negative prediction, and reduces to
a tractable obstruction in general-tree geometry. A counterexample can settle
both channel families together. The construction is explicit and has a modest
fixed degree bound, and its finite-channel proof applies to arbitrary
correlations among path heads.

Two weaker approaches were rejected during development:

1. Choosing a different stretched regular tree separately for each channel
   would not refute an extension allowing the asymmetry/alphabet threshold to
   depend on the tree. The final tree is chosen once for the whole class.
2. Assuming an entropy or divergence envelope in Lean would leave the core
   statistical claim unproved. The final draft derives the terminal-path bound
   directly from finite probabilities, Hellinger tensorization and mixtures.

## What remains open

This construction does not settle versions restricted to minimum out-degree
two, or identify an optimal maximum degree, or maximize the interval of channel
parameters. Those are separate questions and are not presented as resolved.
Independent external review and actual Lean/comparator verification also remain
pending; they are verification tasks, not mathematical assumptions of the proof.
