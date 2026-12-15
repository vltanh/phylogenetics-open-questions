# Consistent network estimation from ordered blocks, site patterns and tree distances

For rooted binary tree-child networks with no reticulation child of the root, $2^{n-1}$ ordered sites suffice for block-law identification under the Francis and Moulton model. Overlapping block frequencies give a consistent rational grid estimator. A pooled determinant rule is strongly consistent for the identifiable rooted level-1 quotient of Allman, Baños and Rhodes under independent bounded loci. Its determinant perturbation bound has optimal constant $k/k^{k-1}$ for alphabet size $k$. Ordered polynomial sign tests are strongly consistent for generic triangle-free semi-directed level-1 models from site patterns and for the mixed topology of Xu and Ané from mean displayed-tree lengths.

[Paper](docs/paper.pdf) · [TeX](docs/paper.tex) · [Question](../../../questions/warnow2025.3.json) · [Sources](RESEARCH.md)

## Scope

The methods cover the identifiable targets under their respective sampling assumptions. The ordered model uses $0<\mu<1/q$ and $0<p<1$ with $p\ne1/2$. The ultrametric target contracts short cycles and forgets directions in 4-cycles. The site-pattern procedure permits unknown reticulation count and unknown JC, K2P or K3P family. The mixed topology requires displayed-tree path lengths or sufficiently accurate sample means. Neither semi-directed target includes a root.

## Checks and proof map

Run `python3 -B checks/verify.py` to enumerate small network profiles and check emission probabilities, transitions, determinant sharpness, triple classification and sign decisions. The [archive](submission.zip), [checksum](submission.zip.sha256) and [manifest](MANIFEST.sha256) identify the source package.

In `lean/` run `lake build` and `lake env lean scripts/Audit.lean`. The [Challenge](lean/palomar/RMNetwork/Challenge.lean) contains comparison statements with proof placeholders. The [Solution](lean/palomar/RMNetwork/Solution.lean) imports [Main](lean/RMNetwork/Main.lean) independently. The audit checks the library and Solution. The [Comparator configuration](lean/palomar/RMNetwork/comparator.json) specifies the targets.

Lean proves ordered-block identification and grid consistency from the network definition, the optimal determinant constant, triple reading, finite and almost-sure recovery given the population comparisons and a correct topology table, and consistency of finite ordered polynomial tests given population inclusion and exclusion. The manuscript applies the published population and graph theorems, justifies genericity, constructs the semialgebraic tests by quantifier elimination and gives the bit-cost argument.

[Model](lean/RMNetwork/Model.lean) encodes a directed graph and its switching law. [Window](lean/RMNetwork/Window.lean) specifies the grid for arbitrary block length. [LogDet](lean/RMNetwork/LogDet.lean) defines the pooled tables and the tolerance rule. [Keys](lean/RMNetwork/Keys.lean) gives the population comparisons and finite lookup. [Statistics](lean/RMNetwork/Statistics.lean) defines the polynomial sign rule.

[Formal scope](docs/REPORT.md) · [Credits](docs/CREDITS.md)

| Theorem | Implementation | Manuscript |
| :--- | :--- | :--- |
| `retic_limit` | [Candidates](lean/RMNetwork/Candidates.lean) | Theorem 1, reticulation bound |
| `finiteCandidates` | [Candidates](lean/RMNetwork/Candidates.lean) | Theorems 1 and 2, size bound and enumeration |
| `evaluationBound` | [Candidates](lean/RMNetwork/Candidates.lean) | Theorem 2, evaluation bound |
| `detErrorSharp` | [Cofactor](lean/RMNetwork/Cofactor.lean) | Theorem 3, determinant perturbation |
| `detError` | [Cofactor](lean/RMNetwork/Cofactor.lean) | Theorem 3, determinant perturbation |
| `windowConsistent` | [Consistent](lean/RMNetwork/Consistent.lean) | Theorem 2, grid consistency |
| `gridConsistent` | [Consistent](lean/RMNetwork/Consistent.lean) | Theorem 2, grid consistency |
| `tripleRead` | [Decoder](lean/RMNetwork/Decoder.lean) | Section 4, population key, gap and table lookup |
| `lookupCorrect` | [Decoder](lean/RMNetwork/Decoder.lean) | Section 4, population key, gap and table lookup |
| `finiteGap` | [Decoder](lean/RMNetwork/Decoder.lean) | Section 4, population key, gap and table lookup |
| `strongImproved` | [Eventual](lean/RMNetwork/Eventual.lean) | Theorem 3, almost-sure recovery |
| `strongRecovery` | [Eventual](lean/RMNetwork/Eventual.lean) | Theorem 3, almost-sure recovery |
| `sizeIdentifies` | [Identify](lean/RMNetwork/Identify.lean) | Theorem 1, ordered site identification |
| `shortIdentifies` | [Identify](lean/RMNetwork/Identify.lean) | Theorem 1, ordered site identification |
| `blockIdentifies` | [Identify](lean/RMNetwork/Identify.lean) | Theorem 1, ordered site identification |
| `mass_maclaurin` | [Maclaurin](lean/RMNetwork/Maclaurin.lean) | Theorem 3, symmetric product bound |
| `tableRecovery` | [Main](lean/RMNetwork/Main.lean) | Theorem 3, recovery from the topology table |
| `means_control` | [Means](lean/RMNetwork/Means.lean) | Theorem 4, concentration of observed means |
| `detOptimal` | [Optimal](lean/RMNetwork/Optimal.lean) | Theorem 3, sharpness |
| `finiteRecovery` | [Recovery](lean/RMNetwork/Recovery.lean) | Theorem 3, finite-sample recovery |
| `improvedRecovery` | [Recovery](lean/RMNetwork/Recovery.lean) | Theorem 3, finite-sample recovery |
| `signConsistent` | [Signs](lean/RMNetwork/Signs.lean) | Theorem 4, polynomial decisions |
| `orderedConsistent` | [Signs](lean/RMNetwork/Signs.lean) | Theorem 4, ordered search applied in Theorems 5 and 6 |
