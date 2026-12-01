# Source and novelty audit

Initial audit 29 November 2026, America/Chicago. Verification updated 30 November 2026. Scope: question `robinson1981.1`, with `robinson1981.2` noted only as an immediate uniform-null application. No second question directory is bundled into this result.

## Repository audit

Base commit: `0960bcc7ac47dc7e28b8be676aaefecac5665507`.

The coordinating agent searched all 286 then-visible PR titles/descriptions and all 308 fetched remote branch trees. No prior directory or PR for either Robinson 1981 question appeared. The initial audit repeated a scan of all 308 remote root trees for `robinson`, `RF distribution`, and related names, searched reachable commit messages for Robinson/Foulds/distribution/sphere-count work, and queried all-state PR search for `robinson1981` and `"RF" "distribution"`; both PR queries returned no matches. The 30 November exact-ID PR search returned only this PR (#368).

## Original question and exact model

[Robinson and Foulds, *Comparison of Phylogenetic Trees* (1981)](https://doi.org/10.1016/0025-5564(81)90043-2), pp.132–135, defines a partition of the taxa among the vertices, including empty blocks at degree-at-least-three vertices, nonempty blocks at degree-one/two vertices, and the one-vertex tree labeled by all taxa. Labels are not duplicated across vertices. Contraction merges the endpoint blocks. Section 4, p.146 asks for counts under individual contractions, individual decontractions, and combinations for distance-ball probabilities. Theorem 5 identifies the minimum combined length with the symmetric split difference.

The primary paper's full text was inspected via [this hosted scan](https://www.scribd.com/document/920338870/1-s2-0-0025556481900432-main), including its definitions, operation rules, one-vertex case, and split uniqueness statements. The canonical split model used here includes missing trivial splits. It is not the 2020 event-labeled RF metric, and it is not RF on MUL-trees with repeated occurrences of one taxon.

## Literature that already answers part of the question

| Source | Verified scope | Consequence for this package |
|---|---|---|
| [Hendy, Little and Penny (1984)](https://doi.org/10.1137/0144075) | Exact distribution theory for trees with pendant vertices labeled. | Credit the contraction recurrence to these authors. |
| [Steel (1988)](https://doi.org/10.1137/0401050), [author PDF](https://www.math.canterbury.ac.nz/~m.steel/Non_UC/files/research/sym-dif.pdf), pp.541–543, Theorem 1 | `PT(n)` allows arbitrary internal degree but labels only leaves. `P(T,x)` counts all `PT(n)` targets; `Q(T,x)` counts binary targets. Both satisfy the contraction recurrence. | **The arbitrary-degree leaf-only exact-count subproblem was already solved.** Do not describe it as only binary. |
| [Steel (1989), PhD thesis](https://www.math.canterbury.ac.nz/~m.steel/Non_UC/files/research/msteel_thesis.pdf), Definitions 1.2, Lemma 1.3, Theorem 2.3 | Explicit same model distinction, classical leaf-insertion recurrence, and HLP recurrence. | Supplies a fully accessible primary derivation and precise indexing conventions. |
| [Bryant and Steel (2009)](https://doi.org/10.1109/TCBB.2009.32), [author PDF](https://www.maths.otago.ac.nz/~dbryant/Papers/09RFDistance.pdf) | Theorem 3 gives a polynomial algorithm for binary reference and target RF distributions. | Its dynamic-programming and inclusion–exclusion ideas precede the weighted evaluator here. |
| [Hayati and Chindelevitch (2020)](https://doi.org/10.1016/j.compbiolchem.2020.107284) | Improves the binary-tree computation using number-theoretic transforms. | No claim here to beat its binary-case running time. |
| [Foulds and R. W. Robinson (1988)](https://doi.org/10.1016/0012-365X(88)90201-4) | Enumeration of classes permitting multiple vertex labels. | Total-count enumeration is old; no claim that the total number of general trees is a new question. |

The pre-existing `questions.tsv` summary listed binary algorithms and said the general internally labeled model was uncovered. Our audit strengthens its prior-work section: nonbinary leaf-only exact distributions are already explicitly covered by the 1984 recurrence, as reprinted in Steel 1988. The new claim is deliberately limited to the explicit Boolean product reduction and a polynomial evaluator covering the complete original model.

## Search coverage and limits

Searches included the exact paper and problem titles, `Robinson-Foulds distribution multifurcating`, `distribution unresolved`, `arbitrary degree`, `internally labelled`, `general phylogenetic trees distribution`, `pendant 2^n`, `P(T,x) polynomial`, and forward descriptions of the Bryant–Steel and Hayati–Chindelevitch algorithms. Primary papers were used to determine scope. Broad search did not reveal an explicit prior statement of the full original-model isometric product plus its polynomial distribution evaluator. Absence from these searches is not proof of novelty; a specialist literature review remains appropriate.

## Rejected interpretations

- Leaf-only arbitrary-degree trees are not the full original model, but their exact counting recurrence is already known.
- The independent trivial coordinates number `n` only for `n ≥ 3`; on two taxa there is one distinct split.
- Counting binary refinements or contraction histories would weight unresolved trees nonuniformly. The implementation counts compatible split sets once.
- A biological significance test needs a declared null. The reported rational tail/ball probabilities use the uniform full-model null, with no claim of biological calibration.
- The 13 Lean targets passed local kernel verification. The graph interpretation remains a manuscript argument.
