# Research and prior-attempt audit

Status: **Partial**. Catalogue target: **qmc.2**, Snir and Rao (2010), “Quartets MaxCut: A Divide and Conquer Quartets Algorithm”, DOI [10.1109/TCBB.2008.133](https://doi.org/10.1109/TCBB.2008.133). Audit conducted 29 November 2026 (America/Chicago).

## Selection and repository exclusions

Pinned main commit: `0960bcc7ac47dc7e28b8be676aaefecac5665507`. The initial screen included 307 branch names and root-directory inventories of 16 broadly named research/theory branches. New PRs were checked again before publication; the original 286-record inventory is the complete initial snapshot, not the final PR count.

The catalogue describes `qmc.2` as asking whether QMC maximizes consistent quartets or returns an optimal tree, and notes that its two heuristics lack complete performance/running-time guarantees. We chose its cut-quality direction because an exact-ratio obstruction is stronger and more inspectable than an inference from generic NP-hardness.

The coordinating session downloaded and screened the complete main-tree inventory, available remote branch inventories and 286 pull-request records (titles, descriptions and head branches). Searches covered exact candidate IDs `bendor1998.4`, `jiang2001.1`, `qmc.2`, `qmc-fast.1`, `snir2012.2`, and QMC/MaxCut/quartet terms. Exact-ID PR searches found no previous target attempt for `qmc.2`. Related QMC branches and source directories were inspected rather than treating a new directory name as evidence of novelty.

The important prior result is **PR #201, `davidson2018.1`**. Its current paper and research record were read. It proves a guarded QMC reconstruction theorem for path-covering inputs including efficient quartet systems; it also contains weighted recovery extensions. Its initial investigation searched for exact-ratio cut obstructions within EQS and found none in the finite tests. It explicitly left unmodified QMC behavior open. We excluded the guard/recovery problem, did not claim any new EQS theorem, and did not rename that work. Our three-quartet seed and arbitrary class replacements target the original 2010 arbitrary-input performance question. A relationship in algorithmic vocabulary is disclosed, not hidden.

No repository-wide catalogue status was changed. The new directory is intended to be one independent PR for this one question.

## Primary sources read and retrieval limits

1. **Snir and Rao (2010)**, DOI above: the catalogue's cited question and the source metadata were verified. The author PDF endpoint `https://research.haifa.ac.il/~ssagi/published%20papers/Snir-Quartet-MaxCut-TCBB-2010.pdf` timed out, and IEEE's landing page did not expose its full text. We do not claim full-text access to that PDF.
2. **Snir and Rao (2012)**, *Quartet MaxCut: A Fast Algorithm for Amalgamating Quartet Trees*, DOI [10.1016/j.ympev.2011.06.021](https://doi.org/10.1016/j.ympev.2011.06.021). The primary article text was read in an indexed full-text copy at `https://www.scribd.com/document/983437615/1-s2-0-S1055790311003101-main`; the hosting wrapper's generated summary was not treated as scientific evidence. Section 2.1.1 defines the good/bad graph and parameter search; its recursive description routes 3–1 quartets using artificial taxa and stops 2–2 records. These semantics distinguish our exact first-cut claim from a new recursive heuristic.
3. **Snir and Yuster**, *Reconstructing Approximate Phylogenetic Trees from Quartet Samples*, SODA 2010 author manuscript, [PDF](https://math.haifa.ac.il/raphy/papers/quartets.pdf), especially §2.2. This directly accessible primary PDF supplies good edges of weight +1, bad edges of weight −α, and the satisfied/violated/deferred contributions. The later journal article is SIAM Journal on Computing, DOI [10.1137/11086964X](https://doi.org/10.1137/11086964X). Its sampled-input approximation guarantees are not refuted by an adversarial compatible example.
4. **Han and Molloy (2023)**, *Improving quartet graph construction for scalable and accurate species tree estimation from gene trees*, DOI [10.1101/gr.277629.122](https://doi.org/10.1101/gr.277629.122). This primary TREE-QMC work was screened for later changes to quartet graph construction and the recursion; it does not turn an arbitrary exact-ratio counterexample into a theorem about every implementation.
5. **Arvanitakis, Chatziafratis, Luo and Makarychev (2026)**, *Optimal Phylogenetic Reconstruction from Sampled Quartets*, [arXiv:2604.17461v1](https://arxiv.org/html/2604.17461v1), STOC DOI [10.1145/3798129.3800885](https://doi.org/10.1145/3798129.3800885). The introduction and results section give linear-sample approximate reconstruction and a matching information-theoretic order under uniform sampling and random classification noise. This substantially advances the direction asked by `snir2012.2`; it was excluded as a new problem claim and is explicitly credited in the paper and PR materials.
6. **Della Vedova and Wareham (2002)**, *Optimal algorithms for local vertex quartet cleaning*, DOI [10.1093/bioinformatics/18.10.1297](https://doi.org/10.1093/bioinformatics/18.10.1297), was screened while considering `jiang2001.1`. It concerns related local cleaning. No assertion that it completely resolves the independent-edge version is made here.

Searches included the original titles and author names, exact catalogue IDs, QMC good/bad ratio optimality, compatible or consistent counterexample, maximum ratio cut, efficient quartet systems, weighted QMC, TREE-QMC, and sampled quartet approximation. A secondary modern implementation page already reports generic random-input suboptimality; that observation is not presented as our novelty and is not used as a primary theorem source.

This is a bounded literature search. We found no statement of the explicit unique bad cut on compatible input, its sharp symmetric-weight threshold, or the thin class-replacement/Pell family in the sources examined. Expert historical review remains appropriate; absence from our search is not a proof of priority.

## What was established

The three-quartet seed `02|14,01|25,03|15` has a concrete compatible tree. Exact cut enumeration found its unique ratio-5 cut `{1,4,5}|{0,2,3}`. Independent enumeration of all 105 binary six-taxon trees confirms optimum three and forced score two.

The proof was strengthened beyond that finite example:

- Symmetric seed weights `(p,q,p)` admit an exact necessary-and-sufficient maximizing threshold `4p²−pq−2q²≥0`, strict for uniqueness.
- The complete 64-cut polynomial certificate includes trivial and singleton cuts.
- Class sizes `(t,1,a,b,b,a)` turn weights into distinct unweighted thin quartets; representative counting transfers the inequality and its equality case. Every taxon remains active.
- Taking `a=b=1` gives every `n≥6`, with exact output ratio two thirds.
- An integer recurrence preserves `4b²−ab−2a²=1` and produces ratios converging from above to `(7−√33)/2`, with an explicit error estimate.

At the bad cut all records are 2–2, so the forced loss needs no conjecture about later QMC calls. The equality argument handles trivial projected cuts and proves every clone class monochromatic; omitting that step would not establish uniqueness.

## Review and formal scope

A separate agent independently reviewed the mathematics and the Python checks. It confirmed the weighted threshold, common `a²b²` cloning factor, equality rigidity, explicit tree compatibility, thinness, exact forced score and Pell bound. Another agent wrote and source-reviewed the arithmetic Lean module. The finite, clone and split proof sources were independently read; concrete source issues found during review were corrected.

Lean proofs use explicit compatible split families and concrete quartet memberships. They do not assume an optimal tree, a successful QMC execution, or the desired approximation result as a structure field. The standard correspondence between compatible split families and trees, plus the explicit leaf-class refinement construction, is the stated interpretation. A separate formal graph representation and a stochastic implementation execution model are outside the package.

Lean, Lake, Comparator and NanoDa were not run, as requested. The only intended placeholders are in the independent Challenge. Source review and static checks are described accurately; no kernel-verified claim is made.

## What remains open

The tight worst-case ratio of exact-ratio QMC, the behavior of its particular approximate/randomized MaxCut implementations, and its running-time questions are not settled. The limiting constant is an upper bound supplied by a family, not an optimal lower guarantee. Improving quartet graph construction or adding a guard may avoid this family; no such positive algorithm theorem is claimed here.
