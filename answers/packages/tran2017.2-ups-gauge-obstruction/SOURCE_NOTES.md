# Source and selection audit

Audit date: 2026-11-29 (America/Chicago). Repository base: `0960bcc7ac47dc7e28b8be676aaefecac5665507`.

## Original question and primary source

`questions.tsv` ID `tran2017.2`, family **Heuristic alignment**, kind **theoretical**, year 2017:
better objective function for the morphing-based UPS optimizer.

- [Publisher full text](https://www.scitechnol.com/peer-review/a-novel-method-for-multiple-sequence-alignment-using-morphing-techniques-TfBd.php?article_id=7066).
- [Publisher PDF](https://www.scitechnol.com/download.php?download=peer-review-pdfs/a-novel-method-for-multiple-sequence-alignment-using-morphing-techniques-h8f4.pdf).
- DOI from catalogue: https://doi.org/10.4172/jhim.1000107.
- Algorithm 7, printed page 12, is the exact numerical formula studied.
- Page 11 describes the intended region-sensitive scoring behavior. Pages 15–16 discuss objective replacement and contain Algorithm 13.

Algorithm 7 uses a positive-numerator guard. A nonpositive full optimum does **not** force division by zero: the concatenation bound proves every numerator is nonpositive, so the quotient branch is skipped. The formal totalized rational quotient does not substitute for this control-flow fact; `nonpositive_branch_skipped` proves it explicitly.

The source does not define how an existing `-` is handled by `NeedlemanWunsch`. Our model erases padding gaps before each call. We neither infer nor claim a released program uses this convention. The singleton call remains a genuine NW call, including possible realignment, rather than a raw column substitution.

Algorithm 13 initializes `gbest` with `min` but updates when fitness is greater. The model audits the higher-is-better numerical objective and does not silently change the optimizer pseudocode.

## Repository prior-work audit

Checked all locally fetched remote branches, full reachable filenames/history, relevant alignment ledgers, and exact identifier/text matches outside the catalogues. `tran2017`, `Universal Partitioning Search`, and `morphing` had no noncatalogue Markdown/TeX hits before this work. No existing question directory was found. The current work is separate from the contemporaneous `tran2017.1` gap-morphing analysis.

The final remote-tracking snapshot contains 309 origin refs. Rechecking all of them returned zero Markdown/TeX hits for those strings, author-name variants, and the article identifier, and zero reachable `tran2017*` directory-history commits. The parent agent's 76-item alignment PR/issue search export also had zero matching entries. `checks/repository_audit.json` records every ref and commit hash, the search expression, empty result sets, and digests of the ref snapshot and PR/issue export. This includes the historical `research/alignment-heuristics-20261129` and `research/specialized-alignment-20261129` branches, rather than checking only the working tree.

Previously approached questions were excluded, including Corpet convergence, Berger refinement, Gotoh worst cases, probabilistic consistency, DIALIGN calibration and MUSCLE5 stopping.

## Older candidates considered first

- `yamada2006.1`: no earlier repository proof found. The same authors' 2008 paper **Improvement in Speed and Accuracy of Multiple Sequence Alignment Program PRIME**, DOI https://doi.org/10.2197/ipsjtbio.1.2, already implements the requested anchoring and grouping. It reports over 60% less time with at most 2% lower average accuracy. Strict no-loss guarantees remain beyond that empirical result. A generic forward/backward certificate would not be a substantive new contribution; no package made.
- `wheeler2007.1`: later primary work **Aligning protein sequences with predicted secondary structure** (2010), https://www2.cs.arizona.edu/~kece/Research/papers/KKW10.pdf, already adds context-sensitive gap/substitution scoring to Opal. An unqualified claim to introduce those features would be misleading. No new algorithm established here.
- `dialign-tx.1`: exact ILP/branch-and-cut and later consistency algorithms already exist. The natural forest-interaction observation is explicitly described as well known in Kececioglu–Myers (1995), https://gi.cebitec.uni-bielefeld.de/_media/teaching/2013summer/394kececioglu-myers-1995-combinatorial-alg-for-dna-assembly.pdf. No novelty claimed for it.
- `katoh2008.1`, `szabo2010.1` and `lu2008.1`: prior repository screening/checkpoints in MUSCLE5's selection record were inspected; no repeated work undertaken.

## Literature checks and novelty limits

Two search systems were used for the source title, authors, UPS, Universal Partitioning Search, scoring, and gap penalties. Retrieved primary results included the 2017 article and its related conference paper; no retrieved paper analyzed this score-equivalence reversal, the uniform finite-family flattening, or the proposed projected partition deficit.

Needleman–Wunsch optimization, additive score-coordinate shifts, exact forward/backward tables, and ordinary sum-of-pairs regret are background. The claimed contribution is confined to the source objective's exact failure and the stated invariant replacement. This is a bounded literature audit, not proof of publication priority. Authors have not been contacted.
