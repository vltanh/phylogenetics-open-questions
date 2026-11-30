# Literature and repository audit

Audit date: **2026-11-29** (user timezone). Base `main`: `0960bcc7ac47dc7e28b8be676aaefecac5665507`.

## Repository scope

The root session audited all 286 PR titles/bodies, all 308 remote-ref top-level trees and `git log --all -- jayaswal2005.4*`. No prior attempt on this exact question was found. The root saved its full session audit outside this question directory; the relevant counts and base are recorded here. Exact-id GitHub PR search also returned no hit.

Initially screened `waddell2009.7`; rejected because Arnold–Stadler (2010), *Polynomial algorithms for the Maximal Pairing Problem*, doi:10.1186/1748-7188-5-25, already solves the weighted edge-disjoint pairing problem. This screening had also been recorded in existing PR #130. `waddell2009.8`, `cavender1978.5`, and `veraruiz2014.1` were excluded because PRs #130, #131 and #129 already address them.

## Primary sources examined

1. Jayaswal, Jermiin, Robinson (2005), doi:10.1177/117693430500100005. Full text: https://pmc.ncbi.nlm.nih.gov/articles/PMC2658871/ . Section 2 supplies compatible joint edge matrices, Section 5 uses symmetry pseudo-observations, Section 8 poses the question. The paper explicitly does not treat its pseudo-p-values as genuine p-values.
2. Zou, Susko, Field, Roger (2011), doi:10.1093/sysbio/syr034. https://academic.oup.com/sysbio/article/60/6/872/1673728 . Their hidden-state relabelling obstruction is prior work, not a discovery of this draft. Full-text publisher excerpt and its reproduced paper preview were inspected.
3. Zou, Susko, Field, Roger (2012), doi:10.1093/sysbio/sys046. https://pmc.ncbi.nlm.nih.gov/articles/PMC3888140/ and author PDF https://www.mathstat.dal.ca/~tsusko/doc/Syst-Biol-2012-Zou-927-40.pdf . Pages 930–931 describe iterative node permutation updates with costs precomputed in both directions and separate vertex roots. Our solver optimizes those supplied finite tables exactly; it does not improve the per-edge continuous fitting step itself.
4. Sankoff (1975), *Minimal mutation trees of sequences*, doi:10.1137/0128004. Classical tree dynamic programming is credited. More general edge-dependent costs are standard; no generic min-sum novelty is claimed.
5. Kaehler (2017), doi:10.1016/j.jtbi.2017.03.007. Full author preprint: https://arxiv.org/pdf/1610.05057 . Definitions 3.3–3.4 and Theorem 3.1 use reconstructibility from rows, sympathetic matrices and paths to observed leaves for true-label identifiability under strand symmetry. Our finite orbit optimization neither replaces nor contradicts that theorem.

## Searches and decision

Searches included exact question IDs and phrases, “Barry Hartigan permutations dynamic programming”, “Jayaswal symmetry label switching”, “Zou Susko permutations global 2012”, and the full titles of the above papers. Both search systems were used, with primary sources checked directly. No located source contains the displayed strictly positive four-state quartet family or its uniform unbounded coordinate-descent ratio. This is a limited negative search result, not a guarantee of historical priority.

Proceed with a **Partial** answer: a complete finite optimization method and a direct obstruction for a real joint-matrix diagnostic. Leave sampling calibration, power, estimation effects and biological-label identifiability explicit. The general nonidentifiability issue and generic optimization principle are credited as literature-resolved components.
