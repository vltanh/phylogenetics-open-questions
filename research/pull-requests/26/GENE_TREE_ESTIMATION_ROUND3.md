# Gene-tree estimation research round 3

Date: 29 November 2026. Catalogue: [`questions.tsv`](questions.tsv). Continuation of [round 2](GENE_TREE_ESTIMATION_ROUND2.md), with three research agents working in parallel and separate integration/cross-review.

## Results and priorities

| Priority | Question | Established in the research draft | Package |
| --- | --- | --- | --- |
| 1 | `holder2008.1` (2008) | For every fixed rational false-positive penalty `0 < α < 1/2`, minimum posterior expected per-branch loss is NP-hard, with an NP-complete decision version, even for a uniform empirical sample of fully binary trees. At `α ≥ 1/2`, strict support thresholding gives an optimum. Hardness persists for planar positive-split incompatibility graphs of maximum degree six and arbitrarily large fixed girth. The same result covers every fixed rational phylogenetic `γ`-centroid parameter `γ > 1`. | [Consensus threshold](holder2008.1-loss-threshold-dichotomy/) |
| 2 | `roch2021.1` (2021; preprint 2017) | The authors' strict branching condition is not necessary. At weighted branching value exactly `3/2`, an explicit CFN family has maximum-parsimony root accuracy arbitrarily close to one on **every finite complete cutset**. Each family member has strictly positive edge noise uniformly bounded away from zero. | [Critical reconstruction](roch2021.1-critical-fitch-reconstruction/) |
| 3 | `gilks2011.1` (2011) | Standard NJ reductions have sharp input-error amplification at most `2`. For fixed merge histories, uncorrelated equal-variance inputs give coefficient energy at most `3/4`; a covariance cap `ρ` gives the sharp envelope `(3+13ρ)/4`, hence the exact no-inflation threshold `1/13`. An exact stepwise criterion, balanced/comb families, and an executable monitor describe dissipation and persistence. | [NJ error propagation](gilks2011.1-nj-error-propagation/) |

The catalogue marks the consensus and reconstruction questions **claimed**, reflecting draft mathematical answers rather than published or kernel-verified results. The broad Gilks question remains **partial**. All three draft-list entries are **Draft (uncompiled)**.

The initial priority was an old algorithmic question with a broad complexity consequence. The distance track also began with longstanding questions but stopped routes with substantial prior overlap or no proof. The reconstruction track produced a short, stronger-than-expected boundary counterexample; it was extended from a fixed `5/8` accuracy guarantee to an arbitrary-accuracy family before packaging.

## What makes the results substantive

### Consensus: a fixed threshold and actual binary inputs

[Holder, Sukumaran, and Lewis (2008)](https://doi.org/10.1080/10635150802422308) ask how to optimize their loss below the majority threshold. Their `α = 0` hardness discussion is prior work. [Phillips and Warnow (1996)](https://tandy.cs.illinois.edu/asmt-phillips-warnow.pdf) prove asymmetric-median hardness, including binary inputs; their discussion also includes the Nelson-basis shifted-support objective. Those facts, the loss decomposition, and majority compatibility are credited rather than presented as new.

The new construction handles **each fixed positive rational threshold below one-half**, including thresholds arbitrarily close to one-half. Doubled odd subdivisions preserve Independent Set hardness while admitting a regular dominating cycle cover. Candidate clades therefore retain exact support through every refinement. Synchronized cyclic caterpillar refinements make all input trees binary while keeping every extra split below the loss threshold. The construction supplies an explicit polynomial-size sample, not merely a list of proposed split marginals. The planar, degree-six, large-girth strengthening shows that dense conflicts are unnecessary.

[Hamada and Asai (2012), Section 3.4](https://doi.org/10.1089/cmb.2011.0197) identify the absence of an efficient method for phylogenetic `γ`-centroid estimation when `γ > 1`. The parameter conversion `α = 1/(γ+1)` gives the corresponding fixed-parameter hardness result.

**Boundary:** inputs are explicit empirical tree distributions. Realizability as a posterior under one fixed biological likelihood, prior, and sequence alignment is not established. The paper proves the full complexity reduction. Lean proves the actual loss identity, clade encoding, cycle-cover arithmetic, domination/refinement implication, support-gap optimization transfer, path/cleanup certificates, dilution counts, and centroid conversion. The concrete doubled-subdivision graph wrapper, binary-tree construction from child partitions, and complexity-class infrastructure remain paper-level steps. No end-to-end Lean NP-completeness theorem is claimed.

### Reconstruction: the exact boundary, uniformly over cutsets

For integer `a ≥ 4`, use depth-dependent correlations

\[
\theta_n^{(a)}=\frac{3(n+a+1)^2}{(n+a)(4(n+a)+7-a)}.
\]

The weighted branching value is exactly `3/2`; every finite cutset has accuracy at least `1 − 3/(2a)`. The substitution probabilities lie in

\[
\left[\frac{a-3}{2a(3a+7)},\frac18\right].
\]

This refutes necessity of the strict condition posed after Corollary 1.4 of [Roch and Wang (2021)](https://doi.org/10.1214/21-ECP423). The proof handles unequal child messages and nonlevel cutsets through a convex invariant and a reusable nonstationary barrier. Lean models the actual three-outcome CFN channel and Fitch combination, derives the recurrence, and proves both the accuracy and branching claims. Every numbered manuscript result has a matching exported statement.

**Boundary:** the positive lower noise bound depends on the chosen accuracy. The strictly subcritical case, a full necessary-and-sufficient criterion, and the separate i.i.d.-weight question remain open here. The existing constant-weight threshold and Fitch recurrence are credited background.

### NJ: sharp bounds with the selection issue kept explicit

[Gilks, Nye, and Liò (2011)](https://doi.org/10.2202/1544-6115.1574) ask when recursive distance uncertainty accumulates or dissipates. The profile/correction identity is already in [FastTree (2009)](https://doi.org/10.1093/molbev/msp077); Gilks et al. already give structured covariance updates for their GLS method. The draft's proposed contribution is the sharp constants, covariance-cap threshold, and shape/stepwise characterization for standard equal-weight NJ reductions.

The deterministic bound holds for every history, including an adaptively selected one, when the reference uses that **same** history. The statistical bounds require a history fixed independently of the errors. Conditioning on a selected history does not preserve the assumed input covariance law. The paper supplies a six-taxon variance increase from `5/16` to `3/8`, balanced-cluster dissipation, and a `5/12` comb-versus-singleton floor.

**Boundary:** Lean proves the NJ identity, explicit labelled coefficient expansion, norms, quadratic-form bounds, and sharp witness. Distinct unordered-pair indexing for a valid active forest and the finite-moment interpretation are justified in the paper. The full pair-selection algorithm, adaptive statistical inference, topology correctness, other reduction rules, and the source's GLS procedure are not settled.

## Stopped routes and existing work

- The current PR inventory was screened before selecting these questions. Earlier round-2 packages and questions already addressed in other open gene-tree PRs were excluded; no existing package was overwritten.
- `zhang2010.1`: a proposed collapsed-spine caterpillar calculation reproduces [Gascuel and Steel (2014)](https://doi.org/10.1093/sysbio/syu010), Online Appendix 2, proof of Theorem 3(2), pp. 4–5 ([bundled preprint, PDF pp. 47–48](https://arxiv.org/pdf/1309.0926)). This route was stopped as prior overlap, without changing its catalogue status.
- `bordewich2009.1` / `desper2004.1`: an exploratory LP search tested 2,700 random true/candidate-tree pairs, 300 each at 6, 7, 8, 9, 10, 12, 15, 20, and 30 taxa. It found no wrong BNNI local optimum with all true internal lengths at least one. This finite negative search is neither a consistency proof nor an impossibility result. The route was parked; no solution is claimed.
- `haws2011.1`: the TBR/BME route received literature screening only. No construction, computation, or theorem was established.
- `eickmeyer2008-geometry.2`: a margin for one NJ trace cone does not give distance to the boundary of the entire topology-region union. That missing bridge, together with overlap with trace-radius work, led us to park the route.

## Verification and handoff

**Lean compilation was not run.** These are mathematically reviewed and statically audited proof drafts, not kernel-verified formalizations. Comparator, NanoDa, elaborated axiom audits, and external Palomar submission have not been run.

- **Consensus:** exact checks cover 92 graph gadgets, 24 endpoint cases, 1,104 cyclic designs, and 2,401 rational constant choices. Four complete binary posterior samples have 100–370 taxa and 225–963 trees. A separate integration checker constructs literal nested binary trees, checks 544 cyclic cases, and verifies three sample constructions, including a `3/7` candidate-support witness above penalty `2/5` with 287 taxa and 1,624 trees. Another agent reviewed the full reduction and relevant dilution APIs.
- **Reconstruction:** exact probability and barycentric identities, all 27 ordered-vertex slack certificates, fixed and parametric barriers, all 677 cutsets of height at most four for five parameters, and direct edge-flip enumeration on nine small cutsets. The integration agent independently derived the probability recurrence and supplied the arbitrary-accuracy family; the research agent independently checked its algebra.
- **NJ:** independent exact execution on 6,822 active forests, 26,458 pair coefficient forms, 48,921 covariances, and 10,867 reduction transitions through seven taxa. Another agent independently reviewed the algebra, sharpness witness, and scope.
- **Packaging:** exact Challenge/Solution interfaces and shared definitions; no admissions or custom axioms in proof libraries or Solutions; intentional holes only in Challenges; v0.4 metadata-schema validation; pinned dependencies; rendered, visually inspected manuscripts.

| Package | Lean project | Comparator configuration | Targets |
| --- | --- | --- | ---: |
| Consensus | `holder2008.1-loss-threshold-dichotomy/lean` | `palomar/LossThreshold/comparator.json` | 18 |
| Reconstruction | `roch2021.1-critical-fitch-reconstruction/lean` | `palomar/CriticalFitch/comparator.json` | 13 |
| NJ | `gilks2011.1-nj-error-propagation/lean` | `palomar/NJError/comparator.json` | 29 |

Each directory contains its manuscript source/PDF, proof sources, exact checks, pinned Lean/Mathlib manifest, independent Challenge and Solution, comparator configuration, formalization metadata, and submission instructions. The three new packages add **60 targets**, bringing the six packages in the continuing PR to **100 targets**. Use the final immutable PR revision for submission. Mathematical priority, formal compilation, and external review remain distinct next steps.
