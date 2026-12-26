# Selection and prior-work audit

Date: 2026-11-29. Initial repository snapshot: `0960bcc7ac47dc7e28b8be676aaefecac5665507`.

The requested family, **Parsimony, support, rooting and scalable inference**, contains 107 theoretical rows in that snapshot. The parent audit screened 309 fetched refs and 286 PR records. Catalogue draft columns alone were insufficient: existing open PRs contain work not yet recorded on main.

## Exclusions before research

The initial assigned candidate `fischer2009.1` was excluded immediately after finding [PR #142](https://github.com/vltanh/phylogenetics-open-questions/pull/142), which already addresses long-pendant-edge influences. No extension of that previously attempted question is included here. Bounded-degree parsimony refinement (`dcm2.2`, `wu2008.2`) and Tuffley-Steel maximizers were also already covered in other PRs.

For the chosen `shimodaira2002.1`, no prior question directory or direct attempt was found in:

- The main tree and draft catalogue.
- `git log --all --name-only --format= -- '*shimodaira2002*'`.
- `git grep 'shimodaira2002.1'` over all fetched remote refs, restricted to manuscript, README and Lean files.
- The titles and full bodies of the initial 286-PR inventory.

These are snapshot searches, not a claim about unseen or future branches.

## Original source and targeted searches

The full original paper was read at the author's institutional site:

- H. Shimodaira, *An Approximately Unbiased Test of Phylogenetic Tree Selection*, Systematic Biology 51(3):492-508, 2002. DOI [10.1080/10635150290069913](https://doi.org/10.1080/10635150290069913).
- [Author-hosted PDF](https://stat.sys.i.kyoto-u.ac.jp/titech/pub/Shimodaira%20Syst%20Biol%202002.pdf). Appendix remark 6, p.507, poses cost-constrained scale choice, notes a numerical K=2 optimum and the need for at least three scales to detect breakdown. The two-term probability model and local covariance objective occur in the paper's algorithm and appendix.

Targeted primary-source searches included `multiscale bootstrap optimal design`, `multiscale bootstrap allocation`, `Choice of scale parameters Shimodaira`, `c-optimal design prior information`, `Elfving fixed initial design`, and `c-optimal augmentation support`. Routine and stronger-coverage web searches were both used.

### Established literature that this package credits

1. G. Elfving (1952), *Optimum Allocation in Linear Regression Theory*, Annals of Mathematical Statistics 23(2):255-262, DOI [10.1214/aoms/1177729442](https://doi.org/10.1214/aoms/1177729442). The publisher's abstract itself describes two-source allocation for one linear combination of two parameters and discusses different observation costs. The general two-parameter design idea is therefore emphatically not new.
2. R. Harman and T. Jurík (2008), *Computing c-optimal experimental designs using the simplex method of linear programming*, Computational Statistics & Data Analysis 53(2):247-254, DOI [10.1016/j.csda.2008.06.023](https://doi.org/10.1016/j.csda.2008.06.023). Publisher metadata and abstract identify finite-domain c-optimality as a linear-programming problem. An initially transcribed DOI was corrected against the publisher before packaging.
3. R. Harman and L. Filová, [OptimalDesign 1.0.3 primary manual](https://cran.r-project.org/web/packages/OptimalDesign/OptimalDesign.pdf). Its package overview documents general cost constraints and lower bounds on replication numbers, explicitly described as protected runs. The present package does not claim to introduce those capabilities.
4. Shimodaira's later multistep/multiscale and selective-inference work was screened to distinguish improvements to inferential accuracy from the present fixed-pilot allocation calculation. No general claim that later AU inference remains unresolved is made.

The exact finite local optimization is an application of established optimal-design theory. The literature already supplies the general answer to that optimization principle. The package makes the AU application concrete, gives a self-contained finite proof and certificate, an explicit pair solver and an integral-budget conversion. No direct earlier AU implementation of precisely this protected-baseline specialization was located. This bounded search cannot establish publication priority.

## Strengthening and stopped directions

The first proposed scope would have merely certified a supplied optimum. This was strengthened to an unconditional Lean-draft theorem by adding compact-simplex existence, the explicit derivative, a feasible one-sided perturbation proof of the KKT inequalities and constructive support compression. The result allows arbitrary finite grids, arbitrary real rank-one vectors and any positive-definite protected baseline.

The integral-budget step was added because nonintegral replicate counts alone are not operational. The script uses a shrink/ceil construction, reports the exact certificate and keeps all protected observations. It handles small budgets separately and does not claim that the exact integer optimum has support two.

No attempt was made to infer scaling-law correctness from the optimization. That would require a specified class of model errors or an inferential guarantee; positive diagnostic counts alone do not supply one. Likewise, the normal-CDF adapter is numerical and has no rigorous interval error bound. These limitations are visible in the paper, program output, README and metadata.

## Status decision

**Partial** for the original catalogue question. The stated finite local information problem has a complete mathematical solution and usable program. The original choice of statistically admissible scale ranges and diagnostic effort is not settled. This is an application and verification draft, not a claimed new general optimal-design theorem.

The 16-target Lean source is reviewed but uncompiled. No kernel verification, runtime axiom audit, Comparator, NanoDa or external Palomar submission is claimed. Source-author endorsement and independent human review have not been obtained.
