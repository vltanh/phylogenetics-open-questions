# Sources, prior-work check, and exact application boundary

Checked 29 November 2026.

## Original question

[Wascher and Kubatko, Systematic Biology 70 (2021), 33–48](https://doi.org/10.1093/sysbio/syaa039), catalogue `wascher2021.1`, asks for multilocus consistency of integrated species-tree maximum likelihood. The abstract explicitly distinguishes independent-site likelihood consistency from the difficult multilocus extension. Catalogue `.4` asks for likelihood error-rate bounds. The catalogue has not been edited by this package.

The publisher abstract distinguishes four-taxon JC69 likelihood consistency for coalescent independent sites from the multilocus extension. Wascher's public 2020 dissertation gives a detailed account of the same likelihood framework. Section 3.2.1 places the conditional product of site-pattern probabilities inside the integral over a shared genealogy. Section 3.3.1 assumes independently drawn locus probability vectors and conditional multinomial counts at each locus. The count-vector likelihood differs from the corresponding ordered-alignment law by a data-dependent multinomial coefficient. Section 3.3.2 treats independent sites for the likelihood consistency result. The present proof gives topology consistency for the stated clocked and invariant-separated models. Universal nonclocked identifiability and numerical parameter convergence remain outside its scope. [Wascher dissertation, Chapter 3](https://etd.ohiolink.edu/acprod/odb_etd/ws/send_file/send?accession=osu1596119827461852&disposition=inline)

## Model-specific primary theorems checked in full

[Allman, Long and Rhodes, Species Tree Inference from Genomic Sequences Using the Log-Det Distance](https://doi.org/10.1137/18M1194134), SIAM J. Applied Algebra and Geometry 3 (2019), 107–127. The final [author-hosted primary PDF](https://jarhodesuaf.github.io/papers/LogDetCoal.pdf) was checked.

- **Sections 2.1–2.3:** the precise ultrametric mixture model permits variable population functions and class-specific clock rates. Population functions are positive and bounded above, their reciprocals locally integrable, and the same population process is used across mixture classes. Finite nonnegative class weights sum to one; GTR stationary vectors are positive; positive locally integrable rate multipliers are shared by contemporaneous populations. At least one positive-weight class has a nonzero rate matrix.
- **Lemma 4.1 and Theorem 1 proof:** for every strict true rooted triple `ab|c`, `det F_ab > det F_ac = det F_bc > 0`. This is strict throughout the admitted model, not merely generic. The paper credits this theorem and transfers its conclusion using a new explicit determinant-of-two-event-matrices bound.
- **Section 2.3:** shared-gene-tree loci and their first-site marginals are discussed; locus lengths must be independent of the latent genealogy. This agrees with the present integral model.

For a wrong cherry `ac|b`, the universal exchangeability equation is `F_ab(Q)=F_cb(Q)`. Keeping this ordering avoids assuming an unproved transpose symmetry for the candidate. At the truth `det F_cb=det F_bc` by transposition. The model-specific inequalities and rooted-triple characterization are published background; the quantitative separation and integrated-likelihood conclusion are proved here.

[Allman, Long and Rhodes, Phylogenomic Models from Tree Symmetries](https://doi.org/10.1137/23M1558872), SIAM J. Applied Algebra and Geometry 8 (2024), 114–137. The publisher PDF was retrieved from the [NSF public access repository](https://par.nsf.gov/servlets/purl/10516816) and read locally.

- **Definition 2.1 and Section 2:** the UE model is defined by marginal cherry-exchange symmetries. Its rooted-topology pieces are closed intersections of linear spaces with the probability simplex. The CK MSC model and stated mixture extensions lie inside UE.
- **Theorems 3.1–3.2:** generic rooted identifiability for UE and analytic submodels with full-dimensional connected parameter domains whose closures contain the noncoalescent JC distributions. The proof expressly excludes membership in *every* wrong UE topology class, a stronger usable fact than a bare generic-injectivity assertion.
- **Theorems 3.3–3.4:** on a displayed quartet, rank is at most `κ(κ+1)/2` for **every candidate parameter**. Incorrect quartet flattenings have rank `κ²` for generic true parameters. This universal/generic distinction is essential. The full determinant vanishes for all candidate parameters and their limits but not at the generic truth.
- **Theorem 3.5:** SVDQuartets consistency is existing work. This package does not claim it as new.

The direct common-rate JC special case additionally expands the actual four-state transition kernel and integrates its pair equality probability against an exponential coalescent wait. Its strictly positive event margin is proved for all `c>0` and `s<t`. The standard pair-marginal sampling property of the MSC is explicitly cited from Section 2; it is not asserted by a custom Lean axiom.

The theorem's analytic hypotheses and genericity are external published inputs, not assumptions hidden inside a purported formal definition of the MSC. The Lean contribution begins with finite probability kernels, arbitrary probability measures on the latent space, and explicit candidate-invariant witnesses; it proves the integration, separation, and likelihood-transfer steps.

## Earlier likelihood and statistical tools

[Xu and Yang (2016), Challenges in Species Tree Estimation Under the Multispecies Coalescent Model](https://doi.org/10.1534/genetics.116.190173), already argue for full-likelihood consistency from identifiability. This package supplies a quantitative noncompact argument, not a claim to originate the expectation that full integrated likelihood is consistent.

[Chernoff (1952)](https://doi.org/10.1214/aoms/1177729330) is credited for the classical square-root/likelihood-ratio testing method, and [Csiszár (1998)](https://doi.org/10.1109/18.720546) for the method-of-types framework. The finite code bound and elementary probability inequalities are explicitly proved in the draft rather than imported as an unverified theorem.

## Existing repository work

PR [#13](https://github.com/vltanh/phylogenetics-open-questions/pull/13), `ILS_RESEARCH.md`, previously parked the multilocus-likelihood route because closure separation and the latent-integral bridge were missing. The present package addresses these two gaps: invariant zero sets are used quantitatively, and whole-locus marginalization is performed inside the actual integral. No existing draft directory for `wascher2021.1` was found on `main` at the start, and a repository PR search for that identifier returned no package.

PR [#8](https://github.com/vltanh/phylogenetics-open-questions/pull/8) covers different site-based questions (quartet sampling, nonreversible log-det, and score obstructions). It is not reused here.

## Stopped routes and remaining work

- Merely invoking Wald on a bounded parameter box would prove less, and would leave the closure issue unresolved. The finite type argument needs no box.
- Optimizing per-site likelihood instead of the integrated locus likelihood would change the original target. The proof retains the full locus law.
- Generic identifiability without universal invariant equations does not prove separation from a wrong model's closure. The application uses the exact stronger published inputs above.
- The strict clocked JC problem and the stated 2019 clocked mixture model are covered at every admissible parameter. Nonclocked rooted models outside the applicable symmetry class, exceptional points outside that model, unbounded independent nuisance dimension, dependent loci, and ascertainment remain outside the result. Growing locus lengths are supported only under the displayed type-count budget.
- No exhaustive novelty review, original-author endorsement, human peer review, or claim of settlement of the unrestricted question is made.
