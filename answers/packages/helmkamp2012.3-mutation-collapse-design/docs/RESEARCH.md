# Selection and primary-source audit

Audit date: November 29, 2026 (user time zone). Repository starting main commit: `0960bcc7ac47dc7e28b8be676aaefecac5665507`.

## Exclusions and selected row

- `glass.1` already has `glass.1-finite-sampling-design` on `research/ils-other-questions-20261129`, commit `11430681`, PR [#47](https://github.com/vltanh/phylogenetics-open-questions/pull/47). It evaluates finite allele/locus designs for known coalescence times and was excluded.
- `helmkamp2012.1` already has `helmkamp2012.1-scalable-imac` on `research/ils-independent-locus-20261129`, commit `608a65c5`, PR [#36](https://github.com/vltanh/phylogenetics-open-questions/pull/36). It was excluded.
- `helmkamp2012.3` asks for mathematical analysis of mutation effects. All remote branch top-level directories, full all-ref commit subjects for GLASS/Helmkamp/iMAC, all-ref text matches for this ID outside catalogues/binaries, and all-state PR searches were screened. No earlier package or matching PR for `.3` was found. The catalogue row was open with no draft path.

The neighboring packages' research ledgers and papers distinguish known-coalescence sampling and bias correction from the present finite sequence event. No shared catalogue file is edited.

## What literature already establishes

1. **Helmkamp, Jewett, Rosenberg (2012)**, [primary full text](https://pmc.ncbi.nlm.nih.gov/articles/PMC3400268/), [DOI](https://doi.org/10.1089/cmb.2012.0042). The discussion explicitly observes zero-time sensitivity of GLASS/iGLASS and requests mathematical study of mutation. The qualitative zero-event mechanism is not new here.
2. **DeGiorgio, Rosenberg (2016)**, [primary full text](https://pmc.ncbi.nlm.nih.gov/articles/PMC4947426/), [author PDF](https://rosenberglab.stanford.edu/papers/DeGiorgioRosenberg2016-TPB.pdf), Section 5.2. Simulations show increasing unresolved-tree frequency with more finite-length loci, explained by inferred zero branches. Again, qualitative collapse is credited.
3. **Dasarathy, Nowak, Roch (2015)**, [author PDF](https://nowak.ece.wisc.edu/phylo.pdf), [DOI](https://doi.org/10.1109/TCBB.2014.2361685). Provides a full data-requirement analysis and METAL. We do not claim the first mathematical treatment of mutation or the first consistent sequence-based distance procedure.
4. **Aliatimis, Yoshida, Boyacı, Grant (2026)**, [primary full text](https://pmc.ncbi.nlm.nih.gov/articles/PMC13625400/), [DOI](https://doi.org/10.1186/s12859-026-06495-z), [preprint](https://arxiv.org/abs/2506.16425). Exact covariance decomposition concerns related distance estimators. It is distinguished from the present all-match risk and integer site-budget optimization.
5. **Federgruen, Groenevelt (1986)**, [author-hosted primary paper](https://business.columbia.edu/sites/default/files-efs/pubfiles/4071/federgruen_greedy_procedure.pdf), [DOI](https://doi.org/10.1287/opre.34.6.909). The separable concave marginal-allocation theorem is classical. Our proof is a direct special-case exchange proof; generic greedy optimality is not an originality claim.

## Search scope and candidate contribution

Queries included Helmkamp/iSTEAC mutation and inconsistency; GLASS zero coalescence and fixed sequence length; species-tree minimum Hamming distance; GLASS large deviations, sequence length, and locus thresholds; exact resource-allocation greedy conditions. Two search engines and primary manuscripts were used. Generic searches for the word GLASS alone were discarded when they returned unrelated materials science.

The proposed contribution is the explicit integrated finite law, its positive recurrence and inverse-length bounds, and its use to derive an exact, certificate-producing site-allocation algorithm for heterogeneous independent loci. These components form a bounded partial answer, not a claim of comprehensive novelty. A specialist may locate overlapping event-level calculations; no exhaustive publication-priority certification is made.

## Strengthening and parked work

The initial fixed-length collapse observation was already answered in literature. We therefore strengthened the target to arbitrary positive lengths, finite heterogeneous designs, all finite budgets, and global optimum allocation. A full large-deviation minimum-distance curve was parked because it would expand the formal scope substantially. All claims in the manuscript are finite and explicitly modeled.
