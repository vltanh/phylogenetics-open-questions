# Source and statement audit

- Wang et al., Section 3, pp. 4–5, specify normalized maximum likelihoods for
  three resolutions, the common pair denominator, the maximum-score merge and
  terminal attachment of three components. Section 5, p. 8, asks for an
  ambiguity mechanism that can output multiple trees. Our interval model uses
  the same scoring rule and a declared deterministic tie order. [Held manuscript](https://maths-people.anu.edu.au/~brent/pd/rpb228.pdf)
- Zhou et al., BIBE 2005, Section 3 and Fig. 5, already keep up to three
  groupings of a selected triple using an empirical ratio threshold. Zhou et
  al., BIOCOMP 2006, Section 2.2 and Fig. 4, use a confidence-dependent
  threshold. They operate on leaf quartet weights with updates after a merge.
  Strimmer and von Haeseler choose randomly among equally scoring assignments
  in sequential insertion and summarize repeated trees by consensus.
  [BIBE](https://maths-people.anu.edu.au/~brent/pd/rpb220.pdf) · [BIOCOMP](https://maths-people.anu.edu.au/~brent/pd/rpb223.pdf) · [Quartet puzzling](https://doi.org/10.1093/oxfordjournals.molbev.a025664)
- An all-state exact-ID pull request search and catalogue relationship search
  found no prior package for this question. The adjacent incremental draft
  caches deterministic likelihood rows along one trace. The new certificate
  reuses variables across uncertain decisions and can distinguish incompatible
  successive merges. [Adjacent package](https://github.com/vltanh/phylogenetics-open-questions/pull/346)
- Lean models the finite score terms by their split indicators and takes the
  set of legal histories and the terminal topology map as arguments. It
  states the normalization geometry, corner bounds, whole-history feasibility,
  terminal-output equivalence and the strict comparison used for the all-tree
  construction. The tree contraction and counting part of the construction
  is in the paper. The six-leaf proof target checks the arithmetic
  incompatibility after the two affine score differences have been recovered.
  The Python checks evaluate those rows and the five-leaf CFN experiment.

Every theorem listed in the Palomar metadata is a draft target with a
`sorry` proof. The portable Challenge supplies definitions, and Solution
includes the same eight theorem statements as the repository Lean file.
Lean and Comparator compilation were deferred.
