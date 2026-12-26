# Research note for eddy2008.11

Eddy, p. 2, defines H and R as normalized sequence laws and compares
them by a total likelihood ratio after summing over alignment paths.
Discussion p. 13 explains that training queries may represent only a
narrow clade, and that a useful H should extrapolate toward more distant
homologs. It highlights branch-specific rate variation as a limitation
of models tested by the authors. The motivating comparison is about
prediction under H rather than recalibrating the null.
[Eddy 2008](https://doi.org/10.1371/journal.pcbi.1000069)

## Primary predecessors and scope match

- Rehmsmeier and Vingron (2001) insert the candidate sequence into the
  phylogeny and compare its likelihood against profile and other
  database-search methods. Their SCOP study measures sensitivity at
  low false-positive counts. Qian and Goldstein (2003), “Homology
  Detection Performance,” train node-specific tree HMMs and evaluate
  distant homologs. Both precede the question and give empirical
  evidence that phylogeny can improve recognition.
  [Rehmsmeier–Vingron](https://doi.org/10.1002/prot.1156) ·
  [Qian–Goldstein](https://doi.org/10.1002/prot.10373)
- Kolaczkowski and Thornton (2008), Materials and Methods, define
  a branch-length mixture for likelihood phylogeny inference under
  heterotachy. Its rate classes and topology objective are distinct
  from the branch-wide assignment with equal tested site marginals here.
  [Kolaczkowski–Thornton](https://doi.org/10.1093/molbev/msn042)
- Rivas and Eddy (2015), Figs. 7–10 and Discussion, evaluate an
  explicit time-dependent alignment family, including long-branch
  and score-optimal parametrizations. The tests concern alignment
  accuracy and local homologous region detection. They suggest
  using score-optimal evolutionary profiles for iterative database
  search, and do not report the shared-branch-regime versus matched
  marginal search experiment.
  [Rivas–Eddy e2msa](https://doi.org/10.1186/s12859-015-0832-5)

The all-state exact ID search and the semantic expressions
“heterotachy” with “remote homology” and “Eddy2008” with “remote
homology” returned no direct result. PR #1369 studies weak-information
limits of homogeneous local scores under the null. PR #1410 studies
structured null calibration. Here the source issue is H itself, and
the baseline is constrained to match every site marginal of H.
[Weak-information null laws #1369](https://github.com/vltanh/phylogenetics-open-questions/pull/1369) ·
[Structured null #1410](https://github.com/vltanh/phylogenetics-open-questions/pull/1410)

The result is a partial answer for a precisely specified predictive
family and a synthetic search experiment. The exponent converse
applies to every rule seeing only each window's total matches, even
if trained with independent closer data. The analysis permits exact
full-model likelihood scoring and a normalized finite profile mixture.
Unknown site partitions, an empirical protein benchmark, and
alignment-path uncertainty lie outside the demonstrated gap.
