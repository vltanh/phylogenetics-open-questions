# Source and prior work

- In §10.5.3, p. 251, Warnow asks if QFM returns (T) given (Q(T)) and
  mentions a distinct PAUP* modification. The surrounding paragraph
  describes taking the dominant quartet on every four taxa. The input here
  contains the true quartet on each four-set, and the conclusion is
  equality of unrooted binary topologies. [Book chapter](https://doi.org/10.1017/9781316882313.012)
- Reaz, Bayzid and Rahman specify the input and the recursive split/merge
  steps on pp. 8–9, the (s-v) score on p. 10, initialization and gain
  updates on p. 11, and eligibility, tie-breaking and zero-improvement
  termination on p. 12 and supplement Table S4. Normalizing recursive
  copies to counts preserves the stated score. [QFM paper](https://doi.org/10.1371/journal.pone.0104008)
- Davidson et al., Theorem 2, and Mahbub et al., §2.1, Theorem 1, require
  compatibility-tree recovery as an assumption on the chosen
  amalgamation algorithm. Those results establish statistical consistency
  for pipelines under stated models and the recovery assumption.
  [Davidson et al.](https://pmc.ncbi.nlm.nih.gov/articles/PMC4603753/),
  [Mahbub et al.](https://doi.org/10.1093/bioinformatics/btab428)
- Mim et al., §2 and Supplement §§2–4, introduce QFM-F and QFM-FI, and
  republish the C++ they obtained from Reaz et al. The C++ rollback loop
  chooses the last occurrence of the maximum gain and can keep a zero-gain
  prefix. The 2014 worked example and Table S4 specify no strict
  improvement as termination from the current starting cut. The result here
  follows the published procedure. [Mim et al.](https://doi.org/10.1093/bioinformatics/btad332),
  [Pinned C++ source](https://github.com/sharmin-mim/qfm_java/blob/990507a4a6c82d49faff2922b6a753b10f98adba/qfm_reaz_et_al/QFMstr.cpp#L699-L728)
- Catalogue records, package notes, Git history and 1,425 GitHub PR titles
  and bodies across all states were screened on 3 December 2026.
  PR #258 archived 33,000 sampled top-level and 36,000 sampled recursive
  runs on exact inputs and reported no observed incorrect cut. It also
  reported that nonedges can be single-transfer local maxima. Its
  simulator used the earliest strictly improving rollback tie.
  The bound in this package follows from exhaustive state-space checks,
  including all ties and arbitrary feasible initial cuts above four leaves.
  [PR #258](https://github.com/vltanh/phylogenetics-open-questions/pull/258),
  [earlier checkpoint](../../king2003.2-bounded-distance-reconstruction/docs/RESEARCH_CHECKPOINT.md)

The search did not locate a published result settling unrestricted
properness of the original QFM algorithm. The result here leaves the
unrestricted problem and the behavior of QFM variants open.
