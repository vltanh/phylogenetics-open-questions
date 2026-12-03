# Source and prior work

- Kim and Sinha (2007), §§2.1–2.5, Eq. (2) and Fig. 1C;
  §3.3 p. 294 and §6 p. 296. SEARCH keeps anchor pairs
  aligned, processes inter-anchor regions, chooses a
  leaf and a block-hole, and slides that hole without
  crossing the adjacent hole or region boundary. It
  uses the maximum-likelihood IEH to score each neighbor
  and fits parameters separately. The branch HMM works
  on a trimmed parent word and Eq. (2) gives event
  lengths using column endpoints. The common scope in
  the new method has equal lengths under both readings.
  The trimmed scope treats paired gaps as silent on
  that branch. Maximal runs and explicit legal deletion
  subdivisions are supported as separate event choices.
  [Indelign](https://doi.org/10.1093/bioinformatics/btl578)
- Kim and Sinha (2010), Methods, “Modification of
  Indelign,” p. 11 of the PDF. The follow-up heuristically
  cuts sets of too many conditionally dependent blocks
  to accelerate annotation. The new operation in this
  package concerns the SEARCH neighborhood while keeping
  a precise annotation objective.
  [Indelign follow-up](https://doi.org/10.1186/1471-2105-11-54)
- Bradley and Holmes (2007), introduction and section on
  Indelign. They give the transducer interpretation and
  describe how Indelign's constraints simplify history
  search. Westesson et al. (2012), Methods, align under
  phylogenetic transducers and use envelopes from guide
  alignments to retain alternative histories.
  [Transducers](https://doi.org/10.1093/bioinformatics/btm402)
  [Statistical reconstruction](https://doi.org/10.1371/journal.pone.0034572)
- Paten et al. (2008), Methods and Results on effects
  of relaxing the guide alignment. Ortheus searches
  alternative histories around an initial alignment using
  stochastic graph-based dynamic programming under its
  own probabilistic model. Bray and Pachter (2004),
  Methods and Fig. 1, infer ancestral sequences for the
  input profiles and align those representatives. Löytynoja,
  Vilella and Goldman (2012), Methods, use related
  sequence graphs and a phylogeny-aware scoring model
  to extend or merge alignments.
  [Ortheus](https://doi.org/10.1101/gr.076521.108)
  [MAVID](https://doi.org/10.1101/gr.1960404)
  [PAGAN](https://doi.org/10.1093/bioinformatics/bts198)
- Kececioglu and Starrett (2004) give exact profile
  alignment methods for the sum-of-pairs objective.
  The new recurrence uses the Indelign widgets and
  joint tree occupancy, with substitution likelihood
  from stationary pruning. It certifies the exact
  conditional optimum for its stated profile class
  and event conventions.
  [Aligning alignments exactly](https://doi.org/10.1145/974614.974626)

All-state PR and repository queries covered the exact
ID, Indelign SEARCH, nonlocal realignment, fixed profiles
and branch-widget profile scoring. The
`wang2005-alignment.1` package concerns coordinated row
move barriers for a metric sum-of-pairs problem. The
`kim2007.4` work sums multiple physical events on a
fixed alignment. This question concerns changing the
alignment under the source-style discrete annotation
objective.
