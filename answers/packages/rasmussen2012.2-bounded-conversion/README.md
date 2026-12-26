# Founder-conditioned lineage migration in DLCoal

This draft answers [rasmussen2012.2](../../../questions/rasmussen2012.2.json) for a neutral focal site on a dated locus tree. It lets ancestral lineages switch between contemporaneous locus copies in the same species. Conditioning on all scheduled daughter-founder constraints defines a normalized law and recovers standard DLCoal at zero conversion. The published SimPhy approach models conversion fixed across a recipient locus. This draft implements the original suggestion to let individual lineages move.

The Python 3.10+ reference evaluates founder acceptance probabilities and samples ordered labeled histories. For example, save this abstract two-locus schedule as `model.json`:

```json
{"initial":[2,0],"epochs":[
  {"duration":"3/4","species":["X","X"],"coalescence_per_pair":["1","0"],
   "migration":[["0","1/2"],["0","0"]],"destination":[0,0],
   "founder_limits":[1,null]}],
 "terminal_total":2}
```

Run `python -B code/run.py model.json --sample --seed 7`. The command gives a rational enclosure of the probability of all founder constraints and of any requested final total. Here acceptance is about 0.77687 and the conditional probability of two distinct ancestors at the boundary is one half. The sample lists the counts of virtual events and the genuine event slots with lineage identities and locus indices. The continuous times can be filled from uniform order statistics in each epoch. The `--tolerance` flag bounds the width of the unconditional intervals and the sampler's total variation error. The terminal conditional interval divides a numerator enclosure by a positive acceptance enclosure, so it can be wider when acceptance is rare.

Supply epochs from the youngest to the oldest. `destination` maps each locus index to its older index after founder tests and `null` gives no bound on that locus. Use bound one for marked daughter founders. Before the final boundary gene branches may occupy multiple loci. The model assumes that after all scheduled events a single older locus can finish with ordinary coalescence.

Lean checks finite count sums, the independent-region product identity, the conditioned row, the rational uniformization enclosure and the finite truncation identity. The continuous paths and zero-migration identification of entire DLCoal genealogies appear in the manuscript. [Manuscript](docs/paper.pdf) · [Research context](RESEARCH_NOTE.md) · [Verification](VERIFICATION.md) · [Source archive](palomar-source.zip) · [Checksum](palomar-source.sha256)
