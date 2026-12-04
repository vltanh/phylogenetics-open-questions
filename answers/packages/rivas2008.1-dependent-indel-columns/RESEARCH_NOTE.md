# Research note for rivas2008.1

## Source match

Rivas and Eddy, *Probabilistic Phylogenetic Inference with Insertions and
Deletions*, Discussion p. 18, propose relaxing column independence because
many indels span several residues. The paragraph identifies
context-dependent rates and residue distributions as examples. Equations
(12) and (15) give the ordered pairwise conditional and joint laws, including
the geometric root-sequence length prior and the extra insertion-slot
factor. Equations (20)–(27) implement single-origin column pruning.
Equations (28)–(29) address ancestral columns absent from all samples.
[Primary paper](https://doi.org/10.1371/journal.pcbi.1000172)

The new law retains the geometric root length for all permitted insertion
origins and persistence parameters. The Markov mask controls consecutive
deletions on each chosen edge. Repetition of an insertion origin controls
runs of inserted residues. The branching law specifies an interleaving
of competing origins. Its independent one-edge restriction agrees
with the source's equations (12) and (15). Its independent deletion-only
restriction agrees with the native local terms before erasure, with a
factor for each run position between or around visible columns.
As in the original work, observing a sampled alignment gives a
deterministic projection of a generator of latent histories and vertex
sequences.

## Repository and literature audit

Exact all-state PR searches for rivas2008.1 and rivas2008.3 and semantic
searches for "gap-extended", "1000172" and "column independence" with Rivas
returned no independent matching PR. The neighbouring rivas2008.2 answer
proves the missing scalar closure factor in equation (29) and classifies
the native pure-insertion normalization issue. We use its scalar check as
a comparison. The present package changes only rivas2008.1.
[Repository PR #256](https://github.com/vltanh/phylogenetics-open-questions/pull/256)

- Hwang and Green, the original authors' reference 83, use flanking residues
  to affect substitution rates. Felsenstein and Churchill put latent
  rate classes in a Markov chain along columns. Those papers do not
  supply insertion-origin runs or dependent deletion occlusion with
  all-gap marginalization. [Hwang–Green](https://doi.org/10.1073/pnas.0404142101) and
  [Felsenstein–Churchill](https://doi.org/10.1093/oxfordjournals.molbev.a025575)
- TKF92 treats whole geometrically distributed fragments as units. Miklós,
  Lunter and Holmes treat genuine long-indel histories. De Maio's GIM
  likewise allows tract events, with its paired CIM inference model
  approximating the cumulative effects. CIM explicitly names the Rivas–Eddy
  independence limitation in its introduction, then develops a model
  for pairwise inference under different assumptions.
  [TKF92](https://doi.org/10.1007/BF00163848),
  [Miklós et al.](https://doi.org/10.1093/molbev/msh043), and
  [De Maio](https://doi.org/10.1093/sysbio/syaa050)
- Ezawa's factorization theorem (Results R6) concerns gapped segments of
  pairwise and multiple alignments under continuous-time history models.
  Westesson et al. compose finite-state branch transducers and
  reconstruct alignment histories from unaligned input sequences.
  These methods address a different generative law and do not give the
  geometric root and edge-mask specializations checked here.
  [Ezawa](https://doi.org/10.1186/s12859-016-1105-7) and
  [Westesson et al.](https://doi.org/10.1371/journal.pone.0034572)
- Mohri's epsilon removal provides the standard weighted automaton
  operation behind the matrix erasure formula.
  [Mohri, CIAA 2000 proceedings](https://research.google/pubs/generic-epsilon-removal-algorithm-for-weighted-automata-2/)

## Scope

The proposal is existential and the construction relaxes site independence
for both types of indel on fixed trees. It gives an exact likelihood and a
certified truncated algorithm. The extra memory needed for independent
edge masks cannot always be removed in an exact finite homogeneous linear
representation. The endpoint model leaves branch subdivision and
continuous-time event histories, fitting from data, a DNAMLe implementation,
and the suggested flanking-residue substitution models open.
