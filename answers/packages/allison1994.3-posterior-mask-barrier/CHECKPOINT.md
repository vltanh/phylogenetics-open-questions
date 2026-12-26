# Remaining question and attempted routes

The full `allison1994.3` question remains open in this package. The proved draft
concerns explicit cell masking in one fixed proper three-phase pair-HMM.
It does not cover the one-state instruction probabilities used in Allison and
Wallace's experiments, nor fully connected three-state models with internal gaps.

## One-state bridge route: parked

If paired emissions are forbidden and the two homopolymers have equal length,
equal insertion/deletion weights give a uniform monotone lattice bridge. The
probability of a cell on an antidiagonal is a hypergeometric probability.
A uniform O(n^(-1/2)) bound across a linear number of central antidiagonals would
imply that any mask capturing fixed posterior mass contains Ω(n^(3/2)) cells.
This would rule out near-linear cell retention in that boundary one-state model.

**Not established in this package:** the needed uniform finite anti-concentration
bound, the complete raw-path/fibre counting formalization, and an extension to
strictly positive paired emissions (weighted Delannoy bridges). Gibrat's 2018
band analysis is relevant prior work. No new theorem or machine-verified result
is claimed for this parked route. It was stopped to deliver the exact
finite-state result rather than obscure missing bridges in an abstract statement.

## Long-indel approximation: screened, not claimed

`miklos2004.1` asks for a single-character HMM approximation of long-indel
alignment. Subsequent finite-state indel work already treats that direction,
including Holmes's *A Model of Indel Evolution by Finite-State, Continuous-Time
Machines* (2020), https://pmc.ncbi.nlm.nih.gov/articles/PMC7768254/.
A generic geometric-mixture construction or epsilon closure would not be a
credible new answer. No result is claimed for that question here.

## Next useful mathematical step

Prove the original one-state posterior occupancy bound from actual path counts,
with constants uniform on a nondegenerate range of match/indel parameters.
Then investigate compressed likelihood/sampling algorithms, which are not
constrained by the present explicit-mask lower bound. The provided linear
sampler is an explicit warning against promoting a representation barrier into
a general computational lower bound.
