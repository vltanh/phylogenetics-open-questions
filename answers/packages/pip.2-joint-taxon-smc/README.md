# Sequential Monte Carlo for a Poisson indel tree and alignment

The draft answers [pip.2](../../../questions/pip.2.json), the proposal in
Bouchard-Côté and Jordan to approximate the joint PIP posterior by sequential
Monte Carlo. Each particle carries a tree and an ordered alignment for the
current taxa. Attaching a taxon updates both. An exact length-indexed
sum–product traceback draws the new row conditional on the proposed edge and
lengths. The incremental weight restores the desired joint posterior,
including the tree prior and the Poisson alignment-length factor.

[Manuscript (PDF)](docs/paper.pdf) · [TeX](docs/paper.tex) · [Lean draft](lean/JointPipSMC/Main.lean)

The method allows fixed PIP parameters or a shared sampled parameter prior.
It uses positive-length unrooted binary trees and evaluable full-support tree
priors. The proof is for each fixed dataset as the number of particles
increases. It leaves the finite-particle cost and performance comparison
with MCMC open.

## Prior work

- Bouchard-Côté and Jordan give the PIP likelihood in Section 3 and propose
  an SMC posterior approximation on p. 1164. Their reference 58 and the
  later Wang et al. combinatorial method use aligned-data likelihoods in
  their phylogenetic applications. [PIP](https://doi.org/10.1073/pnas.1220450110) ·
  [PosetSMC](https://doi.org/10.1093/sysbio/syr131) ·
  [Combinatorial SMC](https://doi.org/10.1080/01621459.2015.1054487)
- Dinh, Darling and Matsen use the same tree coordinate change when adding
  a taxon to a posterior conditional on an alignment. Hajiaghayi et al.
  show unaligned-data SMC tree experiments for an augmented string model
  with nonzero secondary-structure motif rates and a separate PIP
  grouped-independence Metropolis–Hastings parameter experiment, in Section
  3.1 and Figure 1. [Online phylogenetic SMC](https://doi.org/10.1093/sysbio/syx087) ·
  [Time-integrated path sampling](https://proceedings.mlr.press/v32/hajiaghayi14.html)
- The length-indexed PIP dynamic program has a precedent in Maiolo et al.,
  equations (6)–(8). ProPIP adds temperature-controlled stochastic
  backtracking, described in its Implementation section. Both use a
  supplied or estimated guide tree for the alignment passes. The draft
  uses the extension normalizer to weight stochastic updates of both
  latent variables. [Progressive PIP](https://doi.org/10.1186/s12859-018-2357-1) ·
  [ProPIP](https://doi.org/10.1186/s12859-021-04442-8)

## Checks and formalization

Run the exact arithmetic checks with Python 3.9 or later.

    python checks/verify.py

The check uses a binary symmetric PIP fixture with rational edge survival
probabilities. It verifies 78 column-intensity restriction identities and
3,003 joint weighted-flow entries across three quartet attachments. It
compares every traceback probability with independent exhaustive alignment
enumeration, including empty and repeated-symbol rows. The exponential
factor common to all alignments of a given tree cancels in each check.
The script uses a finite attachment fixture. Continuous tree transport
and the particle limit are proved in the manuscript.

Lean has seven unfinished proofs. Its scope is the exact combinatorial
extension, traceback, edge split and pointwise weight identities. The
marked-process projection argument, measurable change of variables, and
particle law of large numbers are manuscript-level. Lean and Comparator
compilation were deferred. The [submission directory](submission/) pins
the standalone Palomar source package.

Bouchard-Côté and Jordan introduced the model and posed the question.
The-Anh Vu-Le directed the research. ChatGPT developed the construction
and drafted the manuscript, checks and Lean statements. The coordinating
agent read the manuscript proof.
