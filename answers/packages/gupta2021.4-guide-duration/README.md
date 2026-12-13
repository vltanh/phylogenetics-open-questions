# When a longer joint alignment run loses to a fixed guide

The [paper](docs/paper.pdf) and [TeX source](docs/paper.tex) give a partial
theoretical answer to `gupta2021.4`. The three published replicates imply an
explicit boundary for the weights at which their reported ranking reverses.
An abstract reversible sampler with the same posterior, guide, initialization
and retained sample length can prefer either run when only the transition
rate changes. The construction uses valid alignments, BAli-Phy 3.5.0's
weighted column decoder and Gupta et al.'s mean of SPFN and SPFP.

Run `python3 checks/verify.py` to replay the exact integer and rational tests.
They verify the emitted-column graph and pair-loss calculations and check
slow and fast risk bounds under all decoder ties for selected finite samples.

The standalone [Lean project](lean) contains seven draft theorem proofs,
with `sorry` in each. Its pair-level model records the common pairs and
one selected cross-row residue pair per block. The `ModalDecoder` premise
models the paper's preceding weighted column calculation. Finite kernel
probabilities and both expected risks are defined in the Lean statements.
Lean compilation and Comparator replay were deferred.

The population ordering of the practical timed BAli-Phy runs remains
an empirical question. See the [source audit](docs/PRIOR_WORK.md) and
[credits](docs/CREDITS.md).
