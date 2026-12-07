# Partial-alignment seeds for profile-HMM particles

The initialization combines ordinary and annotation-constrained expected path counts at a fixed baseline. It forms normalized seed rows and uses a Bernoulli relative-entropy penalty to bound the change in unannotated log-odds fitness. A candidate with a nonnegative lower certificate can replace the baseline particle while preserving or improving its initial fitness. [Manuscript PDF](docs/paper.pdf) · [TeX source](docs/paper.tex)

The certificate concerns fixed profile coordinates and the initial log-odds objective. Its hypotheses include fixed feasible path support, positive allowed entries and positive mass for each conditioning event. Final alignment quality, the sum-of-pairs objective and convergence of the swarm are outside that scope.

The [rational screening code](checks/certificate.py) operates on cached abstract expected counts and event masses. It encloses logarithms by a finite series with a rigorous remainder and screens each annotation weight from the cached values. The tests compare masked forward and backward counts with exact path enumeration on synthetic alphabets and check examples of accepted and rejected candidates.

    python3 -B checks/verify.py
    python3 -B checks/verify_independent.py
    python3 -B checks/package.py --check

The [Lean proofs](lean/AnnotatedSeeds/Proof.lean) cover the finite variational identity, event divergence, count expansion, the per-observation and summed dataset likelihood bounds and the normalized smoothed-row optimum. The manuscript gives the forward and backward initialization procedure, and its interpretation in the original population optimizer. [Standalone source](submission/source.tar.gz) · [Checksum](submission/SHA256SUMS) · [Comparator](lean/palomar/AnnotatedSeeds/comparator.json)
