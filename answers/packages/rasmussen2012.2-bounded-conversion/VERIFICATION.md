# Verification

The reference checks pure-death formulas, a nested zero-migration product, a one-way jump and the exclusion of a reverse jump by the founder constraint. It checks count lumping against labeled events and validates sampled histories. An independent generator on labeled partitions gives the same multi-epoch acceptance probabilities and terminal counts for coupled and zero-migration schedules. Coarse sampler tolerances retain positive accepted mass.

```sh
python -B checks/verify.py
python -B checks/build_archive.py
sha256sum -c palomar-source.sha256
```

Lean checks the finite model identities and the stochastic-matrix uniformization enclosure. The finite truncation identity is applied to continuous trajectories in the manuscript.

```sh
cd lean
lake build
lake env lean scripts/Audit.lean
lake comparator --config=palomar/BoundedConversion/comparator.json
```
