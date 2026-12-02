# Partial-alignment seeds for profile-HMM particles

[PDF](docs/paper.pdf) · [TeX](docs/paper.tex) · [Standalone Palomar source](submission/source.tar.gz)

The initialization mixes ordinary and annotation-constrained posterior path counts from a single baseline model. It forms normalized positive seed rows and bounds the change in unannotated log-odds fitness. A seed with a nonnegative certificate can replace a baseline particle without decreasing the best initial fitness. The candidate can be screened using the cached counts, with a Bernoulli relative-entropy penalty measuring the effect of the annotation.

The certificate concerns fixed profile coordinates and the log-odds objective. The package has no comparative guarantee for final alignments, the separate sum-of-pairs objective, or swarm convergence. The paper includes a hard-anchor counterexample.

Run `python checks/verify.py` for 640 finite HMM certificate comparisons. Path counts use exact rational arithmetic. The check evaluates logarithms at 80-digit precision. It accepts 226 candidate seeds and declines 94 on the fixed test data. Five draft Lean proofs remain unfinished. Lean compilation and Comparator were deferred. [Credits and proof scope](docs/CREDITS.md)
