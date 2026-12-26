# Probabilistic consistency for local motifs with uncertain placements

This draft addresses [probcons.8](../../../questions/probcons.8.json) for a separately supplied reference panel. Each target word independently supplies a posterior over reference motif labels and possible starts. The prior-normalized product of these posteriors gives the exact likelihood ratio for one common label versus independently drawn labels. The same calculation localizes occurrences, and an error bound certifies sparse score evaluations.

The manuscript gives a strict condition for an improvement in sensitivity and a two-word example with unknown starts. At the same false-positive size, observing the panel improves on every test given only the full words. Calibration assumes the stated conditional null. Reference panel choice, biological benchmark performance and de novo motif learning remain untested or outside this model. The catalogue therefore records a partial answer.

- [TeX](docs/paper.tex) and [PDF](docs/paper.pdf)
- [Dependency-free exact rational checks](checks/verify.py), run with `python3 checks/verify.py`
- [Draft Lean status](LEAN.md)
- [Standalone Palomar source archive](palomar-source.zip) and [SHA-256](palomar-source.zip.sha256)

Do, Mahabhashyam, Brudno and Batzoglou posed the question. The-Anh Vu-Le directed the research with OpenAI Codex assistance. The manuscript credits Bayesian Sets for the general likelihood ratio and MaxFlow for its transitive motif precedent. A separate Codex agent reviewed the derivation and exact sensitivity comparison.
