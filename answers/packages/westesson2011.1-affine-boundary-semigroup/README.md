# An exact affine transducer semigroup for terminal insertion bursts

Partial answer to `westesson2011.1`, posed in Section 2.3.2, p. 29, of *Phylogenetic automata, pruning, and multiple alignment*. Equivalence in Sections 3.1 and 3.4 means equality of summed weights for each input and output word. Section 3.10 asks for a time family of bounded transducer size. [Westesson, Lunter, Paten and Holmes, arXiv v3](https://arxiv.org/abs/1103.4347v3)

An independent Poisson clock prepends shifted-geometric bursts, every letter dies independently, and surviving letters follow an independent substitution semigroup with stationary insertion law. When the burst rate is the per-letter death rate times the burst continuation probability, the exact kernel on plain words has an affine leading insertion run and geometric deletion runs. The manuscript proves equality of composed and single-time kernels for all words and all times. It also classifies the terminal model's geometric and finite-transducer regimes. A separate small-time result excludes instantaneous bursts with two or more net births from an independent internal lineage whose positive descendant-count tail is geometric at every positive time.

The terminal process makes no internal insertions and uses singleton instantaneous deletions. The general TKF-like model with internal insertion and multi-letter deletion remains open. TKF92 acts on retained fragments, as explicitly excluded by the question. Published affine approximations and the distinct slot and fragment models are discussed in the manuscript. [Rivas and Eddy, 2015, Additional file 1](https://doi.org/10.1186/s12859-015-0832-5), [Holmes, 2020, Discussion](https://doi.org/10.1534/genetics.120.303630)

## Reproduce

```sh
python -B checks/verify.py
```

The standard-library script checks the forward kernel against explicit path enumeration and verifies exact rational composition identities, partial string-kernel sums with exact length-tail bounds, and the three-coefficient obstruction on synthetic data.

- [Manuscript PDF](docs/paper.pdf) and [TeX source](docs/paper.tex)
- [Forward evaluator](code/boundary.py)
- [Pinned Lean project](lean/) and [Palomar source metadata](lean/palomar/AffineBoundary/)
- [Standalone source archive](submission.zip) and [archive checksum](SHA256SUMS)

The Lean draft targets the integrated PGF, the prefix cocycle, full word composition, the coefficient obstruction, the rational PGF characterization and the internal lineage limit. The Solution leaves the integrated PGF, full word composition, rational PGF characterization and internal lineage limit as four unfinished proofs. The manuscript supplies the stochastic construction, the arbitrary burst-law converse, the reduction from a weighted automaton to a rational PGF, and the argument for the algorithm's complexity. Lean compilation and Comparator execution are deferred.

Research directed by The-Anh Vu-Le, with mathematical analysis, drafting, code and draft formalization by OpenAI Codex. The manuscript attributes the original question and related mathematical results to their authors.
