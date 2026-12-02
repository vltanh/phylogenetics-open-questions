# Local statistically dominant paths with arbitrary gap penalties

This draft answers `dewey2001.1`. Dewey asks for a local version of
the statistically dominant path (SDP) method on p. 188. His worked
example divides the sum of alignment weights by the number of paths
before traceback, and the long-gap recurrence consumes an entire gap
between paired positions. [Dewey (2001), §§3–5 and §7](https://doi.org/10.1089/106652701300312931)

The local algorithm lets an alignment start and end at any paired
position and supports start and end masks and a minimum paired length.
It computes the total and count for each family of paths reaching an
endpoint. It picks the largest eligible endpoint average, then traces
back through the highest conditional branch averages. The returned path
has at least the selected average weight. The result uses arbitrary
nonnegative gap weights and admits a subcubic arithmetic algorithm for
equal-length inputs, fixed minimum paired length, and length-only gaps.

Finite-temperature local ridge paths, affine local stochastic
traceback and maximum-score alignment with monotone gap penalties
provide the closest comparisons. The draft specifies which of their
objectives and path sets differ from Dewey's averaging.
[Kschischo and Lässig, Eq. (2) and Appendices A–B](https://psb.stanford.edu/psb-online/proceedings/psb00/kschischo.pdf) ·
[Mückstein, Hofacker and Stadler, Eqs. (12)–(13)](https://doi.org/10.1093/bioinformatics/18.suppl_2.s153) ·
[Mott, pp. 455–457](https://doi.org/10.1093/bioinformatics/15.6.455)

## Package

- [Draft paper (PDF)](docs/paper.pdf) and [TeX source](docs/paper.tex).
- [Reference algorithm](checks/local.py), [independent enumeration](checks/verify.py)
  and [exact test results](checks/results.json). Run `python checks/verify.py`
  from this directory. The checks cover 1,850 exhaustive small-grid cases
  and 280 seeded asymmetric cases, plus explicit boundary and localization
  examples. A schoolbook polynomial multiplier tests the convolution schedule.
- [Draft Lean definitions](lean/DeweyLocalSDP/Defs.lean) and
  [theorem statements](lean/DeweyLocalSDP/Main.lean). Ten proof obligations
  are marked `sorry`. Lean and Comparator compilation are deferred.
- [Standalone Palomar source](palomar-source.zip) and [SHA256](palomar-source.zip.sha256).
  The archive contains the manuscript, pinned Lean and Mathlib dependencies,
  Challenge and Solution modules, Comparator configuration and statement map.

T. Gregory Dewey formulated the question and supplied the global method.
The-Anh Vu-Le directed the catalogue research. OpenAI Codex developed the
local algorithm, proof, exact verification and Lean draft.
