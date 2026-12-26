# Aggregating incompatible split scores on a fixed circle

This package advances `huson2005.1`. On a prespecified complete circular split family, it uses a weighted triangulation to find the minimum positive-square energy off any tree. It gives exact worst-case calibration under independent Gaussian scores, an order-optimal detection scale on the common-mean ray, and a power comparison to an exact-size pair test. It also gives an implicit weighted-tree confidence set with exact coverage for fully resolved trees under the known diagonal noise model. These guarantees apply to the stated score experiment. Calibration for adaptive site-bootstrap split weights remains open here.

- [Manuscript](docs/paper.tex) and [PDF](docs/paper.pdf).
- Run `python checks/verify.py` for exact triangulation and interval checks, the exhaustive finite-null example, and numerical checks of the Gaussian quantiles. `checks/statistic.py` supplies the cubic score, a witness topology, and numerical mixture quantiles. Run `python checks/check_statements.py` for the static Palomar signature check.
- The [theorem map](docs/theorem-map.tsv) gives eight draft Lean targets. The statistical statements take the finite support family and its counts as inputs. The polygon recurrence uses recursively split intervals. The geometric correspondence, operation counts, quantile selection and dependent-noise rank corollary are in the paper. The finite power and likelihood bounds imply the stated common-mean rate.
- [Standalone Palomar source](palomar-source.zip) contains the pinned Lean project, Challenge, Solution, Comparator configuration, metadata, and file hashes. The eight library proofs are unfinished. The eight Challenge holes are intentional. Lean and Comparator compilation are deferred.

Daniel H. Huson and David Bryant posed the question. The-Anh Vu-Le directed the work. OpenAI Codex developed the proofs, executable checks, and Lean draft. A separate Codex agent reviewed the proofs independently.
