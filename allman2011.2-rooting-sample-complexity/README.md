# An exponential information barrier for rooting species trees

**Question:** `allman2011.2` (Allman, Degnan and Rhodes, 2011). **Status:** a new partial answer, with matching finite-sample orders on a positive-length, three-parameter family. The general-tree question remains open.

The [paper](docs/paper.pdf) proves that even perfectly observed, complete unrooted gene topologies can require exponentially many independent loci to distinguish two species-tree roots. The lower bound covers every randomized estimator; it is not a bound on one selected statistic. A likelihood-ratio test attains the same parameter order in the two-candidate experiment.

The [Lean development](lean/RootingSamples/Main.lean) is a **source-reviewed, uncompiled proof draft**. Its definitions, hypotheses and conclusions were checked against the paper; no Lean compilation, kernel verification, axiom audit, Comparator run or NanoDa run was performed. Only the independent Challenge contains intentional proof holes. The [Palomar package](submission.zip) contains the paper, pinned project, independent Challenge and Solution, metadata, checks and manifest; it has not been submitted to the registry.

## Result

Consider the rooted species trees

\[
S_0=((((a,b):x,c):y,d):z,e),\qquad
S_1=((((a,b):x,c):y,e):z,d),\qquad x,y,z>0.
\]

They share their unrooted topology and internal unrooted lengths. An observation is one of all fifteen unrooted, binary gene-tree topologies under the multispecies coalescent, with one lineage per species. Roots, gene branch lengths and sequence data are not observed. The two candidates and the branch parameters may be supplied to the estimator.

Set

\[
\varepsilon=e^{-(x+5y)}(1-e^{-6z})^2.
\]

For every integer sample size \(m\ge0\), the minimax worst-case error satisfies

\[
\frac{(1-\varepsilon/24)^{2m}}4
\le R_m^*\le
\frac{(1-\varepsilon/108)^m}2.
\]

The likelihood-ratio test with fair randomization at a tie is minimax. Consequently, uniformly for all positive branch lengths and \(0<\eta\le1/16\), the required sample size in this experiment is

\[
\Theta\!\left(e^{x+5y}(1-e^{-6z})^{-2}\log(1/\eta)\right).
\]

In particular, the middle branch causes an \(e^{5y}\) barrier, the lower cherry stem causes an \(e^x\) barrier, and a short root-adjacent branch causes a \(z^{-2}\) barrier. Increasing \(z\) eventually saturates this experiment. The location of an extreme branch matters.

The upper bound is for the two specified candidates. The lower bound also constrains every method claimed to root all species trees from these observations, even when the unrooted topology and internal lengths are known. No assertion is made about a separately observed pendant metric, about data also containing gene branch lengths, or about the optimum dependence on an arbitrary number of taxa.

## Proof and algorithm

We use the published fifteen-category law in [Allman–Degnan–Rhodes, Appendix B.2](https://doi.org/10.1007/s00285-010-0355-7). Exchanging species \(d,e\) changes three pairs of probabilities. Their exact Hellinger-affinity deficit is between \(\varepsilon/108\) and \(\varepsilon/24\). A direct proof for arbitrary finite product experiments bounds every randomized test from below; the species permutation makes the likelihood test symmetric and minimax.

The executable [exact test](checks/root_test.py) uses the two signed counts

\[
N_3-N_2,\qquad N_6+N_9-N_5-N_{12}.
\]

For rational transformed parameters it compares rational likelihoods exactly, including ties. Its dynamic program evaluates the exact minimax error at a chosen finite sample size in \(O(m^3)\) rational arithmetic operations and \(O(m^2)\) stored rational numbers. This operation count does not bound the bit complexity. The program is independently checked against complete ordered samples; a general program-refinement theorem is not claimed.

## Paper–proof correspondence

All names below are in the namespace `RootingSamples`; the independent Palomar targets use `RootingSamplesChallenge`.

| Paper claim | Lean declarations | Module |
| --- | --- | --- |
| Lemma 2.1: valid distributions, cells and signal | `cell_bounds`, `left_distribution`, `right_distribution`, `signal_bounds`, `gap_signal_identity` | `Cells` |
| Theorem 3.1: exact affinity and uniform bounds | `exact_affinity`, `deficit_bounds`, `affinity_bounds` | `Cells`, `Main` |
| Lemma 4.1: full finite products and arbitrary randomized tests | `sample_distribution`, `sample_affinity`, `sample_all_tests_lower`, `sample_likelihood_bounds`, `symmetric_likelihood_minimax` | `FiniteTesting` |
| Theorem 1.1: uniform minimax bounds | `root_sample_lower`, `root_sample_upper`, `root_likelihood_minimax` | `Main` |
| Positive coalescent lengths in Theorem 1.1 | `branch_parameters_valid`, `signal_in_branch_lengths`, `positive_branch_lower`, `positive_branch_upper` | `Main` |
| Equations (4)–(5) and the sample-order conversion | `negative_log_bounds`, `necessary_sample_count`, `sufficient_sample_count` | `Main` |

The formalized objects are the explicit categorical laws and their finite products. The correspondence from the continuous-time multispecies coalescent to the law is the cited ADR theorem, not a new Lean proof. The mathematical paper uses precisely the same boundary. The independent exact coalescent enumerator supports the table correspondence without replacing that general theorem.

## Reproduction and checks

Run these commands from this directory; they do not invoke Lean:

```sh
python3 checks/verify.py
python3 lean/scripts/sync_interfaces.py --check
python3 checks/package.py --check
```

The first script uses only Python's standard library and verifies 54 exact coalescent models, 64 rational parameter triples, and all 3,616 complete ordered samples of lengths zero through three at its specified test point. It also reproduces the paper's sample-bound table. The second checks the 23 theorem interfaces and shared definitions and rejects proof admissions outside the Challenge. The third verifies archive bytes, every payload checksum and metadata alignment. See [VERIFICATION.md](VERIFICATION.md) for the scope of these checks.

To rebuild the PDF:

```sh
cd docs
latexmk -pdf -interaction=nonstopmode -halt-on-error paper.tex
```

Lean and Mathlib are pinned to `v4.37.0-rc1`, following the requested Fischer reference layout. The following are the **future compilation and registry verification steps**, not commands already run:

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/RootingSamples/comparator.json
```

Comparator requires its normal installed tooling, including bubblewrap. Its configuration requests NanoDa and permits only `propext`, `Quot.sound` and `Classical.choice`. Source inspection is not a substitute for these checks.

## Submission layout

| Path | Content |
| --- | --- |
| `docs/` | Six-page paper and LaTeX source |
| `lean/RootingSamples/` | Shared definitions, cell algebra, full testing argument, main results |
| `lean/palomar/RootingSamples/` | Independent Challenge, Solution, Comparator configuration, official v0.4 metadata |
| `lean/scripts/` | Interface synchronization, 23-target list, prospective axiom audit |
| `checks/` | Exact inference implementation, independent coalescent enumeration, package builder |
| `RESEARCH.md` | Selection, prior-work exclusions and remaining questions |
| `VERIFICATION.md` | Verification boundary and checks performed |
| `MANIFEST.sha256`, `submission.zip.sha256`, `submission.zip` | Reproducible submission payload and integrity files |

For a repository submission use project path `allman2011.2-rooting-sample-complexity/lean`. The archive has this question directory as its top-level directory and uses the same project path. No registry entry or accepted verification is asserted.

## Provenance and license

The-Anh Vu-Le directed the project. OpenAI Codex agents developed the mathematical argument, wrote the paper and Lean drafts, ran the independent calculations, and performed source review. No person has checked the proof line by line. Novelty remains subject to specialist review; the exact literature and repository search boundaries are recorded in [RESEARCH.md](RESEARCH.md).

Apache-2.0; see [LICENSE](LICENSE).
