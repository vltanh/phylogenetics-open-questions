# Joint root optimization can make triplet inference inconsistent

**Question:** `stelar.2` (Islam et al., 2020), extending triplet consensus to unrooted gene trees by jointly choosing gene-tree roots and the species tree.

**Status:** a source-reviewed research draft establishing an obstruction to the proposed inference objective. The general algorithmic question remains open. Lean compilation and external Palomar submission have not been run.

## Main result

Let `F(T,G)` be the largest number of matching rooted triplets between candidate `T` and any edge-rooting of the unrooted gene tree `G`. Consider the actual five-taxon MSC species tree

`S = (((a,b),c),(d,e))`

and the competitor

`C = (a,(b,(c,(d,e))))`.

Write `u`, `x`, `y` for the exponential survival parameters on the populations subtending `ab`, `abc`, and `de`. The draft derives the exact formula

`E[F(C,G) − F(S,G)] = (40xy + u(15xy − 11x³y − 10))/15`.

For every `0 ≤ u ≤ 1` and `1/2 ≤ x,y ≤ 1`, this advantage is at least **49/240 per locus**. Thus an open family of positive-length species trees has a uniformly inferior true root. On the fully positive instance `u=1/60`, `x=y=1/2`, the advantage is exactly **3163/4800**.

The candidates have the **same unrooted topology**. This is a root-inference inconsistency. The full unrooted gene-tree distribution identifies the species root on five taxa by Allman–Degnan–Rhodes (2011); this failure therefore concerns the optimization criterion. The result applies to unrestricted optimization, and to a restricted candidate family when both `S` and `C` are admissible.

For four taxa, the draft also gives the complete optimizer characterization for every gene-quartet distribution, including every tie. If a quartet has probability `p`, its balanced-root expected score is `1+3p`, while each pendant-root score is `3+p`. For any finite sample, the true balanced quartet is among maximizers exactly when every gene quartet matches it. Under independent loci its success-event probability is exactly `p^m`.

## Deliverables

- [Draft paper](docs/paper.pdf) and [LaTeX source](docs/paper.tex).
- [Lean source](lean/RootOptimization/Main.lean): literal trees, edge-root walks, exact finite coalescent transitions, all eighteen conditional score calculations, the full parameter formula, its sharp uniform bound, and the finite-sample laws.
- [Independent Challenge](lean/palomar/RootOptimization/Challenge.lean), [Solution](lean/palomar/RootOptimization/Solution.lean), [metadata](lean/palomar/RootOptimization/formalization.yaml), and [Comparator configuration](lean/palomar/RootOptimization/comparator.json): **32 targets**, matching statements and copied definitions.
- [Exact reference command](src/joint_rooting.py), [independent checks](checks/verify.py), and [separate graph-based review](checks/independent_graph.py).
- [Scope and source record](docs/SCOPE.md), [research checkpoint](CHECKPOINT.md), and [submission instructions](SUBMISSION.md).

The structure follows `fischer2025-perfect.3-fixing-taxon-extremum`.

## Reproduce the completed checks

```sh
python checks/verify.py
python checks/independent_graph.py
python checks/source_audit.py
python src/joint_rooting.py five --u 1/60 --x 1/2 --y 1/2
python src/joint_rooting.py quartet 10 1 1
```

Install the checked optional dependencies with `python -m pip install -r checks/requirements.txt`.

The source package includes `submission.zip`, its SHA-256 checksum and a per-file manifest. Rebuild it with `python checks/build_submission.py`; verify its exact contents with `python checks/build_submission.py --check`.

The main exact checks and reference command use only Python's standard library. The secondary graph check uses SymPy. The metadata audit uses PyYAML and jsonschema. An optional `--schema PATH` validates against an explicitly supplied official v0.4 schema; without it, synchronization and source checks still run.

The completed exact checks cover 120 independently reconstructed root sets, 45 quartet score cells, 1,093 finite samples, 21 product laws, all 18 conditional root laws, 27 full MSC gene distributions from a separate pure-death ODE calculation, 125 parameter-box checks, and 600 weighted quartet checks. The graph review independently reconstructs all 105 rooted gene trees and the full symbolic gap polynomial.

The mathematical argument and paper/source correspondence were reviewed by three other AI agents. **These are uncompiled Lean proof drafts.** No kernel replay, executed axiom audit, Comparator, NanoDa, external Palomar submission, or human review is claimed. Intentional proof holes occur only in Challenge.

## Formal boundary

Every numbered paper result has matching source targets. The finite MSC transition kernel is explicit and normalized; no score table or target conclusion is assumed. The continuous-time probability-space construction and its standard branch-transition law are background. The numbered convergence corollary states its convergence hypotheses explicitly; the iid statistical conclusion invokes the standard strong law outside Lean. The cited five-taxon identifiability theorem is background.

The larger-tree extension is a checkpoint, not a submitted result. The package does not claim a fast general optimizer or failure to recover the unrooted topology.

## Future kernel checks

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
python scripts/sync_submission.py --check
lake env lake comparator --config=palomar/RootOptimization/comparator.json
```

Lean and Mathlib are pinned to `v4.37.0-rc1`. The closed finite computations use kernel-reducible `decide`, not `native_decide`; their compilation cost has not been measured. These commands are prepared for the next validation stage and were not executed here.

## Credits and license

The-Anh Vu-Le directed the work. OpenAI Codex agents developed the argument, implementation, Lean drafts, and manuscript, with independent mathematical and source reviews. Source-author endorsement and human peer review have not been sought. Apache-2.0, as in the repository.
