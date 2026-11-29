# Confidence weights in quartet-distance inference

**Question:** [`rhodes2020.3`](https://doi.org/10.1109/TCBB.2019.2917204), confidence weighting for Quartet Distance Supertree (QDS).

**Status: partial research result; manually reviewed, uncompiled Lean draft.** The complete source proofs contain no admitted research lemmas. Lean compilation, axiom audit, Comparator, and kernel acceptance have not been run. Palomar submission and external acceptance are not claimed.

## Results

The direct confidence-weighted QDS distance is

`D_w(x,y) = 2 * sum(w_A over displayed quartets separating x,y) + 2n - 4`.

1. **Universal rigidity, for arbitrary n.** If this distance satisfies the necessary cherry four-point equalities on every binary caterpillar, all four-subset weights are equal. The weights may be arbitrary real numbers. Therefore nonuniform topology-independent confidence weights cannot preserve exact additivity on every input tree. Arbitrary additive pendant corrections cannot repair the defect.
2. **A finite constructive witness.** For distinct `a,b,r,s,t`, compare the caterpillar orders `a,b,middle,t,r,s` and `a,b,middle,s,r,t`. The difference of their cherry defects is exactly `2(w_arst − w_brst)`. All four-subsets connect by at most four single-element replacements, so this fixed five-taxon proof pattern settles every n.
3. **Actual NJ failure with all input quartets correct.** On the six-taxon caterpillar `0,1,2,3,4,5`, give quartet `1235` weight `t` and the other fourteen quartets weight one. NJ's minimizing pairs are exactly the correct cherries `01,45` for `0<t<7`, all four pairs `01,45,12,35` at `t=7`, and exclusively the incorrect pairs `12,35` for `t>7`. Every tie-breaking rule fails above seven.
4. **Valid confidence range.** Divide all weights by `t>7`. Every weight lies in `(0,1]` and the same wrong first merge is forced. At `t=8`, the bad criteria are `−62`, while the true-cherry criteria are `−123/2`.

The [paper source](docs/paper.tex) explains each result and its boundary. The [PDF](docs/paper.pdf) is the rendered draft.

## Scope and prior work

This addresses the direct weighted-count extension of QDS. It does not exclude calibrated error-model corrections, nonlinear estimators, topology-dependent weights, or different distance constructions. No general multispecies-coalescent inconsistency theorem is asserted.

Rhodes's published metrization theorem supplies the converse for positive constant weights. That known theorem is credited and is not represented as a newly formalized result. Yourdkhani and Rhodes's [weighted metric-quartet method](https://doi.org/10.1007/s11538-020-00773-4) uses internal branch lengths induced by a common metric tree; those are a different object from arbitrary confidence multipliers.

The formal representation is an actual binary caterpillar specified by an injective rank order. The two smallest of four ranks form one displayed pair. The Lean proof derives the local switch identity from this predicate; it does not assume the desired weight-equality conclusion or a black-box switch equation.

## Paper-to-Lean correspondence

| Paper | Declarations | Module |
| --- | --- | --- |
| Lemma 1: switch identity and witness | `local_defect_identity`, `local_witness` | `Gadget` |
| Theorem 2: finite criterion and universal rigidity | `uniform_iff_switches`, `universal_rigidity`, `nonuniform_has_caterpillar_witness` | `Rigidity` |
| Corollary 3: pendant corrections | `pendant_corrections_cancel` | `Rigidity` |
| Table 1 and Theorem 4: exact NJ threshold | `nj_table`, `nj_minimum_below`, `nj_minimum_tie`, `nj_minimum_above`, `wrong_pairs_are_noncherries` | `NeighborJoining` |
| Corollary 5: normalized confidence weights | `normalized_weights_valid`, `normalized_criterion_formula`, `normalized_wrong_first_merge` | `NeighborJoining` |

The formal NJ theorem verifies the first-step minimizer set. The paper's final-topology conclusion uses the defining behavior of NJ: its first merged pair remains a cherry. Subsequent NJ iterations are not formalized. The published constant-weight converse and general graph/rank representation equivalence are mathematical context, not extra formal targets.

## Independent checks

Run from this directory:

```sh
python3 checks/verify.py
python3 lean/scripts/check_sources.py
```

The exact Python checker uses graph-distance quartet extraction, independently of Lean's rank predicate. It checks all **123 binary trees on four through six taxa**, **160 signed-weight switches on five through twelve taxa**, the exact switch-matrix ranks **4 on five taxa and 14 on six**, and the entire symbolic 15-pair NJ table and normalized criteria. The root agent independently recomputed the six-taxon criterion table. These checks passed; they do not certify Lean compilation.

## Lean and Palomar

Both Lean and Mathlib are pinned to `v4.37.0-rc1`. The independent Challenge imports only `ConfidenceQDS.Defs`; the Solution imports the proof library and restates all **13 target statements** exactly. Only the Challenge has intentional `sorry` placeholders.

Prepared commands for a later verification environment:

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
python3 scripts/check_sources.py
lake env lake comparator --config=palomar/ConfidenceQDS/comparator.json
```

**These Lean commands were not executed.** The axiom audit is a prepared command, not a reported result. The expected permitted axioms are the standard three, but this remains unaudited until a build.

Submission project path: `rhodes2020.3-confidence-qds-rigidity/lean`. The package includes Challenge, Solution, comparator configuration, metadata, manifest, source checks, and the manuscript. Verification is pending before a verified Palomar submission.

## Remaining work

The general confidence-weighting design question remains open. A constructive next target is a calibrated estimator under a concrete quartet-error law with an end-to-end recovery theorem. No ordinary bootstrap support value is assumed to supply that calibration.

For this draft, the next formal gate is elaboration and compilation of the supplied source, followed by axiom and Comparator checks. The mathematical argument, exact finite certificate, and manuscript correspondence have agent review; no human review is claimed.

## Credits

The-Anh Vu-Le directed the work. OpenAI Codex, using GPT-6 Astra Pro, developed the argument, Lean draft, independent checker, manuscript, and packaging; a separate agent checked the six-taxon arithmetic. Apache-2.0, following the repository license.

## Submission bundle

[submission.zip](submission.zip) contains the manuscript, Lean project, Palomar
files, checks, and license. [SUBMISSION.md](SUBMISSION.md) gives the project
path, entry points, and pending formal validation commands.
[MANIFEST.json](MANIFEST.json) records the bundled source hashes.
