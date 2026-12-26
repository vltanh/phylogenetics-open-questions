# Dependence in ancestral placement scores

**Status: Partial for `lshplace.2`. Source-reviewed mathematical and Lean drafts; Lean has not been compiled.**

This directory studies the dependence issue in the distance phase of [LSHPlace (Brown and Truszkowski, 2013, §3.4)](https://psb.stanford.edu/psb-online/proceedings/psb13/brown.pdf). It supplies an exact failure family for the published local score, then a calibrated replacement that identifies the correct interior edge on a known finite CFN tree. The replacement allows dependent ancestral features and has an abstaining version based on simultaneous correlation intervals.

The complete argument is in the [five-page paper](docs/paper.pdf), with [LaTeX source](docs/paper.tex). The [research audit](AUDIT.md) records what was already known, including the thesis treatment of neighboring question `lshplace.1`. The [claim map](CLAIM_MAP.md) gives the exact boundary between the paper, Lean source, and implementation.

## Results

The original score for edge `uv` is

\[
S(uv)=\{d(\widehat X_u,X_q)+d(\widehat X_v,X_q)-d(\widehat X_u,\widehat X_v)\}/2.
\]

**A strict obstruction for every reference size at least three.** Let an internal vertex `u` have two leaf neighbors `a,b`, and an arbitrary finite subtree at its third edge. With incident flip probabilities `pa,pb,pc` in `(0,1/2)`, the condition

\[
p_a(1-p_b)(1-p_c)<(1-p_a)p_bp_c
\]

forces the marginal maximum-likelihood call at `u` to copy leaf `a` for every observation in the entire reference tree. The condition is sharp for uniform strict dominance over all nonnegative nonzero likelihood messages. If a query attaches inside `ua`, at distance `t>0` from `a` and pendant length `p`, the true edge scores `p+t`, while the wrong neighbor `ub` scores `p`. This is a population failure, not a sampling fluctuation. It occurs with all three incident flip probabilities below `1/8`.

**An exact replacement certificate on a known CFN tree.** For each oriented candidate edge, average the leaf–query correlations over anchors on that side with arbitrary nonnegative, nonzero weights. Divide that average by the same weighted backbone correlation from the edge endpoint, and apply `−log(·)/2`. Call the two calibrated distances `Du,Dv`, and let `L` be the candidate length. Then

\[
x=(D_u-D_v+L)/2
\]

is strictly inside `(0,L)` exactly when the query attaches inside that edge. On the true edge, `x` equals the attachment coordinate and `(Du+Dv−L)/2` equals the pendant length. On a false edge, `x≤0` or `x≥L`. This holds for every finite topology and every allowed choice of directional weights; no independence between the features is required. Vertex attachments may lead to abstention.

**A finite-data and computational route.** Simultaneous intervals for all directional correlations give conservative intervals for `x`. An interval wholly inside `(0,L)` certifies the edge; nonpositive correlation lower bounds cause abstention. Under independent CFN sites, a standard Hoeffding bound and a union bound supply the intervals even though features share leaves and the query. Fixed positive leaf masses let two tree passes evaluate every edge in `O(|V|)` arithmetic operations after `O(nm)` direct leaf–query correlation computation for `n` leaves and `m` sites. This is a complete scan, not a proof of sublinear LSH candidate completeness.

The endpoint-copying obstruction and local-coordinate certificate are the claims developed here. Linear ancestral reconstruction and distance averaging were already studied by [Roch](https://people.math.wisc.edu/~roch/research_files/extracting.pdf); two-pass tree recurrences and concentration bounds are established tools. The original authors' [LSHTree work](https://arxiv.org/abs/1111.0379) already explains path-dependent errors. We do not claim to discover that general issue or to prove priority for these exact statements.

## Formal scope and verification status

The Lean development uses actual binary transition kernels and a 32-outcome CFN distribution for the obstruction. The repair uses explicit finite arrays of path lengths and shared-path overlaps, exactly as stated in Theorem 4 of the paper. The paper proves by tree paths how every finite metric tree supplies these arrays. That graph reduction, the two-pass implementation, and the cited Hoeffding inequality are **not** kernel-formalized here.

The independent [Challenge](lean/palomar/LSHDependence/Challenge.lean) imports only Mathlib and contains the same definitions and 21 theorem headers as the library. The [Solution](lean/palomar/LSHDependence/Solution.lean) supplies proof terms through the library. Source checks find no `sorry`, `admit`, custom axiom, or constant declaration in the library or Solution; the Challenge has 21 intentional proof placeholders. Exact correspondence of source headers is checked mechanically. This does not establish Lean elaboration or kernel correctness.

| Check | Observed result |
| --- | --- |
| Mathematical review | Argument and paper/Lean statement alignment reviewed by agents |
| Source interface/admission check | Passed, 21 targets |
| Exact rational likelihood/CFN checks | 1,984 cases passed |
| Exact-population placement checks | 1,716 placements passed |
| Simultaneous dependent perturbation checks | 5,148 cases passed |
| Independent tree-path versus message checks | 2,288 comparisons passed |
| Paper PDF | Compiled and visually reviewed, five pages |
| Lean build and executed axiom audit | **Not run** |
| Comparator and NanoDa | **Not run** |
| External Palomar submission | **Not performed** |

See [VERIFICATION.md](VERIFICATION.md) for reproducible commands and limits. The finite checks support the implementation; they are not proofs of the all-size mathematical claims.

## Run the prototype

`checks/certify.py` reads JSON with a finite positive-length tree, one binary sequence per leaf, a binary query sequence of equal length, and an optional `delta` (default `0.05`). Optional leaf weights must be positive. It returns the unique accepted edge, or abstains. For example:

```json
{
  "edges": [["u", "a", 0.10], ["u", "b", 0.20], ["u", "c", 0.30]],
  "sequences": {"a": "0011", "b": "0110", "c": "1010"},
  "query": "0010",
  "delta": 0.05
}
```

```sh
python3 checks/certify.py input.json
python3 checks/verify.py
python3 lean/scripts/source_check.py
```

The small example will generally abstain, as four sites do not provide narrow intervals. The prototype uses ordinary floating-point arithmetic, not outward-rounded interval arithmetic. Its confidence interpretation also requires the fixed, true CFN backbone and independent sites assumed in the paper. It is a research implementation, not a production integration with LSHPlace.

## Remaining work

The original question remains Partial. Outstanding work includes integration into LSHPlace, empirical comparisons, calibration for estimated backbones or data-dependent weights, rate-mixture extensions, and a sublinear candidate-completeness theorem. The clean next implementation step is to compare the calibrated certificate with the original distance phase and the thesis's likelihood refinement on the same datasets.

The [Palomar submission guide](SUBMISSION.md) identifies the pinned project and all submission files. The package is prepared for verification; it is not represented as already verified or registered.

## Layout and credits

The layout follows `fischer2025-perfect.3-fixing-taxon-extremum`: `docs/` contains the paper; `lean/LSHDependence/` the proof development; `lean/palomar/LSHDependence/` the independent challenge, solution, comparator, and metadata; `checks/` the computational work. Additional audit and claim-map documents make the Partial status and formalization boundary explicit.

The-Anh Vu-Le directed the work. OpenAI ChatGPT, **GPT-6 Astra Pro**, developed the research argument, Lean draft, prototype, checks, and packaging with agent review. No human peer review or endorsement from the original authors is claimed. Licensed under [Apache-2.0](LICENSE).
