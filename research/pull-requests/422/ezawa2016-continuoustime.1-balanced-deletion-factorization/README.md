# Partial: nonlocal deletions with factorable fixed-ancestor alignments

**Question:** `ezawa2016-continuoustime.1` — are Ezawa's sufficient locality conditions also necessary, and can a model violate them while retaining alignment-probability factorization?

**Result:** an explicit continuum of counterexamples for one specified ancestral sequence, together with a necessary-and-sufficient characterization of every generator in the finite single-site-deletion family that has the independent-deletion endpoint law. The general question for arbitrary insertion–deletion models, or factorization uniformly over all ancestral states, remains open here.

## Main statements

For survivor sets `S` among `n` mutable sites separated by immutable anchors, let `w(S,i)` be the rate of deleting surviving site `i`. The full-ancestor forward solution is

\[
\Phi_t(S)=e^{-nt}(e^t-1)^{n-|S|}
\]

if and only if every state has outgoing sum `|S|` and incoming sum `n−|S|`. Two polynomial profiles certify these equations. The characterization holds for arbitrary `n`; its converse is stated for the real-time forward solution, with probabilities interpreted for `t ≥ 0`.

For three sites, every nonnegative balanced rate array belongs to one explicit family `−1 ≤ ε ≤ 1`. Its six pair-to-singleton rates alternate between `1+ε` and `1−ε`; singleton and full-state rates equal one. Nonzero `ε` violates Ezawa's rate-locality condition. Nevertheless, the exit-rate decrement is always `−1`, and

\[
\Phi_t(S)=e^{-nt}\prod_{i\notin S}
\frac{\Phi_t([n]\setminus\{i\})}{e^{-nt}}.
\]

Each quotient is exactly the isolated one-deletion-history factor required by the source. Three sites are minimal **within the characterized family with the independent-deletion law**. The interior parameters give strictly positive allowed rates; the examples are not isolated, although they lie on balance constraints rather than an open set of unrestricted rates.

The fixed ancestor matters. Starting the same model from a suitable two-site state produces a factorization error

\[
e^{-2t}\varepsilon^2(e^t-1)^2>0
\qquad(t>0,\;\varepsilon\ne0).
\]

This is a source-specific exception and its scope boundary, not a claim that endpoint independence implies independent histories.

## Deliverables

| Item | Location |
|---|---|
| Five-page paper and source | [docs/paper.pdf](docs/paper.pdf), [docs/paper.tex](docs/paper.tex) |
| Substantive Lean proof draft | [lean/BalancedDeletion](lean/BalancedDeletion) |
| Independent Palomar interfaces, 22 targets | [lean/palomar/BalancedDeletion](lean/palomar/BalancedDeletion) |
| Exact generator certificate and checks | [checks/solver.py](checks/solver.py), [checks/verify.py](checks/verify.py) |
| Prior-work search and source correspondence | [RESEARCH.md](RESEARCH.md) |
| Paper–Lean statement map and definitions | [THEOREM_MAP.md](THEOREM_MAP.md) |
| Verification receipt and limits | [VERIFICATION.md](VERIFICATION.md) |
| Submission instructions | [SUBMISSION.md](SUBMISSION.md) |
| Established results and remaining work | [CHECKPOINT.md](CHECKPOINT.md) |

The layout follows `fischer2025-perfect.3-fixing-taxon-extremum`. The Lean project pins Lean `v4.37.0-rc1` and Mathlib commit `31ce06eaadf4a200c0e1407c5f10953cf606b8f8` through the copied manifest. The official v0.4 metadata is at `lean/palomar/BalancedDeletion/formalization.yaml`.

## Verification status

**Source-reviewed, uncompiled Lean draft.** No Lean-kernel, Comparator, NanoDa, external Palomar acceptance, or human peer review is claimed. The proof library and Solution contain no admissions or custom axioms; the independent Challenge intentionally has 22 holes. Exact executable checks passed for 153 generators, 12,807 state balances, 64,035 generator-profile entries, 166,491 generator-power entries, 903 independently enumerated history totals, and 8,211 converse-algebra cases.

Run from this directory:

```sh
python checks/verify.py
python checks/solver.py
python lean/scripts/sync_interfaces.py --check
python checks/audit_package.py
```

`solver.py` also accepts a complete explicitly listed rational generator in JSON and returns an exact balance certificate or a failure witness. Its cost is `O(n 2^n)` arithmetic operations on the explicit state space. It does not infer a model from sequence data.

The paper and formalization were prepared with AI assistance under the repository maintainer's direction. Mathematical novelty is bounded by the recorded search; no exhaustive publication-priority claim is made.
