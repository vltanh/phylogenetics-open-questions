# When a longer leaf edge improves ancestral parsimony

**Result: Partial.** The one-edge binary symmetric model is classified completely; the broader catalogue question remains open.

Question **fischer2009.1** (Fischer–Thatte, 2009) asks for a quantitative or algorithmic account of long leaf edges in ancestral reconstruction by maximum parsimony. This package gives a complete classification for varying one pendant edge in their original binary symmetric model.

- A root-adjacent pendant edge always loses accuracy when lengthened; its coefficient with respect to retention is `(1 + sibling ambiguity)/4`, between `1/4` and `1/2`.
- For **every prescribed rooted binary topology and every marked leaf of depth d ≥ 2**, strictly positive finite branch lengths realize either sign. Lengthening that leaf edge can improve accuracy. Boundary witnesses have exact signed coefficients `±2^(-(d+1))`; an explicit epsilon-delta argument moves them inside the parameter cube.
- A cached bottom-up pass and a top-down adjoint pass compute **all edge influences in O(n) arithmetic operations** and linear numerical storage. Each coefficient is an exact finite-change certificate, not a numerical derivative.

[Draft paper](docs/paper.pdf) · [LaTeX](docs/paper.tex) · [Lean definitions](lean/PendantInfluence/Defs.lean) · [Proof draft](lean/PendantInfluence/Main.lean) · [Exact solver](checks/solver.py)

## Scope and prior work

The rooted topology, root, other edge parameters, and uniform tie rule remain fixed in an edge comparison. The result covers arbitrary finite tree sizes and shapes. It is about ancestral-state reconstruction, not estimation of the unknown gene-tree topology. The original Fitch probability recurrences, previous taxon-removal examples, and the earlier repository's three-leaf formula are credited. The new claim is the all-topology pendant classification and signed all-edge analysis.

The broad catalogue question should remain **Partial**: optimal taxon selection, simultaneous clock-preserving changes, and a multistate classification remain open here. [Research log](RESEARCH_LOG.md) records excluded work and sources.

## Verification

The pinned Lean build, all **18 original targets**, the **1,006-declaration** whole-library axiom audit and actual **con-ron, NanoDa and Lean** checks pass. [Current audit](docs/AUDIT.md) and [measured receipt](checks/root-verification.json) record the exact scope and evidence. No external submission or acceptance is claimed. The standalone Challenge/Solution copy the definitions exactly, with **18 matching target signatures**. The proved sources contain no `sorry`, `admit`, added axioms, or `native_decide`. Intentional Challenge placeholders are kept separate.

Independent exact verification passes **229 literal vertex-history comparisons**, **456 finite edge-change identities**, **178 prescribed-topology signed witnesses**, and **178 strict-interior perturbation checks**. The scanner uses integer vertex IDs to avoid copying long path strings on caterpillars. All five PDF pages have been rendered and visually reviewed.

```sh
python3 checks/verify.py
python3 checks/solver.py                         # exact three-leaf demonstration
python3 checks/solver.py input.json              # arbitrary tree
python3 lean/scripts/sync_submission.py --check
python3 checks/verify_package.py
python3 checks/build_submission.py --check
```

Input is `null` for a leaf or `[[retention,left],[retention,right]]`, with exact rational retention strings in `[0,1]`. Output gives the accuracy and each edge's signed influence. Negative influence means lengthening that edge increases accuracy.

## Formal correspondence

| Claim | Exact Lean target |
|---|---|
| Literal three-message probability law equals the two-coordinate recursion | `literal_profile`, `accuracy_profile` |
| Arbitrary-edge finite-change and sign certificate | `exact_influence`, `sign_certificate` |
| Root-adjacent equality, strictness, quantitative bounds | `root_adjacent_change`, `root_adjacent_strict`, `root_adjacent_bounds` |
| Every prescribed side topology retained; exactly one pendant edge changes | `negative_shape`, `negative_single_tip` |
| Uniform signed depth formulas | `negative_exact`, `positive_exact` |
| Positive finite edge metrics with either sign | `strict_interior_negative`, `strict_interior_positive` |
| Cached all-edge traversal soundness and completeness | `cached_scan_correct`, `cached_scan_coverage` |
| Output size and two-pass work | `cached_scan_size`, `cached_linear_work` |

The Lean cached traversal uses address-indexed lists as its mathematical output specification; the Python implementation uses integer IDs. The theorem counts arithmetic visits and the paper gives their constant-operation cost. Integer bit complexity and Python interpreter semantics are not formalized.

## Submission package

[Submission instructions](SUBMISSION.md) identify the pinned project, independent Challenge/Solution, Comparator configuration, official v0.4 metadata, and completed machine checks. No external submission has been made.

The user directed the research. OpenAI Codex agents developed and reviewed the mathematics, proof sources, implementation, and manuscript. No independent human review is claimed. Apache-2.0, as in the parent repository.
