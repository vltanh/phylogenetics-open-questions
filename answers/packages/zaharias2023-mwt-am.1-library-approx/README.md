# Hardness and approximation for alignment merging with backbone libraries

For maximum weight trace and maximum weight trace alignment merging, a polynomial algorithm achieving a fixed positive fraction of the optimum exists if and only if P = NP. The hardness reduction uses the trace gap from bounded integer difference equations and the Unique Games Theorem. It applies even to an explicit single backbone with unrestricted sampling or a library of pairwise alignments. With $B$ backbones and at most $r$ representatives per constraint per backbone, deterministic selection attains at least $1/(Br^2)$ of optimum. For bounded participation per backbone, optimizing marked columns gives a $1/B$ guarantee.

[Paper](docs/paper.pdf) · [TeX](docs/paper.tex) · [Question](../../../questions/zaharias2023.3.json)

## Scope

The catalogue trace gap transfers to both objectives by identifying ordered columns with positions. Polynomial rounding preserves a gap arbitrarily close to the full weight range. The explicit libraries are worst-case inputs. This claim does not concern the distribution of alignments produced by random sampling and MAFFT.

The [trace gap](https://github.com/vltanh/phylogenetics-open-questions/blob/3decf7847487a1984b830d5d44edf770d8f83e15/answers/packages/kececioglu1993.4-trace-distortion/docs/paper.pdf) supplies Theorem 2. Its [Lean reduction](https://github.com/vltanh/phylogenetics-open-questions/blob/3decf7847487a1984b830d5d44edf770d8f83e15/answers/packages/kececioglu1993.4-trace-distortion/lean/TraceDistortion/Reduction.lean) starts from an equation gap. The source assumptions are the [Unique Games Theorem](https://eccc.weizmann.ac.il/report/2026/353/) and the [bounded difference gap](https://www.cs.cmu.edu/~yuanzhou/papers/linz.pdf).

## Reproduction

Run `python3 -B checks/check.py` for exact tests of rounding, witness construction, representative selection and local optimization. The checks include large binary weights, absent representatives and exhaustive alignments on short rows. The [archive](submission.zip), [checksum](submission.zip.sha256) and [manifest](MANIFEST.sha256) identify the sources.

In `lean/` run `lake build` and `lake env lean scripts/Audit.lean`. The [Challenge](lean/palomar/LibraryTrace/Challenge.lean) contains comparison statements with proof placeholders. The [Solution](lean/palomar/LibraryTrace/Solution.lean) imports [Main](lean/LibraryTrace/Main.lean) independently. The audit checks the library and Solution. The [Comparator configuration](lean/palomar/LibraryTrace/comparator.json) specifies the targets.

Lean verifies integer score rounding and gap transfer, witness representations, extension of partial traces, greedy conditional averages, the support bound and transfer from marked optima. Both problems share the ordered-label model. The complexity result uses the separate trace gap, the Unique Games Theorem and the bounded difference theorem. The manuscript supplies the alignment interpretation, prefix recurrence, feasibility test and running times.

[Definitions](lean/LibraryTrace/Definitions.lean) describes the trace objective and backbone model. [Mass](lean/LibraryTrace/Mass.lean) defines the rescaling. [Marked](lean/LibraryTrace/Marked.lean) restricts strict order to columns in the support.

| Theorem | Implementation | Manuscript |
| :--- | :--- | :--- |
| `greedy_average` | [Average](lean/LibraryTrace/Average.lean) | Theorem 3, conditional choice over product sets |
| `representative_certificate` | [Average](lean/LibraryTrace/Average.lean) | Theorem 3, witnesses for one backbone |
| `library_certificate` | [Average](lean/LibraryTrace/Average.lean) | Theorem 3, simultaneous lower bound |
| `support_bound` | [Bound](lean/LibraryTrace/Bound.lean) | Theorem 3, squared support bound |
| `bounded_representatives` | [Bound](lean/LibraryTrace/Bound.lean) | Theorem 3, uniform sample cap |
| `one_backbone_representation` | [Encode](lean/LibraryTrace/Encode.lean) | Proposition 5, integer witnesses |
| `spaced_extension` | [Extend](lean/LibraryTrace/Extend.lean) | Theorem 3, spacing formula |
| `extend_representatives` | [Extend](lean/LibraryTrace/Extend.lean) | Theorem 3, selected representatives |
| `rounded_gap` | [Gap](lean/LibraryTrace/Gap.lean) | Theorem 7, completeness and soundness |
| `pair_library_representation` | [Pairs](lean/LibraryTrace/Pairs.lean) | Proposition 6, pairwise alignments |
| `marked_extension` | [Project](lean/LibraryTrace/Project.lean) | Theorem 4, extension with equal local score |
| `marked_approximation` | [Project](lean/LibraryTrace/Project.lean) | Theorem 4, selection from marked optima |
| `scaled_bounds` | [Round](lean/LibraryTrace/Round.lean) | Theorem 7, floor inequalities |
| `weighted_certificate` | [Weighted](lean/LibraryTrace/Weighted.lean) | Theorem 3, weighted certificate sum |
| `projected_optima` | [Weighted](lean/LibraryTrace/Weighted.lean) | Theorem 4, averaging full local optima |
