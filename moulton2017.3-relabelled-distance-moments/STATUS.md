# Status: Partial

## Target and exact scope

Question `moulton2017.3` asks for analytical expected values and variances of the trinet, RF and other distances on level-1 networks. The present result settles full multiset-RF moments for every finite network shape pair under uniform relative leaf relabelling. It remains Partial because the source's topology-changing generators, uniform network-topology laws and trinet moments are not treated.

The source is Moulton, Oldman and Wu, *A cubic-time algorithm for computing the trinet distance between level-1 networks*, Information Processing Letters 123 (2017), 36–41, DOI [10.1016/j.ipl.2017.03.002](https://doi.org/10.1016/j.ipl.2017.03.002). The [author manuscript](https://ueaeprints.uea.ac.uk/id/eprint/62948/1/Trinet_IPL_rev.pdf) was read, particularly Section 5 (multiset RF, raw normalization) and Section 6 (moment question).

## Prior work and selection

- Repository main and the available PR inventory were screened; no prior directory or PR for `moulton2017.3` was found.
- A final target-specific search across all PR states returned zero matches for `moulton2017.3`. The parallel `asano2012.2` candidate was discarded after prior work in PR #10 was found; see `RESEARCH.md`.
- The 2017 authors explicitly cite Steel–Penny's 1993 distributions-of-tree-metrics paper. Its published abstract was checked and it is credited as tree-metric background; this draft claims neither the second-moment method nor permutation counting as new.
- Primary-source searches for network RF permutation/relabelled moments and variances did not locate the same multiplicity-level pair-histogram formula. This is a bounded search, not an exhaustive novelty guarantee.
- The full-multiset convention was checked directly. Treating repeated clusters as a set, or multiplying their multiplicities when counting matches, gives the wrong answer.

### Earlier candidates parked in this pass

`choy2004.2` asks for an approximation algorithm for unrestricted maximum agreement subnetworks (MASN); `choy2004.3` asks to improve the quadratic level-1 algorithm. The original 2004 paper and the [2008 author-hosted nested-network extension](https://www.df.lth.se/~jj/Publications/nested12_NTTCS2008_corrected090224.pdf) were inspected. The latter establishes NP-hardness for two networks, even with one tree. Its forcing gadgets use large padding subtrees, so the reduction does not directly yield a useful approximation gap. Enumerating displayed trees gives an elementary exponential-in-reticulation baseline, not a substantive new improvement. No new MASN claim is made. These routes were parked to prioritize a complete, verifiable conditional moment result.

## Proof coverage

| Paper | Lean source |
| --- | --- |
| Theorem 1, exact RF moments | `Main.lean`, `Moments.lean`, `Histograms.lean` |
| Lemma 2, actual graph relabelling | `Graph.lean` |
| Lemma 3, threshold multiset identity | `Threshold.lean` |
| Lemma 4, colour-fibre count | `Fibres.lean` |
| Lemma 5, histogram contraction and support bound | `Histograms.lean` |

The formal sample space is `Equiv.Perm α`; no collision law, cardinality formula or graph-to-cluster correspondence is assumed. The permutation count is proved by restricting and reassembling bijections on actual colour fibres. Empty taxa/colour fibres are permitted in the algebra. The actual graph cluster uses reflexive-transitive edge reachability.

The implementation's binomial coefficient is an elementary rewriting of the factorial coefficient used by Lean. Python execution, parser correctness, optimized data structures and bit-operation accounting are not extracted or verified in Lean. The paper identifies these boundaries explicitly.

## Checks

`checks/results.json` records the deterministic run: 6,930 multiset pairs, 50,538 permutations, 35 literal network pairs, one equal-single-histogram variance obstruction and three malformed inputs rejected. All passed. The literal-network checker uses DFS independently of the executable's reverse-topological cluster computation.

`lean/scripts/sync_targets.py --check` verifies 13 selected target statements, literal shared definitions, Comparator target names, and the absence of admissions/custom axioms in the proof library and Solution. This is a source check only.

The final metadata validates against the official v0.4 schema. All five manuscript PDF pages were visually inspected; the bibliography spacing was corrected and the final LaTeX build reports no overfull/underfull boxes or undefined-reference warnings. The coordinating agent independently reviewed the moment formulas, source convention and Partial scope. Final source review corrected a threshold-cardinality simplification and the directions used to factor constants out of finite sums.

Lean elaboration/compilation, executed standard-axiom dependency inspection, Comparator and NanoDa remain unrun. This package is prepared for submission review and has not been externally submitted.

## Next proof gates

1. Run the pinned Lean project and fix any elaboration/API issues exposed by compilation.
2. Execute the axiom audit and independent Comparator/NanoDa checks.
3. For the original question, derive trinet orbit-pair signatures on up to six labels or integrate shape histograms under an explicitly chosen topology-generating law. Neither extension is currently claimed.
