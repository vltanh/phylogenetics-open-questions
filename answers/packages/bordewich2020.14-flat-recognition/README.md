# Recognizing flat split systems

**Partial** for `bordewich2020.14`. Moulton's general recognition question remains open. We give exact algorithms in two parameters, a reduction relating two published open problems, and a linear-time characterization of an infinite class of nonmaximum split systems. [Paper](docs/paper.pdf) · [TeX](docs/paper.tex) · [Dagstuhl report, §3.6, p. 140](https://doi.org/10.4230/DagRep.9.10.134)

| Available information | What it gives |
| --- | --- |
| An order of the n taxa | Determine feasible orientations of all m splits by pair scans and graph parity in O(nm² + m + n) time. There are exactly two choices per connected component if feasible. Enumerating orders gives an exact general test. |
| At most h four-sets admit multiple unobserved Radon partitions | Select each local circuit and check signed-circuit elimination. The exact running time is 7ʰ times a polynomial in the input size. |
| A deficit d from the maximum count of n(n−1)/2 distinct splits | Grow candidate full systems by adjoining neighboring topes. This takes n to a power O(d + 1) on n ≥ 4 taxa. |
| Two taxa separated by every split | Flatness on this class is polynomially equivalent to unsigned ABA-free hypergraph recognition by adding or deleting the two taxa. The complexity of unsigned ABA-free recognition is itself a published open question. |
| One distinguished side consists of a plus two graph vertices, with an opposite sentinel b | Flatness holds exactly when the graph has an interval line graph. The published linear-time separation-dimension test applies. Every cycle of length ≥ 4 yields a nonflat system for which every proper split subfamily is flat. |

The manuscript credits the published pseudoline, tope and full-system characterizations, ABA-free transposition and prefix flipping, and the graph separation theorem. The 2025 NP-hardness theorem for longer alternating patterns and the NP-hardness theorem for partial chirotopes address different input constraints. [Balvočiūtė, Bryant and Spillner](https://doi.org/10.1137/15M1040852) · [Keszegh and Pálvölgyi](https://arxiv.org/abs/1410.0258) · [Damásdi et al., Problem 17](https://doi.org/10.46298/dmtcs.14610) · [Basavaraju et al., Theorem 3](https://arxiv.org/abs/1404.4486) · [Baier](https://arxiv.org/abs/math/0504430)

## Run the recognizer

Each split is given by either of its two nonempty sides. Taxa are labelled from 0 through n−1. The order method returns a taxon permutation and a flip bit for each input side. The circuit method returns the positive and negative bit masks of each selected circuit up to sign. The deficit method returns the encoded splits of a full completion. All three are exact searches.

```sh
echo '{"n":4,"splits":[[0],[1],[0,1],[0,2]]}' | python3 -B checks/recognize.py --method order
echo '{"n":4,"splits":[[0],[1],[0,1],[0,2]]}' | python3 -B checks/recognize.py --method circuits
echo '{"n":4,"splits":[[0],[1],[0,1],[0,2]]}' | python3 -B checks/recognize.py --method deficit
python3 -B checks/verify.py
```

The independent checker builds all maximum systems on four and five taxa by adjacent swaps, then tests containment. The order and circuit solvers agreed on all 128 four-taxon systems and 252 five-taxon oracle calls, including all 132 maximum systems. The deficit solver matched all 128 four-taxon calls and 191 five-taxon calls with size at least eight. The graph characterization matched general flatness recognition for all 64 labelled graphs on four vertices. Parity feasibility matched exhaustive side choices on 490 three-split inputs.

## Lean and standalone package

The [definitions](lean/FlatRecognition/Defs.lean) use the published allowable-sequence model on labelled taxa. The [results](lean/FlatRecognition/Results.lean) specify the order/sign and circuit equivalences, count, opposite-pair reduction, graph characterization, cycle obstructions, and neighboring-tope completion. The [Palomar Challenge](lean/palomar/FlatRecognition/Challenge.lean), [Solution](lean/palomar/FlatRecognition/Solution.lean) and [metadata](lean/palomar/FlatRecognition/formalization.yaml) accompany the source.

The four-page PDF built. The registry metadata, v0.4 schema, Lean module source layout and Challenge definition synchronization passed static checks. Of 14 Lean targets, 10 implementation proofs have explicit holes, including the geometric bridge, parity conversion and count, duality, opposite-pair reduction, graph separation and interval equivalence, cycle family, and both matroid characterizations. The four other scripts and all target statements await compilation. The Challenge also has 14 conventional placeholders. The paper gives the complexity analysis. Lean compilation, kernel checking, Comparator and registry submission remain pending.
