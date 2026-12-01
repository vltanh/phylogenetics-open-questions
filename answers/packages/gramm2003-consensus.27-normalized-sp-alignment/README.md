# Exact alignment with normalized sum-of-pairs cost

**Question:** `gramm2003-consensus.27`, Gramm's 2003 thesis, §9.4, pp. 164–165.

For `m ≥ 2` input strings and a total SP-Hamming budget `K`, put

`B = floor(K / (m - 1))`.

The draft gives an exact algorithm running in `2^{O(B log(B+2))}` times a polynomial in the input size. The number of input strings, their lengths, their duplicate multiplicities, and the alphabet are unrestricted. Thus the result addresses Gramm's total-cost FPT conjecture and strengthens it in the normalized-parameter direction he proposed.

**Status: claimed research result.** Both pinned Lean libraries build, and the 35 configured targets pass the axiom audit and independent Lean Comparator. The result remains subject to specialist review.

## Why this question first

The question has been open in the catalogue since 2003, asks for a uniform algorithm rather than a fixed-size instance, and admits a result with a clear yes/no guarantee. Earlier alignment PRs were screened: the MST, pseudocount, trace, parametric, metric-projection, and edit-normalization packages address different questions. The normalized parameter is at most the unnormalized budget and imposes no separate bound on the input row count.

## Result and proof

1. **Synchronize every duplicate class.** Replace all its padded copies by the one whose total distance to outside rows is smallest. This does not increase cross-class cost and makes within-class cost zero. Repeating this for every class preserves all input strings. [Bonizzoni and Della Vedova, Lemma 3](https://doi.org/10.1016/S0304-3975(99)00324-2)
2. **Bound the number of distinct strings.** With positive multiplicities `w₁,…,w_q` summing to `m`, every alignment costs at least `E = Σ_{a<b} wₐw_b`. The sharp bound is `2E ≥ (q−1)(2m−q) ≥ q(m−1)` for `q ≥ 2`. Consequently a yes-instance has `q ≤ 2B+1`. For odd `q`, distinct one-letter strings attain this last bound. [Takács and Grolmusz, Theorem 4](https://doi.org/10.1096/fba.2020-00118)
3. **Bound every prefix drift.** Every nonconstant column costs at least `m−1`; each pair of consumed-prefix lengths differs by at most `B` throughout a budget-`K` alignment.
4. **Solve the weighted band exactly.** A state records the consumed lengths of the `q` distinct strings. Try every nonempty advancement mask, charge the literal weighted column cost, and retain states in the band.

There are at most `(n+1)(2B+1)^(q−1)` states and `2^q−1` transitions per state. Each cost takes `O(q²)` arithmetic operations. Here `n` is the length of the chosen reference string. Scores are capped at `K+1`. These bounds compute the optimum and compressed traceback; writing all `m` padded rows of length `L` adds the necessary `O(mL)` output time.

This is **unit Hamming SP scoring with a gap as an additional symbol**. It does not claim a result for affine gaps, free gaps, arbitrary signed scores, or optimization of phylogenetic-tree scores. The method is intended for small normalized budgets; its exponential factor can be large.

## Concrete implementation

```sh
python solver.py 1 AC AG
python solver.py 0 AC AC AC
python checks/verify.py
python checks/independent.py
```

`solver.py` returns the exact optimum and an alignment when the optimum is within the supplied budget; `null` means infeasible. The Python interface accepts arbitrary tuples of hashable symbols, with `None` reserved for output gaps. The CLI interprets arguments as strings. Empty strings are supported.

The executable groups rows using Python's hash table and computes `E = (m² − Σ_a w_a²)/2` in one pass over the classes. The paper gives a deterministic preprocessing bound using a trie with ordered edge labels. The program is checked against independent full-dimensional optimization; it is not extracted from Lean.

## Paper and formalization

- [`docs/paper.pdf`](docs/paper.pdf), with [`docs/paper.tex`](docs/paper.tex).
- [`lean/NormalizedSP/Threshold.lean`](lean/NormalizedSP/Threshold.lean): fixed-budget subthreshold correctness and an explicit unrestricted optimal-value theorem.
- [`lean/NormalizedSP/EndToEnd.lean`](lean/NormalizedSP/EndToEnd.lean): `normalized_original_decision` is the main correctness target. It quantifies arbitrary independent gap placements for every original duplicate copy and uses the actual input strings and literal gap erasure.
- [`lean/NormalizedSP/Compression.lean`](lean/NormalizedSP/Compression.lean): actual duplicate copying and source preservation.
- [`lean/NormalizedSP/Conversion.lean`](lean/NormalizedSP/Conversion.lean): both directions of the actual column/mask-path equivalence.
- [`lean/NormalizedSP/RowConversion.lean`](lean/NormalizedSP/RowConversion.lean): transposition, exact weighted costs, gap erasure, and deletion of all-gap columns.
- [`lean/NormalizedSP/WeightedBand.lean`](lean/NormalizedSP/WeightedBand.lean): every-prefix band for arbitrary positive multiplicities.
- [`lean/palomar/NormalizedSP`](lean/palomar/NormalizedSP): independent Challenge and complete proof-source replay Solution, 35 targets, metadata, and Comparator configuration.

The Challenge imports only Mathlib. Its definitions and target statements are generated from the same reviewed sources. The Solution also imports only Mathlib and replays the complete proof sources in the Challenge namespace, so independently declared inductive types are never silently identified. Libraries and Solution have no intentional proof holes or new axioms. The Challenge has 35 intentional specification holes.

See [`VERIFICATION.md`](VERIFICATION.md), [`SOURCE_NOTES.md`](SOURCE_NOTES.md), and [`PALOMAR.md`](PALOMAR.md) for the exact status and commands.

## Credits and license

The-Anh Vu-Le directed the research. OpenAI Codex agents developed the argument, Lean source, manuscript and implementation, with independent mathematical and source review. Classical multidimensional alignment dynamic programming and banding are credited background. Apache-2.0; see [`LICENSE`](LICENSE).
