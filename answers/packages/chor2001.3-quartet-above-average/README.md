# Quartet consistency above average

Benny Chor asked in 2001 whether finding a tree satisfying at least `m/3 + k` quartet votes is fixed-parameter tractable in `k`. The draft gives an unconditional deterministic algorithm for weighted inputs and arbitrary binary unrooted trees.

| Input | Decision and witness time, up to polynomial factors in input size |
|---|---|
| Sparse, repeated, or integer-weighted quartets | `2^{O(k)}` |
| Exactly one vote on every four-set | `2^{O(sqrt(k))}` |
| Exactly one rooted triplet vote on every triple | `2^{O(k^{2/3})}` |

Preprocessing either returns a witness or leaves fewer than `192k` active taxa and `O(k²)` residual votes for positive integer `k`. A separate linear-size reduction relates faster algorithms on sparse instances to sparse 3-SAT. The upper bounds are unconditional. [Paper (PDF)](paper.pdf) · [LaTeX source](paper.tex) · [Original question, §26](https://doi.org/10.4230/DagSemRep.316)

## Extensions

[The universal excess bounds](quartet-excess-bounds/README.md) show that every integer-weighted list on n active taxa has a tree n/147 above the one-third baseline and that no universal constant exceeds 1/15. [The kernel sharpness note](quartet-kernel-sharpness/README.md) shows that negative instances attain the quadratic bound on normalized residual votes.

## Reproduce

From this directory, run the reference solver, the independent checks, or the Lean build.

```sh
echo '{"taxa":["a","b","c","d"],"rows":[["a","b","c","d",5],["a","c","b","d",2],["a","d","b","c",2]],"k":2}' | python3 quartet.py
python3 verify.py
lake exe cache get
lake build
```

Each row lists the two pairs of a split and its integer weight. The example has baseline 3 and target 5. Output includes the decision, original-scale score, and a tree encoded with nested pairs. Suppress its degree-two root to read it as unrooted. On a negative instance the exact or constant branch reports the achieved optimum. With rooted triplets, add a common outgroup, run the quartet solver, and root at the outgroup's former neighbor. The paper gives the corresponding mixed-input construction.

## Proof and verification

| File | Coverage |
|---|---|
| [Quartet/Trees.lean](Quartet/Trees.lean) | Four-color scaffold, explicit clade test, and the exact conditional probability table over all scaffolds and orders |
| [Quartet/Transform.lean](Quartet/Transform.lean) | Integer Walsh expansion for arbitrary weights and arbitrary sums, private quartet masks, edge generators, projection energy, cutoff arithmetic |
| [Quartet/Moments.lean](Quartet/Moments.lean) and [Quartet.lean](Quartet.lean) | Finite rational cube expectations, Parseval, fourth- and third-moment estimates, and existence above the projected energy cutoff |
| [Quartet/Hardness.lean](Quartet/Hardness.lean) | Boolean clause gadget and the open-interval witness for the reduction to betweenness |
| [quartet.py](quartet.py) and [verify.py](verify.py) | Constructive rank and energy branches, exact subset DP, exhaustive small-instance comparison and direct rescoring |

The paper proves the global span dimension, witness lifting, kernel, runtimes and the complete reduction. These results have mathematical proofs in the draft. The Lean checks cover the components listed above. The Python verifier uses the standard library, and the Lean project pins Lean and Mathlib 4.19.0.
