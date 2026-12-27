# When integer grids miss optimal alignment regions

[Gusfield and Stelling](https://csiflabs.cs.ucdavis.edu/~gusfield/xparalinverse.pdf#page=8) found that integer gap parameters missed the interiors of most cells in their alignment example. The answer to [gusfield1996.2](../../../questions/gusfield1996.2.json) depends on the law for drawing inputs.

Integer PAM250 plus eight on $[0,10]^2$ permits input pairs of identical length and residue counts with missed fractions $0$ and $n/(n+2)$ for any $n\ge 0$. Both charged and free end gaps give these fractions. Choosing between the pairs and then choosing a cell uniformly realizes any miss probability below one. The manuscript gives an exact law for random identity-score strips and an interior mesh bound for integer scoring.

## Matched inputs

Choose a nonnegative integer n. Use the levels 10, 12, through 10 + 2n in steps of two, or use n + 1 copies of 10 + n. For level j, the blocks are A repeated 5j times followed by W repeated j times and the same runs in reverse order. Both rows use identical delimiters. The two level lists have the same sum and length, so every row has the same composition.

A shift wins when the gap opening penalty is below j times the difference between three and the indel penalty. At interior integer points either every block shifts or none does. With repeated levels these are all the cells. With spread levels, intermediate cells exist but none receives an interior integer sample.

The [manuscript](docs/paper.pdf) and [source](docs/paper.tex) give the score bounds and sampling laws. The [PAM250 table](https://www.ncbi.nlm.nih.gov/IEB/ToolBox/CPP_DOC/doxyhtml/sm__pam250_8c_source.html) supplies the substitution scores. No population law for naturally occurring proteins is assumed.

## Verification

Lean proves optimality over explicit alignments with both end conventions, the PAM250 switch, the number and integer hits of strict sign patterns, composition equality and the mixture formulas. It verifies unit strips, adjacency counts, the exact generating function, moments, exponential concentration and the rational mesh bounds. The manuscript identifies strict patterns with maximal affine cells, transcribes the matrix and applies the polygon bound to alignment summaries.

The pinned Lake build and axiom audit pass for the library and Solution. Local Comparator accepts the Solution against the independent Challenge with Lean, NanoDa and verified Con-Ron. The library and Solution use only propositional extensionality, classical choice and quotient soundness.

The [alignment proof](lean/GridSampling/Envelopes.lean) feeds the [cell count](lean/GridSampling/Fan.lean) and [composition comparison](lean/GridSampling/Composition.lean). The [transfer recurrence](lean/GridSampling/Law.lean), [tail bound](lean/GridSampling/Tails.lean) and [mesh proof](lean/GridSampling/Mesh.lean) cover the other sampling models. The [comparison configuration](lean/palomar/GridSampling/comparator.json) lists the targets.

Run the checks from the package directory.

```sh
python3 checks/verify.py
cd lean
python3 scripts/sync_challenge_defs.py --check
lake build
lake env lean scripts/Audit.lean
```

The Python checks compare alignment scores with dynamic programming, enumerate the strict integer patterns and bit laws, and test rational mesh witnesses. The full PAM250 example uses the displacement bound to restrict the dynamic program. The short unpadded blocks use unrestricted alignment paths.
