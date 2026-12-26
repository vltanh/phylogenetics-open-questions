# Joint stability by priorities on input occurrences

This partial result for `delucchi2020.3` uses a shared random order.

## Stability under grouping and restriction

Let `I` be any finite nonempty set of occurrence identifiers and `P:I -> Trees(X)` any profile of rooted phylogenetic trees (allowing unresolved trees). Draw a uniform random strict total order `rho` on `I` once. For every nonempty `A subset I`, output
`C_rho(P,A) = P(min_rho A)`.
An intermediate grouped output retains both the winning occurrence identifier and its priority. This gives the following properties.

1. For all nonempty `A,B`, `min_rho(A union B) = min_rho(min_rho A,min_rho B)`. Consequently all binary groupings give exactly the same occurrence for each fixed seed, including overlapping groups.
2. For every function `r:Trees(X)->Trees(Y)`, in particular restriction of taxa, `r(C_rho(P,A))=C_rho(r composed with P,A)`. Thus extension stability holds pathwise with equality, stronger than the original one-sided refinement relation.
3. The output always equals one input occurrence. Hence it preserves all unanimously displayed rooted triples with probability one and returns `T` on a unanimous profile.
4. The output law is anonymous under permutation of input positions. Under simultaneous taxon relabeling the output is equivariant even pathwise.
5. The marginal law is empirical selection with
   `Pr[C_rho(P,A)=T] = |{i in A : P(i)=T}| / |A|`.
These claims hold for all finite profile lengths, arbitrary taxon counts and arbitrary state resolutions.

## Proof

The minimum of a union is the minimum of its two minima, establishing (1) by associativity of the total-order minimum. The minimizing index is determined solely by the seed and occurrence subset. Changing the values of the input trees by any map, including taxon restriction, does not change that index. This proves (2) without a model assumption about tree refinements. The minimum belongs to the subset, which immediately proves all unanimous features and (3).

For a permutation `sigma` of input positions, transporting an order `rho` to the order `rho composed with sigma^{-1}` is a bijection of the uniformly distributed seeds. Hence the output distribution is independent of input order. Changing taxon labels does not alter the winning occurrence, proving (4). Finally, every given occurrence is the minimum for exactly `(|A|-1)!` of the `|A|!` equally likely relative orders, so its selection probability is `1/|A|`. Summing those probabilities for duplicate values proves (5).

## Necessary qualifications

The grouping state includes the winning occurrence and its priority. Fresh randomness at each merge defines a different operation. Repetitions affect the marginal distribution. If `T` differs from `U`, the probability of selecting `T` is 1/2 from `(T,U)` and 2/3 from `(T,T,U)`. The proof concerns stability of a randomized selection rule. It gives no statistical consistency guarantee for species-tree estimation.

## Formal scope

The occurrence model in `OccurrencePriority.lean` proves membership, minimum and union properties for the winner, naturality under arbitrary maps and inheritance of unanimous features. The uniform-order counting argument and the application to taxon restriction are manuscript arguments. The pinned Lake build and axiom audit pass for the library and Solution. Local Comparator accepts the Solution against the independent Challenge with Lean, NanoDa and verified Con-Ron.

## Prior work

E. Delucchi, L. Hoessly, G. Paolini (2020), *Impossibility Results on Stability of Phylogenetic Consensus Methods*, Systematic Biology 69(3):557-565, DOI:10.1093/sysbio/syz071 (original question and extension-stability axiom). Uniform input selection and reservoir sampling are classical (J. Vitter, DOI:10.1145/3147.3165), as are random priority orders (A. Broder et al., DOI:10.1006/jcss.1999.1690).
