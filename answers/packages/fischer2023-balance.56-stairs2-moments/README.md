# Fast split-toll moments and the two limits of stairs2

The [manuscript](docs/paper.pdf) gives exact moment formulas under Yule
and uniform labelled sampling for any symmetric additive split toll.
When the toll separates into $r$ terms on ordered daughter sizes, dyadic
polynomial products compute moments through size $N$ in
$O(r^2 M(N)log(2N))$ rational arithmetic operations. With Karatsuba
multiplication the bound is $O(r^2 N^{log_2 3})$.

The [reference implementation](algorithm/moments.py) provides
`stairs2(N, "Yule")` and `stairs2(N, "PDA")` for exact normalized means
and variances. Call `tables(N, model, factors)` with arithmetic factor
tables for the raw moments of another symmetric additive toll. Each
return value is a dictionary keyed by leaf count.

Run `lake build` in `lean/`. The [Lean targets](lean/palomar/StairsTwo/comparator.json)
cover both finite coefficient identities, the triangular factorization,
stairs2 normalization, variance bounds, and the threshold-risk implication.
The manuscript proves the moment limits and Gaussian laws with explicit
centres $pi^2/6-1$ under Yule and $3-8/pi$ under PDA.

The [standalone archive](submission.zip) contains the manuscript, reference
implementation and Lean package. Verify it with
`sha256sum -c submission.sha256`.
