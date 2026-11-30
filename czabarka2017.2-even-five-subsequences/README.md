# Exact five-leaf balance certificate for all finite host sizes

**Question:** `czabarka2017.2` — finite even-tree optimality conjecture (2017).  
**Status:** **Partial** relative to the original all-\(n,k\) conjecture. Mathematical statements below are claimed with a complete hand argument; **Lean is an uncompiled, source-reviewed draft**, not a kernel-verified proof.

For every rooted binary host tree \(T\) with \(n\) leaves, let \(q_5(T)\) count the induced copies of the even five-leaf pattern (root split 2+3). Put

\[
P(n)=\frac{n(n-1)(n-2)(n-4)(7n-11)}{1260}.
\]

The proposed new certificate is the exact balance identity

\[
P(n)-q_5(T)=\sum_{v\text{ internal}}\frac{a_v b_v(a_v-b_v)^2(7(a_v+b_v)-27)}{252}.
\]

**New all-size theorem:** For every n, the recursively balanced tree E_n maximizes q5(T) among all rooted binary trees with n leaves. Equality holds exactly when every subtree of size at least five splits as evenly as possible. A complete proof with the cubic energy bound is in [docs/all-size-theorem.md](docs/all-size-theorem.md). The energy identity also yields sharp formulas:

- **Universal sharp envelope:** \(q_5(T)\le P(n)+n/63\), with equality if and only if every internal node of size at least four is evenly split and the smallest terminal subtrees all have three leaves. These are, up to child swaps, the balanced trees \(E_{3\cdot2^h}\). Every such size attains equality and has a unique unlabelled maximizer.
- **Powers of two:** at \(n=2^h\) with \(h\ge2\), \(q_5(T)\le P(n)=q_5(E_n)\). Equality holds exactly when all nodes with at least eight leaves split equally. The four-leaf terminal shapes are free, so there are multiple maximizers: 2 at \(n=4\), 3 at \(n=8\), and 6 at \(n=16\).
- **Three times a power of two:** at \(n=3\cdot2^h\), \(q_5(T)\le P(n)+n/63=q_5(E_n)\), uniquely attained up to child swaps by \(E_n\).

The **k=5 finite conjecture is fully resolved at every host size** by the claimed argument; the full **all-k conjecture** remains open. The \(k=4\) finite case follows from prior rooted-quartet work and is not claimed as new.

## Files

- [`docs/paper.tex`](docs/paper.tex) — four-page mathematical paper source, including complete proof, theorem statements and prior work. [`docs/paper.pdf`](docs/paper.pdf) is the rendered manuscript.
- [`lean/EvenFive/`](lean/EvenFive/) — primitive recursive count, exact algebraic balance certificate, universal and subsequence inequalities, and equality predicates. The core theorems are `potential_split`, `energy_telescope`, `global_five_bound`, `five_global_with_equality`, `finite_even_tree_power_two`, and `finite_even_tree_triple_power_two`.
- [`lean/palomar/EvenFive/`](lean/palomar/EvenFive/) — independent Challenge, Solution, Comparator configuration, Palomar v0.4 metadata; 14 synchronized exact target signatures, with intentional holes **only** in Challenge.
- [`checks/verify.py`](checks/verify.py) — independent exhaustive rooted binary shapes up to 18 leaves (56,011 shapes at 18), and exact dynamic program of maximum counts for 1–2000 leaves. [`checks/results.json`](checks/results.json) records those results.
- [`SUBMISSION.md`](SUBMISSION.md) — remaining Lean and external submission steps.

## Verification and limitations

The polynomial split identity was independently factored symbolically. All rooted binary shapes through 18 leaves and exact optimal values through 2000 leaves satisfy the claims; these computations do not prove the unrestricted statements. Source-signature synchronization and a source-only hole scan passed.

The Lean source, including the all-size theorem draft, is **not compiled or elaborated**; some tactics or API names may require repair. Its rational-recursive `q5` matches the combinatorial leaf-subset count by the recurrence in the paper, but that bijection is not an independent formal theorem. `BalancedAboveFour` and `ThreeExtremal` formalize equality conditions on ordered-tree representatives; quotienting by child swaps to state uniqueness of the unlabelled tree shape remains a paper-level proof. No kernel check, executed axiom audit, Comparator, NanoDa, or Palomar acceptance is claimed.

## Prior work and repository search

- Czabarka–Székely–Wagner (2017), [DOI 10.1137/16M1060741](https://doi.org/10.1137/16M1060741): original finite even-tree question.
- Coronado–Mir–Rosselló–Valiente (2019), [DOI 10.1007/s00285-019-01377-w](https://doi.org/10.1007/s00285-019-01377-w): known finite four-leaf result.
- *Getting to the root of the problem: sums of squares for limits of trees* (2025), [DOI 10.1007/s10107-025-02305-1](https://doi.org/10.1007/s10107-025-02305-1): related limit-density analysis.

GitHub code, PR and issue searches for `czabarka2017.2` and `even-tree` returned no earlier attempt at this row. The source papers and related newer literature were checked, but a negative literature search is not a guarantee of priority.
