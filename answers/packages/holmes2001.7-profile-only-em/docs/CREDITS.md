# Credits and proof correspondence

Holmes and Bruno posed the question. Bruno supplied the aligned-column redraw-count EM. Thorne, Kishino and Felsenstein supplied the stationary link process, and Hein, Jensen and Pedersen supplied the raw leaf HMM. Eisner supplied the paired-weight computation for exact derivatives. Hoeffding supplied the concentration inequality.

The-Anh Vu-Le directed the project. OpenAI Codex audited the source, open and closed pull requests and primary literature and drafted the mathematics, checks and Lean source. A separate Codex agent reviewed integration of invisible draws, the column recursion and length-based identification.

The checks compare 2,187 exact column polynomials against copy-mask enumeration, evaluate 49 stationary TKF91 word pairs and 15 exact penalized updates, and recover six profile coordinates from exact raw-word probabilities. Tectonic built the PDF.

- **Theorem 1 and Eq. (4)** state the F81 tree recursion, degree bound, fixed skeleton likelihood and derivative statistic. A history skeleton records output coordinates, class labels and copy probabilities independently of the residue profiles. The paper describes its two biological realizations and arithmetic cost.
- **Theorem 2** states the update, positivity, unique surrogate optimum and strict penalized improvement when the profiles change. Its surrogate is stated on positive profiles, where every logarithm is finite.
- **Theorem 3** states the unsegmented one-site word law, invertibility, unbiased linear recovery and the deviation bound for any closest-simplex projection.

The Challenge embeds the definitions, and the Solution imports their matching library copy. The six library proofs are unfinished. Lean and Comparator compilation were deferred.
