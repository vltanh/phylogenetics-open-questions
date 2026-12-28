# Credits and proof correspondence

Holmes and Bruno posed the question. Bruno supplied the aligned-column redraw-count EM. Thorne, Kishino and Felsenstein supplied the stationary link process, and Hein, Jensen and Pedersen supplied the raw leaf HMM. Eisner supplied the paired-weight computation for exact derivatives. Hoeffding supplied the concentration inequality. The-Anh Vu-Le directed the project.

- Equation (4) and the degree bound in Theorem 1 correspond to `sitePruning`. The theorem identifies the reduced polynomial value with ordinary residue-tree pruning and bounds every monomial by the number of observed tips.
- The derivative identity in Theorem 1 corresponds to `visibleCountDerivative` for a finite coefficient array. Summation over the full history model and the transducer construction are manuscript arguments.
- Theorem 2 corresponds to `penalizedUpdate` for nonnegative coefficient arrays, positive pseudocounts and positive current profiles with positive likelihood. The theorem includes normalization, uniqueness and strict increase whenever the update changes the profiles.
- The matrix step in Theorem 3 corresponds to `oneSiteDesignInvertible` and `oneSiteFromSummaries`. They use distinct supplied trailing geometric ratios and positive class weights. The raw-word marginalization, unbiasedness and confidence bound are manuscript arguments.
