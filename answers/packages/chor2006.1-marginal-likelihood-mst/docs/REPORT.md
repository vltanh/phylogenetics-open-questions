# Mathematical and formal audit

## Model

The recursive syntax observes a taxon, joins subtrees at their roots, or adds an edge. A mask selects the retained observations. Edge and leaf names can be reused in the algebraic allocation proof. For the spanning theorem the hypotheses require each input label exactly once and distinct edge names. The kernel is the convex combination of identity and uniform matrices with an edge-specific coefficient in the closed unit interval.

A join multiplies conditional probabilities. Adding an edge averages the child message against a row of its transition matrix. The root sum omits the uniform root factor. The formalization uses real logarithms with explicit positivity hypotheses or established positivity at the relevant calls. A zero-count disagreement term contributes zero at a zero fitted probability.

## Allocation and pricing

At a positive conditional likelihood the proof maintains a bound for paths to the retained observations and another for their span. At a fork it combines allocations. At an edge it averages them over the conditional distribution and assigns the conditional relative entropy to the edge. The proof of the log inequality omits terms of zero weight. Column stochasticity permits omission of the common path above a span. A root observation selects a single term. The allocation extends by finite sums and by repetition according to integer pattern multiplicities.

The graph comparison uses cuts to express connectivity. A weighted cover supplies the sets of labels. Local connectors crossing the relevant cuts assemble into a global connector by union. The formal graph guarantee bounds the sum of rational prices interpreted as real numbers. A separate feasibility proof gives a real price vector from an allocation, nonempty spans and upper estimates. Each decoded part must have positive modified probabilities and a loss bounded by the sum of its edge prices.

## Scope

The [proof guide](../CLAIM_MAP.md) relates the declarations to the article. The [paper routes](paper_routes.tsv) and [scope differences](route_differences.tsv) identify where a formal lemma takes the conclusion of a separate construction as an input.

The graph proof uses the weighted cover as stated. The depth construction, model-specific gap and zero tests, uniform-root interpretation of assignment arrays, mesh enumeration, pooling of states, exact bit analysis, price optimization and graph Steiner algorithm are mathematical arguments or cited results. The finite fitting inequalities take sums over compatible assignments. They require the bound obtained by deleting an edge and the entrywise bounds of smoothing and rounding. The graph hypotheses include the resulting local price bound and the representation of the selected edges by parts that pay for their restrictions. The identity of the output likelihood with the product over parts is also an input.

For the symmetric spanning tree, the order, its path load, pair composition, log costs and approximation comparison are proved. The minimum for the real weights and the output tree with the corresponding product likelihood are supplied. Binary resolution, the minimum spanning tree algorithm, the singleton alignments and the growing-size limit for the ordinary loss are on paper.

## Verification

The solver uses clipped integer keys. Finite tests use direct summation over hidden states, enumeration of labelled spanning trees, exact posterior weights, enumeration of cuts and representative choices, geometric grids and partial graph purchases. The independent decoding test includes disconnected portions of the same fitted component.

The Challenge supplies the statements to Comparator. The Solution imports the proof library. The audit checks local declarations for axioms other than `propext`, `Classical.choice` and `Quot.sound`. Comparator, independent replay with Nanoda and verified Con-Ron, and Lean module replay run on the extracted project. Commands and archive checks are in the [package guide](../README.md).
