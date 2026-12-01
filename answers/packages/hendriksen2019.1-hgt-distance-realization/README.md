# How many horizontal transfers can a tree distance hide?

[Draft paper](paper.pdf) · [LaTeX source](paper.tex)

Every positive additive tree metric on $n\ge4$ taxa has a binary HGT realization with one transfer on each pair of pendant backbone edges. Exactly $\binom{n}{2}-2$ of these pairs are nonadjacent. Repeated transfers give unbounded count at the same metric. The paper answers the arc-count question in §7 of [Hendriksen and Francis (2019)](https://arxiv.org/abs/1908.08647).

Within the serial network class, the information available changes what can be inferred.

| Data | Recovery |
| --- | --- |
| Exact mean distances and calibrated candidate contacts | Active contacts and all inheritance probabilities, via positive-definite linear systems |
| Pairwise distributions of exact displayed-tree distances under a clock | Ranked backbone, contacts, depths and inheritance probabilities, up to the direction of contacts between the first two taxa |
| Means with free network geometry | Even the exact distances of a tree allow arbitrarily many transfers |

The distributional theorem also covers unequal known tip depths. Both the existence and reconstruction results allow overlapping cycles. From aligned JC69 loci, the estimator is statistically consistent for this class under a common clock, with explicit locus and sequence-length bounds. Incomplete lineage sorting requires a separate observation model.

## Reproduce

From this folder, with Lean 4.19, Python 3.9 or later, and optionally a TeX installation:

~~~sh
lake exe cache get
lake build
python3 verify.py
python3 inference.py realize quartet.json > /tmp/hgt-network.json
python3 inference.py forward /tmp/hgt-network.json
python3 histograms.py predict /tmp/hgt-network.json > /tmp/hgt-laws.json
python3 histograms.py decode /tmp/hgt-laws.json
pdflatex paper.tex
pdflatex paper.tex
~~~

The quartet backbone has split $12\mid34$. Its mean matrix gives $13\mid24$. The audit independently constructs a parent DAG, enumerates switchings using rational arithmetic, and checks the means, histograms, and decoded model.

### Input conventions

* The realization command takes a JSON object with a symmetric `distances` matrix. Integers and quoted fractions give exact data. The returned `order` maps internal taxon indices to original indices. The forward command returns the matrix in internal order.
* The fit command takes `distances`, `tips`, and `stages` in insertion order. Each stage has a `root` depth and a `depths` array containing one candidate depth per old taxon in index order. Set `allow_absent` to true to permit zero probabilities.
* The histogram decoder takes `pairs` with indices `i < j` and `atoms` of the form `[distance, probability]`. Include `n` alone for contemporaneous samples at depth zero, or `tips` for known depth coordinates. It returns one representative of the basal ambiguity. With `empirical` set to true it skips the population-law equality test. An optional nonnegative `depth_error` pools noisy atom depths before empirical decoding. The bounded-error guarantee requires separation exceeding four times that error.

* Run `python3 sequences.py input.json` for end-to-end JC69 inference. Supply `loci` as an array of alignments. Each alignment is an array of ACGT strings in the same taxon order. Optional `delta` sets the simultaneous mismatch-interval failure probability (default 0.05). The output contains a network and the estimated depth tolerance in substitutions per site. Short loci, saturation or unresolved depth groups can prevent decoding. The finite-sample topology guarantee requires outcome coverage and separated true times as specified in the paper.

## Formal verification

| File | Checked content |
| --- | --- |
| [Realization.lean](Realization.lean) | Positive tree interpolation for arbitrary finite branch trees over the reals, synthesis of a row by independent parental choices, pulse splitting and Gram-operator injectivity |
| [Quartet.lean](Quartet.lean) | Explicit clock quartet with a fixed distance profile, strictly ordered contacts, positive hazards, and $2k+2$ nontrivial transfers for every $k\ge0$ |
| [Decoder.lean](Decoder.lean) | Exact isolation of direct-contact mass from an arbitrary mixture of old-pair laws below a known threshold |

The general DAG construction, the reconstruction of the taxon order and the sampling bounds have manuscript proofs. The artifact is a research draft.
