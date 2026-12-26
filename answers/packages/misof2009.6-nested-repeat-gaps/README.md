# Exact ambiguity of nested gaps in anchored repeat alignments

[Misof and Misof](https://doi.org/10.1093/sysbio/syp006) point out that ALISCORE does not detect ambiguous positions of gaps within nucleotide repeats. This draft treats an anchored window, positive pair weights and affine gap penalties applied to the induced pairwise alignments with double gaps removed.

For any number of pure repeat rows, the complete optimum ensemble consists of nested gap intervals on a longest row. The number of alignments of the block has a closed formula. Equal-length gap rows have to move together, and starts between motif-copy boundaries are included. For general anchored strings, the program checks whether a joint nested placement reaches the sum of pairwise score bounds. If the bound is attained it gives all exact start supports, counts, weighted marginals and an optima-by-rank interface.

The rule does not infer the window boundaries or the repeat motif from an external alignment. It reports failure of the pairwise bound if the windows require substitutions or incompatible gaps under the model. This outcome does not determine the optimum alignments there. The indistinguishability result assumes additional observations have the same law across placements. Phylogenetic histories with informative substitutions or multiple gap runs remain outside the proved class.

## Run

```sh
python checks/repeat_gaps.py checks/example.json --rank 4
python checks/verify.py
python checks/package.py
```

Input is a JSON object with a `rows` mapping of unique names to ungapped anchored windows. An optional `start_weights` object gives per-start weights by positive gap length. For instance `{"2":{"0":"3/2", "4":"0"}}` assigns weight (3/2) to start 0 and zero to start 4 for the group with two omitted letters. Other admissible starts retain weight one. All weights are exact nonnegative rationals; some feasible alignment must have positive weight. The rank always enumerates the full uniform optimum set, independently of weights.

Start and gap-column probabilities are zero-based in the longest reference row. Probability outputs refer to the declared weights on the optima. They do not estimate a general evolutionary posterior.

The package separately recognizes the published single-indel equivalence algorithms. [Assmus et al.](https://doi.org/10.1371/journal.pone.0062803) · [Hasan et al.](https://doi.org/10.1038/s41598-017-14400-1)

[TeX](docs/paper.tex) · [PDF](docs/paper.pdf) · [Theorem map](docs/theorem-map.tsv) · [Pinned Palomar source](submission/palomar-source.zip)

Seven draft Lean proofs remain unfinished. Lean and Comparator compilation were deferred.

## Attribution

Bernhard Misof and Kathrin Misof posed the question. The-Anh Vu-Le directed research for Formal Phylogenetics. OpenAI Codex developed the draft arguments, prototype, exact checks and Lean statements.
