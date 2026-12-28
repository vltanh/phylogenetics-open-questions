# Source and prior-work audit

Audit date: 2026-11-29. Question row read from questions.tsv at base commit
0960bcc7ac47dc7e28b8be676aaefecac5665507.

## Original question

James H. Degnan and Laura A. Salter (2005), *Gene Tree Distributions Under
the Coalescent Process*, Evolution 59, 24–37.

- https://doi.org/10.1111/j.0014-3820.2005.tb00891.x
- https://www.asc.ohio-state.edu/kubatko.2/degnan_salter2005.pdf
- https://best.phylolab.net/papers/2005Degnan_Salter.pdf
- Relevant passage: p. 35, Discussion, “Generalizations.”

The paper proposes unequal coalescing-pair probabilities based on similarity.
It says the history weights change while lineage counts p_uv do not.
It does **not** assert sampling consistency of the extension. This work
studies that additional requirement and distinguishes it from constructing
a fixed-sample model.

## Closest checked literature

1. Kingman (1982), *The coalescent*, Stochastic Processes and their
   Applications 13, 235–248. Constant-rate sampling consistency provides
   the independent-component construction used as background.
2. Pitman (1999), *Coalescents with multiple collisions*,
   https://www.stat.berkeley.edu/~pitman/495.pdf.
   The binary specialization of the exchangeable classification is credited.
3. Dong, Gnedin, and Pitman, *Exchangeable partitions derived from Markovian
   coalescents*, https://arxiv.org/abs/math/0603745.
   Full text inspected, especially exchangeability and freeze-and-merge
   operators. Those operators choose merging blocks uniformly; the result
   does not directly address label-dependent rates without exchangeability.
4. Johnston, Kyprianou, and Rogers, *Multitype Lambda-coalescents*,
   https://arxiv.org/abs/2103.14638.
   Full text inspected. The classification assumes exchangeability within
   types. Example 2.2 retains red/blue marks to obtain consistency without
   exchangeability. Those extra states are excluded here; the draft does
   not rule out that example or structured coalescents.
5. Norris (1997), *Markov Chains*, Chapter 2,
   https://www.statslab.cam.ac.uk/~jrn10/Markov/.
   Matrix exponentials and generator powers are cited background.

Searches included pair-dependent coalescent rates, sampling consistency,
nonexchangeable binary coalescents, and consistency without exchangeability.
Population-model limit theorems and marked structured coalescents were not
treated as equivalent to this finite unmarked question.

## Repository overlap

The parent session inspected main and an index of directories in PRs #5–104.
No directory for degnan2005.2 was found. PR descriptions were searched for
pair-dependent rates, similarity, nonexchangeability, and sampling consistency.
Overlaps concerned standard MSC consistency or other questions; none supplied
this three-lineage coefficient classification.

This scoped audit does not prove absence of antecedents. The paper does
not claim a new classification of all coalescent processes. Specialist
novelty review remains necessary.
