# Required triples in the canonical LCA network

For a required rooted triple \(xy\mid z\), start with leaves \(x,y\) and repeatedly apply the leaf implications of all required triples. Its canonical DAG displays the triple exactly when the closure excludes \(z\). The criterion applies to sparse inputs and to nonrealizable seed relations. Dense inputs with one triple per leaf three-set can have zero survivors for every \(n\geq 4\). [Manuscript](docs/paper.pdf) · [Original formulation, Section 7](https://arxiv.org/abs/2606.24415v1)

When forbidden triples are prescribed, the solver adds each activated implication \(xy\to z\) and closes again. Supported forbidden triples have an exact leaf-membership activation test. The manuscript treats schedule independence and the source construction for a forbidden triple with an unsupported pair. [Leaf algorithm](checks/canonical.py)

The leaf operator is the SN closure of Jansson and Sung. For dense input, the SN-tree of Jansson, Nguyen and Sung gives pair-closure membership in an overall cubic-time survivor algorithm. [Pair closure, Lemma 7](https://doi.org/10.1016/j.tcs.2006.06.022) · [Dense SN-tree, Section 3.1](https://df.lth.se/~jj/Publications/triplets_to_gn4_SODA2005.pdf)

Run `python checks/verify.py` for comparisons with direct relation closure, quotient classes, and explicit least common ancestors. It also checks the cyclic zero-survivor examples.

Lean proves the comparison equivalence between canonical columns and pair-generated leaf sets, the survivor criterion for required triples with and without already activated forbidden rules, and the local activation and terminal exclusion tests for supported forbidden triples. The sharp dense construction, schedule independence and the unsupported-pair extension are manuscript results. [Lean proof](lean/CanonicalSN/Main.lean) · [Source archive](palomar-source.zip)
