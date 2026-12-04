# Joining components in local sequence annealing

Schwartz defines a local alignment poset and proposes connecting its components without merging columns. This draft implements that move and the ordinary homology-column merge. A test based on predecessor and successor residue indices recognizes legal moves exactly. A batch with one candidate connector per edge of a component forest can be optimized with a weighted multicut and certified by a matching path packing. A unit-weight star with alternative connectors gives NP-complete strict join selection.

- [Paper PDF](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Source and prior-work audit](SOURCE_AUDIT.md)
- [Local merge, join and forest optimization code](checks/local_joins.py) and [independent checks](checks/verify.py)
- [Draft Lean](lean/LocalJoins/Main.lean), [pinned dependencies](lean/lake-manifest.json) and [Palomar metadata](lean/palomar/LocalJoins/formalization.yaml)
- [Standalone Palomar source archive](submission/palomar-submission.tar.gz) and [SHA-256](submission/SHA256SUMS)

Run `python checks/verify.py` with Python 3.10 or later and no third-party dependencies. The checker compares 1,775 candidate subsets and 16,056 single moves with direct reachability. It checks 160 fixed assignments in the reduction and verifies a star where greedy retains weight 2 and the optimum retains 50.

`local_anneal` takes a valid `LocalPoset`, signed match gains indexed by pairs of stable residue labels, and weighted order evidence indexed by ordered residue pairs. Residue labels are `(row, position)`. The initial local poset can consist of singleton residues and no order arcs. The merger keeps one residue per row per column. Order-only joins weakly connect two current components without adding homologies. They leave the native expected-accuracy score unchanged. The secondary weight of each allowed order arc comes from the caller. The program uses the exact forest solver when its hypotheses hold and legal greedy joins otherwise. The reference flow solver uses exact cycle canceling. The paper's polynomial bound uses a polynomial min-cost flow algorithm on the stated reduction.

The implementation gives the requested constructive local annealing procedure and characterizes its join subproblem on a tractable class. Global optimization over all possible homology columns and empirical accuracy are outside this result. Ariel Shaul Schwartz posed the question. The-Anh Vu-Le directed the work. OpenAI Codex contributed the recognition tests, alignment-to-multicut reduction and hardness construction, proof draft, code and checks. Seven Lean targets contain explicit proof placeholders. Lean and Comparator compilation were deferred.
