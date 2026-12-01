# The converse on the original recombination–mutation model domain

**Status: Claimed, as a literal source-question closure by deduction from published work.**
This is a credited clarification of `francis2018-identifiability.4`, not a claim of a new
network-reconstruction theorem. The supplied Lean proofs cover the switching criterion and the finite alignment laws.

Francis and Moulton (2018) ask whether equality of embedded spanning-tree sets implies equality
of the recombination–mutation alignment laws. Under the exact domain of their Corollary 6.2,
the answer is **yes, for every finite alignment length and every common admissible mutation
and switching parameter**.

The key domain condition is that **every** embedded spanning tree is an `X`-tree. Embedded
trees keep every original vertex, including degree-two vertices; no unlabelled dangling leaf
is pruned. This condition forces the network to be tree-child and to have no root–reticulation
arc. The source's Theorem 3.5 already says that embedded spanning-tree sets identify tree-child
networks. Network isomorphism then preserves every finite alignment probability.

## What is established

- Exact local characterization of the switching domain, with an explicit bad switching whenever
  a condition fails. It takes linear time in the parent-list input to check, rather than enumerating
  all `2^r` switchings.
- An arc survives every switching exactly when its child's parent set is a singleton.
- A vertex has an outgoing arc in every switching exactly when some child has it as unique parent.
- Equality of every finite hidden-state word law under a simultaneous reindexing of the initial
  law, transition kernel and emissions. This applies to the state correspondence induced by
  a network isomorphism.
- The original converse follows using **Francis–Moulton Theorem 3.5 as published background**.
  That reconstruction theorem and the graph-to-emission transport are explicitly outside the
  Lean targets; they are not declared as Lean axioms or hidden in an identifiability hypothesis.

The result does not give a converse for a new model in which dangling vertices are pruned, does
not extend the model to arbitrary networks, and does not claim the forward separation implication
for every prescribed switching probability. Corollary 6.2 chooses a separating probability and
length; the converse here holds at all the common admissible values.

## Paper and proof alignment

The manuscript is [`docs/paper.tex`](docs/paper.tex), with rendered [`docs/paper.pdf`](docs/paper.pdf).

| Paper result | Lean declaration |
| --- | --- |
| Lemma 1, forced arc | `all_choices_keep_iff` |
| Lemma 2, protected vertex and explicit failure | `all_choices_have_child_iff`, `avoiding_choice_exists` |
| Theorem 3, local switching-domain criterion | `all_switchings_domain_iff` |
| Theorem 4, finite-word invariance | `tail_law_equiv`, `word_law_equiv` |
| Choice constructions used in Lemmas 1–2 | `valid_choice_exists`, `choice_with_value` |

The graph interpretation of Theorem 3 uses the source's binary-network and unpruned-tree
definitions. The formal statement is its displayed parent-set/retained-degree condition, valid
even for arbitrary nonempty parent sets. The literature consequence is separately identified in
the paper. See [`docs/COVERAGE.md`](docs/COVERAGE.md) for the exact boundary.

## Verification and reproduction

```sh
python checks/verify.py
python lean/scripts/sync_targets.py --check
python lean/scripts/source_audit.py
```

The independent checker enumerates literal binary rooted DAGs, forms every switching, checks
the resulting undirected degrees, and compares with the local test. It also computes exact
binary site laws by summing vertex-state assignments, constructs the switching kernels,
and checks graph relabelings and finite-word probabilities by two independent summations.
The Python code is a checked reference implementation, not verified software.

Lean/Mathlib `v4.37.0-rc1` built successfully. All 8 Solution targets passed the axiom audit with dependencies limited to `propext`, `Classical.choice`, and `Quot.sound`.

Reproduce the build and audit with the pinned dependencies.

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/ConverseDomain/comparator.json
```

The Palomar handoff is [`SUBMISSION.md`](SUBMISSION.md). The Challenge has eight intentional
statement placeholders; the proof library and supplied Solution have none. Dependencies match
the pinned Fischer reference layout. No Palomar submission or acceptance is claimed.

## Prior work and selection

The exact question ID had no matching directory on the audited remote branches and no matching
all-state PR in the repository audit. The earlier `francis2018-identifiability.3` packages
(PRs #27 and #39) concern heterogeneous switching and HMM parameter recovery. They do not
establish this local domain characterization or the literal converse.

[`docs/RESEARCH.md`](docs/RESEARCH.md) records source checks, rejected overlapping candidates,
and a recent literature answer to the tempting triangle-image track.

## Credits and license

Research and source drafting: OpenAI Codex (GPT-6 Astra Pro), directed by The-Anh Vu-Le.
The existing reconstruction theorem is credited to Andrew Francis and Vincent Moulton.
No original-author endorsement or independent human review is claimed. Apache-2.0; see `LICENSE`.
