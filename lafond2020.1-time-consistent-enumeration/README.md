# Enumerating time-consistent species trees

**Status: Claimed.** Proposed resolution of the stated topology-enumeration question. Source-reviewed, uncompiled research draft; independent human review is pending.

**Question:** `lafond2020.1`, Lafond–Hellmuth (2020): efficiently list all species trees admitting a time-consistent reconciliation with a given event-labelled gene tree.

## Result and scope

The manuscript gives a polynomial-delay, polynomial-space enumeration algorithm for **all rooted species-tree topologies**, including unresolved trees, without duplicates. It uses the original model of speciation, duplication and horizontal transfer, and the published polynomial-time GTC decision algorithm.

The new reduction attaches an all-speciation three-leaf gene gadget under a fresh duplication root for each required rooted triple. This conditions the original problem on displaying those triples. A depth-first search over complete rooted-triple codes therefore enumerates all feasible binary species trees. Every unresolved tree is assigned to its lexicographically first binary refinement; a hereditary contraction search enumerates each owner's trees exactly once.

The result concerns topologies. It does not enumerate all reconciliation maps, time assignments or branch lengths, and does not claim polynomial total time when the output itself is exponential.

## Implementations

- [Full triple-code enumerator](checks/triple_code.py): the direct implementation of the main prefix reduction, followed by canonical owned contractions.
- [Source-model solver](checks/solver.py): explicit informative triples, auxiliary timing graph, GTC good-split oracle, BUILD and canonical refinement. It also contains a faster leaf-insertion prototype.
- [Independent checker](checks/verify.py): enumerates literal reconciliation maps and time inequalities separately from the auxiliary-graph criterion.

The reference Python oracle deliberately recomputes the source algorithm's structures. The asymptotic oracle bound in the paper credits the published algorithm; no cubic implementation benchmark or formally verified Python refinement is claimed.

## Deliverables

- [Draft paper](docs/paper.pdf) and [TeX source](docs/paper.tex).
- [Lean development](lean/TimeConsistentEnumeration/) and [Palomar package](lean/palomar/TimeConsistentEnumeration/).
- [Proof and source audit](AUDIT.md), [paper/proof correspondence](PROOF_CORRESPONDENCE.md), [selection and remaining work](QUESTION.md), and [submission instructions](SUBMISSION.md).
- [Deterministic source archive](submission.zip), with file and archive SHA-256 manifests.

The layout follows `fischer2025-perfect.3-fixing-taxon-extremum`. The paper and metadata identify the exact formal scope and the previously published background contracts.

## Verification status

**Source-reviewed, uncompiled Lean draft.** No Lean elaboration, kernel axiom audit, Comparator, NanoDa, Palomar submission or acceptance is claimed. The Challenge contains intentional theorem holes; the proof library and Solution do not.

Independent finite checks cover 143 event-labelled inputs and 2,518 comparisons with literal reconciliation maps, including 9,456 gadget comparisons. The direct full-code implementation agrees with the separately implemented leaf-insertion search on 79 test instances, with 330 binary and 543 total outputs and no duplicates. These are finite corroborations, not replacements for the general mathematical proof.

```sh
python3 checks/verify.py
python3 checks/triple_code.py
python3 checks/audit.py
python3 checks/package.py
```

## Credits and license

The-Anh Vu-Le directed the work. OpenAI Codex agents developed the reduction, wrote the paper and source proofs, and performed separate mathematical and source reviews. Specialist human review and bibliographic priority confirmation remain pending. Apache-2.0, following the parent repository.
