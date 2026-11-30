# leclerc1995.4 — Midpoint contacts characterize every MST of a tree metric

**Mathematical status: Claimed, pending independent review.** The original question (Leclerc 1995, Section 7, p. 234) asks for a simple relation between an MST and the valued X-tree. We supply an exact bijection for every MST, ties included, and an exact count/weight/witness algorithm from the X-tree.

## Results

- A pair is in some MST iff there is no taxon strictly closer to both endpoints than their mutual distance; equivalently its midpoint has both endpoints among its nearest labels.
- At each nearest-taxon midpoint contact, partition nearest labels into incident branch groups. Choose independently a spanning tree of the group indices and one representative pair per group-edge. The union gives every MST uniquely.
- For group sizes a_1,...,a_k the local factor is (product a_i)(sum a_i)^(k-2). Multiply over contacts; weight is the sum of 2r(k-1). There are at most n-1 contacts and at most 2(n-1) group references.
- Two-pass rerooting computes these quantities and a witness in linear arithmetic operations in the size of the weighted X-tree (not a bit-complexity claim).

[Paper source](docs/paper.tex) contains complete mathematical proofs and prior-work audit. The full 1995 paper was not retrievable; the question is from questions.tsv; the 1994 and 1998 follow-ups are credited. No claim of priority.

## Formal status and exact alignment

The six statements in [Challenge](lean/palomar/MidpointMST/Challenge.lean) match the [Solution](lean/palomar/MidpointMST/Solution.lean) and the algebraic/reachability statements in the manuscript. The library [Main](lean/MidpointMST/Main.lean) includes proof text without intentional omissions; the Challenge alone has intentional sorries. This is a manually reviewed Lean draft, not a kernel-checked result. The paper's geometric, MST and Prüfer combinatorial bridges and complexity proof are not yet formalized. Palomar layout is prepared, but Comparator and actual submission have not been performed.

## Reproduce

- `python checks/verify.py`: 205 integer-weighted trees, exhaustive Prüfer enumeration of all spanning trees through six labels. Passed independently on the authoring host.
- `cd lean && lake update && lake build`: pinned Lean/Mathlib, not run here.
- `cd docs && pdflatex paper.tex && pdflatex paper.tex`: manuscript source, PDF not rendered here.
- Palomar configuration: [formalization.yaml](lean/palomar/MidpointMST/formalization.yaml), [comparator.json](lean/palomar/MidpointMST/comparator.json). Review and kernel replay required before submission.

Repository audit: no matching existing PR on exact ID or existing solution package in the main-branch catalogue as of selection. Selection notes mentioning the ID are not solution drafts. No global catalogue files are changed in this one-question PR.
