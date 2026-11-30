# Maximum duplication and RF supertrees from complementary triplets

**Question:** `chang2013.1` (Chang, Górecki and Eulenstein, 2013).

**Status:** partial answer to the catalogue row. This package gives a mathematical
hardness proof for **maximum LCA-mapping duplication** and **maximum rooted RF
supertrees**, allowing incomplete input gene trees. The Lean proofs are written
and manually reviewed **drafts, not compiled or kernel-verified**. The original
loss, duplication–loss, and deep-coalescence questions remain open here.

## Result

For a profile `P` of `m` rooted triplets, replace each triplet by the other two
resolutions of its three taxa. If `C(S)` is the number of original triplets
displayed by a binary species tree `S`, the resulting profile satisfies

\[
\operatorname{Dup}(\overline P,S)=m+C(S),\qquad
\operatorname{RF}(\overline P,S)=2(m+C(S)).
\]

The transformation preserves the taxon union and the species-tree witness. It
has exactly `2m` observations. Duplication is computed from the actual two
internal gene-tree vertices and their LCA mappings in the full species tree.
RF uses literal cluster symmetric differences after restriction and suppression.

Together with published MaxRTC hardness, these identities imply:

| Direction | Conclusion |
| --- | --- |
| Maximum duplication / rooted RF | NP-complete decision problems, already with three-taxon input trees |
| General optimization | APX-hard; no PTAS unless P = NP |
| Common taxon promise | APX-hard even if every input tree contains one common taxon |
| Caterpillar species trees | APX-hard even if the species-tree shape is a rooted caterpillar and only its leaf labeling varies; can hold together with the common-taxon promise |
| Dense input promise | NP-complete with exactly two distinct triplets on every three-subset; **no dense APX-hardness claim** |
| Fixed positive combinations | The same results hold for `a·Dup + b·RF`, for fixed nonnegative coefficients not both zero |

The general L-reduction has constants `(4,1)` for duplication and `(8,1/2)` for
RF. On the anchored source instances these improve to `(3,1)` and `(6,1/2)`.
This is a reduction and complexity result, not a polynomial optimization algorithm.

## Deliverables

- [Manuscript source](docs/paper.tex) and `docs/paper.pdf` when rendered.
- [Definitions](lean/TripletMax/Defs.lean): actual recursive binary trees, leaf
  sets, LCA addresses, rooted triplets, exact duplication/RF costs, profiles.
- [Tree bridge](lean/TripletMax/TreeBridge.lean): LCA trichotomy and the concrete
  reconciliation-to-disagreement proof.
- [Reduction](lean/TripletMax/Main.lean): exact size/taxon/score identities,
  decision reductions, common-taxon and species-class preservation, objective
  ordering, combinations, and approximation arithmetic.
- [Palomar files](lean/palomar/TripletMax/): independent Challenge with copied
  definitions, matching Solution, Comparator configuration, and v0.4 metadata.
- [Independent checker](checks/verify.py): actual node reconciliation and actual
  pruning/suppression; independent of the mismatch formula under test.
- [Benchmark translator](checks/reduce.py): emits complementary triplets, Newick
  strings, and exact decision thresholds from JSON.
- [Source and boundary audit](docs/SOURCE_AUDIT.md).

The paper's final section maps every numbered new mathematical statement to
the Lean development. The complexity corollaries use published MaxRTC
hardness and standard polynomial certificate reasoning; they are not labeled
as Lean formalizations of NP or APX.

## Checks performed

`python3 checks/verify.py` passed on all **1,068** rooted binary trees with
three through six leaves, checking **60,039** local LCA/RF identities and
**22,149** threshold equivalences. These finite checks support the general
proof; they are not substitutes for it.

The pinned project targets Lean `v4.37.0-rc1` and Mathlib commit
`31ce06eaadf4a200c0e1407c5f10953cf606b8f8`, matching the reference package.
No Lean build, axiom audit execution, Comparator run, or NanoDa check has been
performed, as compilation was not requested. Scripts are supplied for a later
verification pass:

```sh
python3 checks/verify.py
cd lean
python3 scripts/sync_challenge_defs.py --check
python3 scripts/check_statements.py
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/TripletMax/comparator.json
```

Only the Challenge intentionally contains proof placeholders. The proof
library and Solution contain none. Actual axiom dependencies remain unaudited
until compilation; the Comparator configuration permits only the standard
`propext`, `Quot.sound`, and `Classical.choice` axioms.

For Palomar the project path is
`chang2013.1-maximization-hardness/lean`. The package has submission structure,
but is an uncompiled research draft and has not been submitted or accepted.

## Scope still open

The loss, duplication–loss, and deep-coalescence objectives need a different
argument because full-species-tree paths may affect their costs. The
complete-taxon promise, a single input gene tree, and broader claims of
publication novelty are not resolved here. The full Chang publisher PDF was
unavailable in this audit; its catalogue question and indexed abstract were
available, and the standard scoring conventions were verified from accessible
primary papers.

The-Anh Vu-Le directed the work. OpenAI Codex (GPT-6 Astra Pro) wrote the
argument, Lean drafts, manuscript, and checks. No human review is claimed.
License: Apache-2.0.
