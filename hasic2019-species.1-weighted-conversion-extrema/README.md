# Exact weighted conversion costs for doubled species trees

**Question:** [`hasic2019-species.1`](../questions.tsv), Hasić–Tannier (2019), weighted duplication–loss–conversion reconciliation.

**Status:** partial answer to the general catalogue question. Complete mathematical result for an infinite input family; source-reviewed Lean draft, uncompiled. No Palomar submission or acceptance is claimed.

## Result

Let `S` be **any rooted binary species tree on m distinct taxa**, and form `G₂(S)` by replacing every species leaf with a cherry of two genes from that species. For **all nonnegative** duplication, loss and conversion costs `d, l, c`,

**OPT(S, G₂(S)) = min(m d, d + m c).**

The optimum is over every finite extended history permitted by the source model, including arbitrary hidden duplications and extinct subtrees. A linear-time solver returns an actual optimal history and an explicit injective same-species pairing.

Consequences:

- Every conversion discount `c < d`, however small, defeats LCA completion on some finite instance, regardless of `l`.
- On this entire family, LCA is uniformly optimal exactly when `c >= d`.
- With positive costs `(d,l,c)=(1,1,1/m)`, the optimum is exactly `2`, while LCA costs `m`. There is no approximation factor uniform in the allowed positive weights.
- With fixed zero conversion cost and `d=1`, the optimum is `1` and LCA costs `m`, for every species-tree shape.

The result does not resolve arbitrary gene-tree topologies or the complexity of the unrestricted weighted problem.

## Why the lower bound covers all histories

Every observed same-species cherry needs its own duplication, so `D >= m`. Equality forces every species split to remain a speciation and leaves no hidden event; then there are no losses or conversions. Otherwise `D >= m+1`. Conservation of copies along a species path shows that at least one duplication remains unpaired. These two facts bound every weighted history below by the displayed minimum. LCA and an explicit ancestral-reserve construction attain its two terms.

## Deliverables

- [Paper](docs/paper.pdf) and [TeX source](docs/paper.tex): five pages, complete proof and exact theorem correspondence.
- [Concrete definitions](lean/WeightedConversion/Defs.lean) and [Lean entry point](lean/WeightedConversion/Main.lean): actual tree/history constructors, pruning, occurrence-count pairing, lower bound, attainment and sharp families.
- [Executable solver](checks/solver.py) and [independent raw-history checker](checks/verify.py).
- [Palomar files](lean/palomar/WeightedConversion/): matching Challenge/Solution, 13 targets, Comparator configuration, metadata and official v0.4 schema.
- [Audit and source record](AUDIT.md), [proof correspondence](PROOF_CORRESPONDENCE.md), [remaining work](CHECKPOINT.md), [submission instructions](SUBMISSION.md).
- [Reproducible source archive](submission.zip) and [file checksums](SHA256SUMS).

## Reproduction and verification status

```sh
python3 checks/verify.py
python3 lean/scripts/sync_targets.py --check
python3 checks/static_audit.py
```

The independent finite checks pass: 6,361 raw root states, 40 complete matching signatures, 240 exact rational optimum comparisons and 788 direct construction checks. Enumerated raw histories include hidden duplications and extinct branches. They corroborate the universal proof; they are not an exhaustive proof over arbitrary inputs.

**Lean has not been compiled.** Source comparison and mathematical review were performed; no kernel or Comparator run, extracted axiom list, or machine-certified refinement of the Python solver is claimed. Only Challenge contains intentional proof holes. All numbered paper statements use the same concrete model and proof arguments as the Lean draft. Runtime accounting, ordering representation, and the equivalent cardinality encoding of injective occurrence pairings are explained explicitly; no external normalization theorem or optimizer is assumed.

When compilation is desired, `lean/` pins Lean/Mathlib `v4.37.0-rc1`. See [SUBMISSION.md](SUBMISSION.md) for the unexecuted kernel/Comparator commands.

## Credits and license

The-Anh Vu-Le directed the work. OpenAI Codex agents developed the argument, wrote the draft paper and formalization, and performed mathematical/source review. Specialist review and bibliographic priority confirmation remain pending. Apache-2.0; see the repository [LICENSE](../LICENSE).
