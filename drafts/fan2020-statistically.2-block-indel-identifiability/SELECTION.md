# Selection and overlap audit

Date: 2026-11-29. Catalogue family: **Identifiability and consistency under
insertion-deletion models**. The base repository commit inspected was
`0960bcc7ac47dc7e28b8be676aaefecac5665507`.

The selected questions were investigated concurrently, after checking the main
tree and all-state pull-request searches. Priority among the selected questions
is the older GTR consistency question (2016), the infinite-prefix reconstruction
question (2019), then the extension of initial-state identification to block
indels (2020). This order reflects age, a concrete proof route, and the breadth
of the possible conclusion.

## Repository overlap exclusions

| Question or route | Decision and evidence |
| --- | --- |
| `thatte2006.4` | Excluded: explicitly attempted in [PR 42](https://github.com/vltanh/phylogenetics-open-questions/pull/42), with critical-TKF length moments. |
| `daskalakis2013.1` | Excluded: [PR 207](https://github.com/vltanh/phylogenetics-open-questions/pull/207), arbitrary-height critical-indel reconstruction. |
| `fan2020.1`, fixed k-mer obstruction | Excluded: [PR 209](https://github.com/vltanh/phylogenetics-open-questions/pull/209). The present prefix question observes ordered prefixes and has a different asymptotic experiment. |
| `xue2026.4`, richer-alphabet/critical parameter inverses | Excluded: [PR 206](https://github.com/vltanh/phylogenetics-open-questions/pull/206) already gives broad joint moment recovery. |
| `denton2012.3` | Excluded: [PR 213](https://github.com/vltanh/phylogenetics-open-questions/pull/213), exact alignment optimization and homology obstruction. |
| Rivas column normalization, TKF92 reversal | Excluded adjacent directions: existing PRs 256 and 254. |
| Finite-channel indel corrections | Excluded adjacent direction: [PR 124](https://github.com/vltanh/phylogenetics-open-questions/pull/124). |

All-state searches also included `indel`, `TKF`, `truszkowski`, `fan2020`,
`daskalakis`, `ganesh`, `hossain`, `denton`, and the exact selected identifiers.
No earlier PR for `truszkowski2015.1`, `ganesh2019.3`, or
`fan2020-statistically.2` was located in these searches. The excluded work was
read far enough to distinguish its mathematical claims and observation regimes.

## Literature and discarded routes

- `thatte2006.3` and `warnow2012.1` are already marked solved in the catalogue.
  The latter is answered, under the source assumptions, by Truszkowski--Goldman
  (2016), DOI `10.1093/sysbio/syv089`. They are not presented as new results.
- `thatte2006.1` has no located earlier repository PR. Its pattern-probability
  alignment-sampling suggestion was inspected. Straight rejection screening
  would repeat generic event-inclusion or delayed-acceptance arguments, without
  a substantial new phylogenetic guarantee. This route was parked before a
  result or submission package was claimed.
- The 2016 consistency paper explicitly leaves jointly fitted GTR parameters
  for future work. Its assumptions allow arbitrarily slowly increasing pair
  coverage. The new package distinguishes convergence in probability from
  almost-sure convergence and controls the gains from every gap category.
- Ganesh--Zhang, [arXiv:1811.01121v3](https://arxiv.org/html/1811.01121v3),
  Section 5, explicitly proposes infinite sequences observed through prefixes
  and asks whether large insertion/deletion asymmetry becomes possible. Their
  proved finite-string theorem retains a small-asymmetry restriction.
  Andoni--Braverman--Hassidim's [full version](https://www.mit.edu/~andoni/papers/phylo.pdf)
  supplies a finite-string empty-leaf obstruction, which is distinct from an
  insertion-only obstruction in which all sequences remain infinite.
- Fan--Roch (2020), DOI `10.1007/s11538-020-00693-3`, asks about constructive
  initial-state identification beyond single-character indels. Fan--Roch
  (2018), DOI `10.1214/18-EJP165`, Appendix A, already proves initial-state
  identification for uniformly bounded-rate chains and reversible chains.
  Those results are credited; the selected extension concerns potentially
  nonreversible generators with unbounded, at-most-linear event rates.

Primary-paper and exact-phrase searches were used to look for subsequent answers
and closely related proofs. No matching prior theorem was located for the
specific new scopes proposed in these packages. This is a documented targeted
priority search, not a guarantee that all relevant literature has been found.
Each package's own research notes give the model-specific comparison and remaining
open parts.
