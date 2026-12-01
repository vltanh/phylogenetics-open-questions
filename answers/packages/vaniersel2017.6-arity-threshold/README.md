# When level-one subnet displays transfer

**Partial for the compound question `vaniersel2017.6`.** The transfer question has a negative answer at every arity from three onward. Two level-one observations can come from a binary level-two network while no binary level-one network displays them both. For observations of arity (k), (k+1) taxa suffice. The more general request for a characterization of the information in arbitrary (k)-net collections remains open. [Paper](docs/paper.pdf) · [TeX](docs/paper.tex)

For triples `acd` and `bcd`, there are 432 pairs of labelled binary level-one trinets agreeing on their common binet. Nine pairs have minimum display level zero, 417 have minimum level one, and six require level two. The manuscript names all six, with two explicit four-leaf witness graphs generating them up to relabelling.

Van Iersel et al., Section 8, ask whether Theorem 3 for binets extends to trinets. Their Section 2.3 uses lowest-stable-ancestor restriction and collapse of unary vertices and parallel arcs. Huber et al., Theorem 4, prove level-one display NP-complete. Their theorem does not require negative instances to have higher-level witnesses. Prior repository PR 599 recorded the 426-of-432 level-one count for two triples. The new contribution identifies all exceptional types, certifies that all six have level-two witnesses and extends transfer failure to every arity above two. The published results on proper-subset indistinguishability and recovery of cut-arc sets are credited separately in the paper. [Original question](https://doi.org/10.1007/s11538-017-0275-4) · [Prior hardness theorem](https://doi.org/10.1007/s00453-015-0069-8) · [PR 599](https://github.com/vltanh/phylogenetics-open-questions/pull/599)

## Reproduction and formal targets

```sh
python -B checks/verify.py
python -B checks/package.py --check
```

The first command enumerated 723 labelled level-one four-leaf graphs via canonical expressions, formed the induced profiles, checked class identities and counts, and recomputed both explicit witness restrictions by graph paths and vertex suppression. The second synchronized the standalone Challenge and Solution signatures against the proof-source targets. Tectonic compiled the PDF and the formalization metadata passed JSON-schema validation.

| Lean declaration | Mathematical content and source bridge |
| --- | --- |
| `two_trinet_classification` | The fork and gall restrictions are genuine induced graph subnets. Fixed injections give the exclusive and overlapping labels. The six exceptions use three explicit numbered DAG shapes and leaf-labelled isomorphism. |
| `profile_counts` | A family of 432 representatives covers the matching pairs exactly once up to labelled isomorphism. It contains nine tree-realizable and 426 level-one-realizable classes. |
| `arity_threshold` | Two distinct (k)-subsets of a ((k+1))-set have binary level-one observations, a simultaneous binary display of level at most two and no simultaneous level-one display. |

The [pinned Lake project](lean) includes independent Challenge definitions, wrappers, configuration and metadata. All three proof bodies remain `sorry` in [Results.lean](lean/ArityThreshold/Results.lean). Compilation, axiom checking, Comparator and Palomar preflight are deferred. OpenAI Codex developed the mathematics, code and draft at the direction of The-Anh Vu-Le. The implementation adapts the Apache-licensed PR 599 enumerator and graph checker. The graph representation builds on the [canonical binet package](https://github.com/vltanh/phylogenetics-open-questions/pull/688).

The Palomar registry metadata parser accepted the original-proof provenance, project description and remaining metadata fields.
