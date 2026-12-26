# Certified orienting leaves for sparse rooted neighbor joining

Draft answer to `zampinetti2026.5`, the orienting-leaf selection question in [Zampinetti et al., §4](https://doi.org/10.64898/2026.07.30.739152).

Given a calibrated weighted SRNJ backbone and a known LCA error radius for each probe, an orienting leaf covers an open descendant region. A leaf on that side can certify direction throughout its region even under worst-case errors. The package finds one cheapest representative per maximal region. No sound adaptive policy can uniformly cover all these regions with lower cost. With a fixed cardinality budget and an insertion-location prior, querying the highest-mass regions is exactly optimal for worst-case certified downward probability.

The method can abstain and use the original SRNJ routine as a fallback. The optimality guarantees are local to a correctly resolved and calibrated weighted backbone. Reliable error radii and empirical accuracy gains on estimated copy-number distances remain to be established.

- [Manuscript](docs/paper.pdf) and [TeX](docs/paper.tex).
- [Source audit](SOURCE_AUDIT.md).
- [Exact selector and provider adapter](checks/orient.py) with [example](checks/example.json).
- [Exhaustive small checks](checks/verify.py) and [pinned SRNJ replay](checks/verify_srnj.py).
- [Lean definitions](lean/CertOrient/Defs.lean), [theorem targets](lean/CertOrient/Main.lean), and [standalone Palomar source](submission/palomar-submission.tar.gz) with [SHA-256](submission/SHA256SUMS).

```sh
python3 checks/verify.py
python3 checks/orient.py checks/example.json
```

The core uses only the Python standard library and exact rational input. An observation query is a call to `DistanceProvider.dist(taxon, leaf)[0]`. At an SRNJ centroid, use the certified child vertex or the root-side marker to choose the corresponding entry of `ort_nodes` in the insertion routine. On abstention the caller may issue more probes or fall back to its existing selector. The pinned upstream pair-selector callback returns only two leaf labels, so the certified routing test belongs just before the native three-leaf merge. The caller supplies the current weighted backbone with leaf IDs matching the provider labels.

For a budgeted call, the optional `targets` array contains triples of edge-child ID, attachment depth, and nonnegative prior mass. The optional `costs` map breaks ties among representatives of the same region. The optional `observations` map gives new-to-anchor LCA estimates, so the CLI reports a local direction or abstention. Without observations it returns the probe panel.

To replay the numeric example with native code, make the `src/` directory of the [pinned SRNJ checkout](https://github.com/Lagergren-Lab/srnj/tree/84dd7453ab2d66ae5c98ba361f34f279ccba97b5) available on `PYTHONPATH`, install [the optional pins](checks/requirements-srnj.txt) in a Python 3.14 environment, and run `python checks/verify_srnj.py`.

Lean 4 is pinned to `v4.37.0-rc1` and mathlib to `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. All five theorem targets have unfinished proofs. Lean and Comparator checks are deferred. The Lean budget statements use finite target measures and deterministic policies. The manuscript proves the geometric algorithm, full cost bound, and the randomized-policy extension.

Vittorio Zampinetti, Harald Melin, Alva Hallin and Jens Lagergren posed the question. The-Anh Vu-Le directed the research. OpenAI Codex (GPT-6.2) assisted with the source audit, proofs, algorithm, checks and Lean drafting. The package is licensed under Apache-2.0.
