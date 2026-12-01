# A sharp marker bound for the signed reversal median

**Claimed.** Gramm’s 2003 question asks for a fixed-parameter algorithm for signed linear permutations with the sum of reversal distances as parameter. Contracting maximal shared oriented strips leaves at most $2d+1$ markers whenever a median of score at most $d$ exists. The bound is sharp for every $d$, already on two input permutations. Sorting-based preprocessing and enumeration give an exact algorithm returning an optimal median.

The paper derives a conventional kernel on at most $d$ input words and $2d+1$ markers, apart from fixed yes/no instances. Encoding the contracted inputs by reversal scripts from one input takes $O((d+1)\log(d+2))$ bits. The Python solver uses graph search and requires only the standard library. [Paper](docs/paper.pdf) · [Source](docs/paper.tex)

## Prior work

Moret, Wyman, Bader, Warnow and Yan had already described exact common-strip condensation, including use in median subproblems. Caprara established hardness and developed an exact solver. We give the sharp total-budget size bound and derive fixed-parameter tractability. The 2024 kernel theorem of Cunha, Sau and Souza covers five other permutation metrics. A search of the catalog, draft index and open and closed PRs located no earlier package for this question. [Gramm, §7.5(2)](https://d-nb.info/973911271/34) · [Moret et al.](https://www.cs.unm.edu/~moret/psb01.pdf) · [Caprara](https://doi.org/10.1287/ijoc.15.1.93.15155) · [Cunha et al.](https://doi.org/10.1186/s13015-024-00269-z)

## Reproduce

Run from this directory with Python 3 and Lean 4 as pinned in the toolchain file.

```sh
python3 checks/median.py checks/example.json --budget 2
python3 checks/verify.py
cd lean
lake build
lake env lean scripts/Audit.lean
python3 scripts/sync_challenge_defs.py --check
```

The example returns a score of 2. A JSON null result signals infeasibility at the supplied budget. Without a budget, the solver returns an exact optimum. It enumerates the reduced reversal graph, whose size grows factorially with the number of strips.

The independent check compares scores, recovered medians and threshold decisions on 1,291 small input profiles. It also checks the contracted length on 50 instances of the sharpness family.

## Lean and Palomar

The complete pinned build and all eight target axiom audits passed in the integration review on 1 December 2026. The shipped library audit checked 120 declarations and found only `propext`, `Quot.sound` and `Classical.choice`. Comparator accepted all eight targets under Lean and NanoDa. All 26 original theorem signatures and all four mathematical source files are unchanged. Challenge holes are the submission tasks. The Solution and library use no proof placeholders.

| Paper | Lean coverage |
| --- | --- |
| Theorem 1 | Projection and signed block expansion transport reversal moves. Every budget is preserved for an input-recovering strip dictionary. |
| Theorem 2 | A reversal destroys at most two actual signed extremity adjacencies. A length-$t$ path loses at most $2t$. |
| Theorem 3 | A reference word loses at most $2d$ adjacencies across the entire input. The paper derives the strip count and proves sharpness. |
| Theorem 4 | With more than $d$ inputs a feasible center occurs among them. A distance-table averaging lemma bounds the total length of the short encoding. The algorithm, maximal-strip construction, encoding and runtime arguments are in the paper. |

The standalone source contains the comparator, paired challenge and solution, pinned Lake project and registry metadata. [Palomar files](lean/palomar/ReversalMedian) · [Credits](docs/CREDITS.md)

The mathematical answer covers Gramm's original signed linear-ordering model and total-distance parameter. The strip dictionary, valid-permutation application, sharpness, kernel construction and encoding are reviewed in [the audit](docs/AUDIT.md). The fixed-parameter enumeration proof is self-contained; the polynomial kernel and script-construction preprocessing additionally use the cited published pairwise signed-distance algorithm. A limited literature search found no complete published answer to this parameterized question. This remains an unpublished **Claimed** result.

The refreshed PDF and deterministic source archive are included. Run
`python3 checks/source_audit.py` (with PyYAML and jsonschema) and
`python3 checks/package.py` to check the source dossier and rebuild the archive.

The refreshed three-page PDF was checked visually on every page. The source
archive is `submission/palomar-submission.zip`, with per-file and archive hashes.
