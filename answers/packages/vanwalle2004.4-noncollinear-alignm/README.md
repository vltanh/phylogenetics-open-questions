# Waypoint-guided local alignment for reordered domains in Align-m

This partial answer to `vanwalle2004.4` implements guided affine local
alignment and exports its order-free block correspondences to Align-m's P2M
stage. It computes an exact assignment over disjoint supplied domains. With
unknown boundaries, it searches exact-span candidates within user-supplied
bounds and certifies a score interval even if stopped at a node budget.

The author manual documents a native P2M pathway for noncollinear records.
The front end accepts externally supplied guide columns. Integration into
native S2P, biological benchmarking and a run through the historical Align-m
binary remain open. [Align-m 2.3 manual, §§3.3 and 4.2](https://web.archive.org/web/20190916083833id_/http://bioinformatics.vub.ac.be/download/align_m_manual.pdf)

## Run

Python 3.10+ and the standard library suffice. From this directory:

```sh
python checks/reorder.py checks/swapped.json --output swapped.alignm
python checks/verify.py
```

The fixture recovers all eight positions across each pair with two local
blocks per pair. The diagnostic reports a joint optimum score of 72,
residue uniqueness, and a cycle in the common column-order graph.

The input JSON maps sequence names to ungapped strings in `sequences`. In
known-domain mode, `domains` maps every name to a list of disjoint inclusive
one-based intervals. To let the program propose boundaries, omit `domains`
and set `max_span`. Optional `min_span` and `min_score` filter the candidates
on both axes and on their scores respectively. Set `--budget` to a
nonnegative number of branch-and-bound expansions per pair to cap the packing
search after candidate and conflict generation. An unrestricted run
certifies an exact optimum, with possible exponential running time. A
completed search may also certify a joint optimum if the selected pairwise
records have residue-unique components.

Each optional `waypoints` entry contains a map `positions` from sequence
names to one-based residue positions and a column `score`. A positive column
overrides a substitution at every represented pair, capped by the largest
matrix entry. Scores may be rational strings such as `"5/2"`. Supply a
BLAST-style substitution table with `--matrix` or use the synthetic `match`
and `mismatch` scores. `opening` and `extension` give the costs of a gap run
as opening plus extension per subsequent residue.

The optional next stage, for an available Align-m 2.3 installation, is the
manual's P2M command:

```sh
align_m -s2p off -p2p off -p2m_i swapped.alignm -p2m_allow_topdiff -otype ALIGNM -o merged.alignm
```

The coordinate file gives each retained residue pair weight one. Individual
traces and raw scores are in the JSON diagnostics. A JSON residue-uniqueness
certificate says that all chosen pair correspondences can coexist in a
column partition. Native P2M applies its own score and coverage filters.

## Artifacts

- [Paper](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Reference implementation](checks/reorder.py) and [independent oracles](checks/verify.py)
- [Lean definitions](lean/ReorderedAlignM/Defs.lean) and [draft statements](lean/ReorderedAlignM/Main.lean)
- [Palomar source archive](submission/palomar-submission.tar.gz) and [checksum](submission/SHA256SUMS)

Lean is pinned to `leanprover/lean4:v4.37.0-rc1` and Mathlib to
`31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. Eight proof declarations have
`sorry`. The main draft, Challenge and Solution share the same statements
under their respective namespaces. The archive includes the source pin and
manifest. Lean compilation and Comparator are deferred.

Ivo Van Walle, Ignace Lasters, and Lode Wyns posed the question. The-Anh
Vu-Le directed the research. OpenAI Codex developed the proofs, program,
finite checks and Lean draft.
