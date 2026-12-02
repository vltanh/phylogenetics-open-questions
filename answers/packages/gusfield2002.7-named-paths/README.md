# Graph realization for mutation paths between named samples

Gusfield asks for further phylogenetic applications of graph
realization. This draft uses it to reconstruct a tree from exact
sets of mutation labels between named samples. A sample can
appear in several observed pairs, and the pairs can be sparse
or disconnected. [Gusfield (2002), §3 and §4, p. 174](https://doi.org/10.1145/565196.565218)

The construction adds two marker edges per sample. Three path
sets per observation force the prescribed event path to connect
the sample positions. Contracting the markers recovers a tree
whose only labelled edges are the original events. The tested
backend is Ohto's implementation of the Bixby–Wagner algorithm.
XOR-genotype reconstruction supplies a published closely related
application with separate unknown endpoints for each entry.
[Bixby and Wagner, §1 and §§6–7](https://doi.org/10.1287/moor.13.1.99) ·
[Barzuza et al. (2008)](https://doi.org/10.1109/TCBB.2007.1063) ·
[Ohto's graph-realization source and README](https://www.math.keio.ac.jp/~kakimura/GRP/)

## Package

- [Draft paper (PDF)](docs/paper.pdf) and [TeX source](docs/paper.tex).
- [Encoder and decoder](checks/named_paths.py), [independent checks](checks/verify.py),
  and [results](checks/results.json). Run `python checks/verify.py`
  from this directory for the core checks. They cover 46,746
  two-marker configurations and 500 witness roundtrips.
- [Draft Lean definitions](lean/GusfieldNamedPaths/Defs.lean) and
  [theorem statements](lean/GusfieldNamedPaths/Main.lean).
  Seven proofs are marked `sorry`. Lean and Comparator
  compilation are deferred.
- [Standalone Palomar source](palomar-source.zip) and [SHA256](palomar-source.zip.sha256).
  The archive contains the paper, pinned Lean and Mathlib,
  Challenge and Solution modules, Comparator configuration and statement map.

The optional backend replay matched independent enumeration on
173 observation tables, including all 125 partial observation
tables on three named samples and two events. Download Ohto's
Bixby–Wagner `GRP.zip` from the program archive page.
Its SHA-256 is
`fa891630f0cca5205804ea3a0123cd4cdb4209c34e565fa7f928cb13035b717f`.
Compile `GRP.java` following the archive README. The recorded
replay used OpenJDK 21.0.13.1 and Eclipse ECJ 3.38.0 with
`-source 1.4 -target 1.4`. To rerun on Linux, use

```sh
python checks/verify.py --java /path/to/java --ohto-classes /path/to/classes --scratch ~/.local/state/agent-scratch/named-paths
```

Dan Gusfield posed the question. Robert Bixby and Donald Wagner
supplied the graph-realization algorithm and Takahiro Ohto wrote
the tested backend. The-Anh Vu-Le directed the catalogue
research. OpenAI Codex developed the reduction, proof,
independent replay and Lean draft.
