# Graph realization for mutation paths between named samples

The input is a collection of exact sets of mutation labels between named
samples. A name can occur in multiple observed pairs, and the pairs can
be sparse or disconnected. The construction adds marker edges to an
ordinary graph realization instance. Exchanging the marker edges forces
each prescribed event path to connect the named sample positions.
Contracting the markers gives a tree on the original event labels.
[Gusfield (2002), §3 and §4](https://doi.org/10.1145/565196.565218)

Barzuza and colleagues give the published XOR perfect-phylogeny application
in which each observation has latent endpoints. The named-sample
construction imposes shared endpoint identities across observations and
uses the exact Bixby–Wagner path-set subroutine.
[Barzuza et al. (2008)](https://doi.org/10.1109/TCBB.2007.1063) ·
[Bixby and Wagner (1988), §1 and §§6–7](https://doi.org/10.1287/moor.13.1.99)

- [Manuscript](docs/paper.pdf) and [TeX source](docs/paper.tex) give the
  complete reduction, marker contraction, decoder and sparse runtime.
- [Lean](lean/GusfieldNamedPaths/Main.lean) proves the two-marker exchange,
  extraction of the path between the named centers in the expanded tree,
  exact sparse representation sizes and the root-path symmetric difference.
  The attachment and contraction of trees and the final recognition
  equivalence are manuscript results.
- [Encoder and decoder](checks/named_paths.py),
  [replay](checks/verify.py) and [results](checks/results.json) cover
  exhaustive local exchange cases, randomized tree roundtrips,
  coincident sample positions and impossible instances.
- [Standalone source](palomar-source.zip) and
  [SHA-256](palomar-source.zip.sha256) include the manuscript, executable
  checks, the pinned Lean project and Comparator interface.

Run `python checks/verify.py` for the built-in checks. The optional Ohto
backend replay compares an exact Bixby–Wagner implementation with exhaustive
enumeration. Obtain [Ohto's source and build instructions](https://www.math.keio.ac.jp/~kakimura/GRP/).
The source archive has SHA-256
`fa891630f0cca5205804ea3a0123cd4cdb4209c34e565fa7f928cb13035b717f`.
The replay uses OpenJDK 21 and ECJ 3.38.0 with `-source 1.4 -target 1.4`.

```sh
python checks/verify.py --java /path/to/java --ohto-classes /path/to/classes --scratch ~/.local/state/agent-scratch/named-paths
```

Dan Gusfield posed the question. Robert Bixby and Donald Wagner supplied
the graph-realization algorithm, and Takahiro Ohto wrote the backend.
