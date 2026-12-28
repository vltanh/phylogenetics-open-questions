# Strict supernetwork consensus can retain incompatible splits

[Paper](docs/paper.pdf) · [LaTeX](docs/paper.tex) · [Theorem map](docs/theorem-map.tsv) · [Scope](COVERAGE.md) · [Sources](RESEARCH.md) · [Verification](docs/AUDIT.md)

The proposed compatibility in `huson2010.6` fails. A **claimed refutation** uses the quartet trees $ad\mid bc$, $ac\mid bd$, $ab\mid ce$ and $ab\mid de$. The fixed-array Z algorithm can return both $P=abd\mid ce$ and $Q=abc\mid de$ in the same terminal run. Each candidate occurs on every relevant input. Their intersection cells are $ab,d,c,e$, so the candidates cross.

Five taxa are necessary. On this profile the possible internal strict outputs are precisely $\{P\}$, $\{Q\}$ and $\{P,Q\}$. Complete pendants occur in every output. The result includes an explicit productive trace from the distinct input edge splits.

Replacing taxa by arbitrary nonempty blocks gives terminal runs with the same conflict. The restrictions can have both sides arbitrarily large in every input tree. The four-way partition property characterizes compatibility guaranteed by the strict filter alone. A common displaying tree gives a separate guarantee for the Z algorithm.

## Explore the orders

Run from the package directory with Python 3.10 or later. The explorer and mathematical checks use the standard library.

```sh
python3 -B checks/orders.py checks/profile.json
python3 -B checks/verify.py
```

The [example profile](checks/profile.json) lists the taxa of each input tree and one side of each internal edge split. Complements are within that tree's domain. The [explorer](checks/orders.py) checks compatibility, supplies pendants and enumerates strict outcomes. It prints an initial array, a productive schedule of zero-based slot pairs for each distinct outcome and any crossing pairs. Ordering the initial slots differently changes their indices. The search can be exponential.

## Verification

The [Lean project](lean/) treats trees via their split encodings. The [independent check](checks/verify.py) constructs the quartet graphs and cut sets and searches the full array with pendant moves enabled. See the [Comparator configuration](lean/palomar/StrictSupernetwork/comparator.json) and [reproduction instructions](docs/AUDIT.md). The [source archive](palomar-source.zip), [checksum](palomar-source.zip.sha256) and [manifest](MANIFEST.sha256) support local replay.
