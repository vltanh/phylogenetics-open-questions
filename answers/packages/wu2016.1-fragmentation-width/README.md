# Exact coalescent likelihood with weighted counts and signed product tables

**Partial answer to `wu2016.1`** · AI reviewed and Lean verified

[Manuscript](docs/paper.pdf) · [TeX](docs/paper.tex) · [Proof map](docs/FORMALIZATION.md) · [Formal scope](lean/palomar/Fragmentation/formalization.yaml)

For a fixed rooted binary gene topology, a rooted binary species tree and a sample
map, the algorithm sums over all admissible orders of pair mergers. A residual tree
is weighted by the number of ways to complete it. This makes the compact counts
of [Pei and Wu](https://doi.org/10.1093/bioinformatics/btx079) sufficient for exact
evaluation.

The direct method uses $O(mnU^2+mn^3)$ arithmetic operations for $m$ populations
and $n$ samples. Here $U$ is the maximum product of component leaf counts.
Populations carrying many incomplete clades can have exponential volume.

The signed method separates the total lineage and event counts on a grid.
It carries a sum of products of single-component tables until a chosen cut
reconstructs an explicit count table. With cut volumes at most $V$, a region
with $h$ branches and $b$ incoming cuts needs at most $(n+1)^{2h}V^b$ rows.
A single branch with $k$ independent cherries illustrates the benefit.
Its direct table can contain $2^k$ states while the branch sends a point
input to at most $(2k+1)^2$ rows.

Bounded regions and polynomial cut volume give polynomial time even for
arbitrarily many populations of unbounded fragmentation. The bounds leave
[Wu's question](https://doi.org/10.1093/bioinformatics/btw261) open on
unrestricted tree pairs.

## Exact examples

The Python implementation uses the standard library on Python 3.10 or later.

```sh
python3 -B algorithm.py example.json
python3 -B algorithm.py example-wide.json
python3 -B algorithm.py example-wide.json --cut-volume 1
```

The discordant triple gives `1/6`. The wide example gives `1187/1728000`
by either method. The `probability` field is an exact fraction.
The `decimal` field is only for display.

- A gene tree is a label or a list of two gene trees.
- A species node has a string `name` or a `children` array of two nodes.
  Its incoming branch above the node has `survival` equal to the exponential
  of minus its duration in coalescent units. Write an integer or a rational
  string in the interval from zero to one. The default is `"1/2"`.
  The root population has infinite duration. Zero survival is the infinite
  limit and unit survival is zero duration.
- The optional `gene_species` object assigns every gene label to its species.
  Omitting it means one sample per species with identical labels.
  Each tree uses distinct labels and each species must receive a sample.

The default uses [direct tables](algorithm.py). A positive integer
`--cut-volume` selects [signed rows](scheduled.py) above that volume.
On smaller boxes it tabulates the rows, applies the direct branch, and returns
point rows. It evaluates the infinite root on the final axis. The largest
original box and largest explicit nonroot table are reported separately.
Signed cancellation makes ordinary floating point unreliable.

## Verification

The numbered statements include equality of the prescribed waiting integrals
and the divided differences, exact weighted compression for arbitrary branch
coefficients, product separation for total-dependent coefficients, arbitrary
cut placement, and bounds on row sizes. The labelled-tree annotation argument,
stochastic interpretation, arithmetic and bit analyses and Python source
are outside Lean.

The [Challenge](lean/palomar/Fragmentation/Challenge.lean) imports shared
definitions. Its placeholders are the statements to check. The
[Solution](lean/palomar/Fragmentation/Solution.lean) calls the proofs in
[the library](lean/Fragmentation). The [Comparator configuration](lean/palomar/Fragmentation/comparator.json)
names the exports and permitted axioms. The audit follows transitive dependencies
and derives proof references for comparison with the paper.

Use the pinned Lean toolchain, the Mathlib cache, the Lean exporter, Comparator,
verified Con-Ron, NanoDa and `pdftotext`. The metadata check uses the packages in
[checks/requirements.txt](checks/requirements.txt). From this directory run

```sh
python3 -B checks/catalogue.py --schema
python3 -B checks/check_package.py
python3 -B checks/verify.py
python3 -B checks/verify_local.py
(cd lean && lake exe cache get && lake build)
python3 -B checks/comparator.py
python3 -B checks/check_routes.py
```

The labelled-history oracle uses partial fractions and actual sets of
surviving gene nodes. Tests compare exact probabilities, normalization,
assembly plans, zero and infinite limits, multiple sampling, signed
interpolation and regions with many cherries. The TeX source builds with
Tectonic. The route check compares paper references with dependencies
generated from the current Lean proofs.

The [source archive](palomar-source.zip) excludes build products and its own
checksums. To verify the outer package run

```sh
python3 -B checks/build_archive.py --check
sha256sum -c MANIFEST.sha256
```

## Credits

The-Anh Vu-Le directed the research. AI assistance covered mathematical
development, Lean, implementation, and review. The manuscript identifies the
sources for the coalescent model, compact counts and earlier exact algorithms.
