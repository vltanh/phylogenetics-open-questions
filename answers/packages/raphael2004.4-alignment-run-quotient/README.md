# Compact exact construction of the initial A-Bruijn alignment graph

**Question** `raphael2004.4`

This partial answer replaces residue-level adjacency storage during the
initial ABA quotient with signed interval records. It preserves the exact
component of every residue and each occurrence of a directed sequence
edge, including loops, parallel edges and virtual ends. It can stream
row paths and retrieve outgoing edges from the requested component's
intervals. A bounded cut expansion can fall back to packed union-find,
and a full-span periodic case has a direct arithmetic representation.

The draft also reduces component labels and occurrence enumeration to
published interval-pairing orbit counting. The prototype implements the
tile, packed and full-span shift branches. Peak memory for MSLG cleaning,
threading and the original whole ABA pipeline remains open.

- [Draft manuscript](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Source audit](docs/SOURCES.md) and [credits](docs/CREDITS.md)
- [Draft Lean scope](docs/FORMAL_SCOPE.md) and [standalone pinned Palomar source](submission/palomar-source.tar.gz)

Run the following from this directory.

```sh
python3 checks/verify.py
python3 checks/package.py --check
```

The tests compare 2,506 inputs to literal position-level connected
components. The large synthetic checks sample a 30-million-residue
collinear representation and a ten-million-residue periodic repeat
without storing their full edge lists. Nine unfinished Lean targets are
identified. Lean compilation and Comparator evaluation were deferred.
