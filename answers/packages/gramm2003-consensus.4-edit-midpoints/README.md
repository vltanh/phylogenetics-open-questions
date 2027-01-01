# Center strings from pairs of edit alignments

**Partial answer to [gramm2003-consensus.4](../../../questions/gramm2003-consensus.4.json).** For two words at edit distance $2d$, every common radius-$d$ word is obtained by choosing the second entry in exactly $d$ edit columns of some optimal pair alignment. This yields an exact Center String algorithm for inputs with a designated such pair, fixed-parameter tractable in $d$ plus the number of the pair's optimal alignments. The proof gives a candidate filter for nonzero triangle slack. A three-symbol, equal-length family has $\Omega(n^d)$ common words for each fixed even radius, so full enumeration can take a power of the length that depends on the radius. The [radius algorithm](../bordewich2020.19-supersequence-radius/README.md) uses a shortest edit script from one anchor and does not require a tight pair.

[Draft PDF](docs/paper.pdf) · [TeX source](docs/paper.tex) · [Source comparison](RESEARCH.md) · [Standalone Palomar source archive](submission/palomar-source.tar.gz)

## Reproduce the checks

Run from this package directory.

```sh
python checks/verify.py
python checks/center.py 1 01 10 00 --alphabet 01
```

The checks compare the exact filter and the returned center with a full dynamic program on small binary instances and test the explicit binary and ternary midpoint families. The CLI takes an explicit alphabet and two optional zero-based input positions. It accepts variable-length words and returns a JSON value with a center or null.

## Formalization status

The Lean project in [lean/](lean/) pins Lean 4.37.0-rc1 and Mathlib at `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. The library has six unfinished proof bodies, listed in [the source comparison](RESEARCH.md). The Challenge repeats the six statements and the Solution points to the corresponding library theorems. The asymptotic running time and the finite Python replay are outside Lean. No Lean compilation or Comparator run was performed.

Jens Gramm posed the question. The-Anh Vu-Le directed the research. OpenAI Codex contributed the source comparison, proofs on paper, manuscript, finite checks and draft Lean package.
