# Character-based joining with exact split-distance rankings

Research draft for [`pearson1999.2`](../../../questions/pearson1999.2.json).
Pearson, Robins and Zhang ask on p. 815 whether their practice of
retaining multiple partial trees during agglomeration can be moved
from distance criteria to parsimony and likelihood.

This solver gives the best (K) distinct binary topologies at
each distance from a supplied reference. It retains candidates
by leaf subset, character boundary information and shared split
count. The parsimony option uses exact Fitch messages. The
likelihood option optimizes each edge over a finite stochastic
matrix library and keeps distinct topologies even when several
edge assignments yield the same normalized pruning profile.
The paper gives a row total-variation bound for approximating a
continuous transition family by a finite library.

- [Draft paper in TeX](docs/paper.tex) and [PDF](docs/paper.pdf).
- [Exact solver](checks/solver.py), [independent exhaustive checker](checks/verify.py),
  [five-taxon input](checks/example.json), and [recorded replay](checks/results.json).
- [Draft Lean statements](lean/CharacterJoins/Main.lean) with ten
  explicit unfinished proofs. They cover Fitch boundary scoring,
  the sharp pair comparison, distance arithmetic, normalized
  likelihood and preservation of distinct ranks. The continuous
  edge coupling and full chart induction are in the manuscript.
- [Standalone Palomar source archive](palomar-source.zip), pinned to
  Lean `v4.37.0-rc1` and Mathlib commit
  `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. Lean and Comparator
  compilation were deferred.

Use Python 3.10 or later and its standard library from this package.

```sh
python3 -B checks/solver.py checks/example.json --width 2
python3 -B checks/solver.py checks/example.json --width 2 --likelihood
python3 -B checks/verify.py
```

Rows may use `?` for an unknown state. `weights` gives
nonnegative integer site multiplicities. Taxon 0 is the outgroup.
Give the optional `reference` as a nested binary tree on the
other taxon indices. With no reference, all trees are in one bin.
The reported full Robinson–Foulds distance is twice the one-sided
partition distance in Pearson and colleagues' paper. In likelihood
mode, the realization uses zero-based indices into `matrices`
after branch colons. The leading taxon 0 is the root of the
probability model. For parsimony, `--width 1 --parsimony-dominance`
enables additional safe boundary comparisons.

The implementation enumerates subset splits and is intended for
small taxon sets. The exact likelihood guarantee concerns the
specified matrix library. The cited Carmel et al. result already
gives agglomerative exact parsimony. The draft adds scored
retention with explicit diversity bins and a likelihood version.

Pearson, Robins and Zhang proposed the question and the original
quality-and-diversity search. The-Anh Vu-Le directed the work.
OpenAI Codex derived the ranked boundary and approximation
results, prepared the solver and independent checks, and drafted
the manuscript and Lean statements.
