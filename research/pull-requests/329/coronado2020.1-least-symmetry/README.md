# Least symmetry among minimum-Colless trees

**Question:** `coronado2020.1` (Coronado et al., 2020, Section 5).  
**Result: Claimed.** Complete recursive characterization and exact optimization for every leaf count; a closed formula and complete optimizer classification on an infinite dyadic family.  
**Lean status:** source-reviewed, uncompiled proof draft. No kernel or Palomar acceptance is claimed.

The fewest automorphisms among minimum-Colless rooted binary shapes can be found by retaining only **three nonisomorphic representatives per leaf count**. The algorithm gives the minimum symmetry count, hence automorphism order `2^s`, and an attaining tree. Keeping only one or two representatives can fail because two identical children add a symmetry vertex at their parent.

For every `n = 48 * 2^r`, the minimum symmetry count is **`29 * 2^r`**, attained by **exactly three shapes**. At each doubling they are the three unordered pairs of different preceding optimizers. The maximally balanced tree has `32 * 2^r - 1` symmetry vertices, giving automorphism-order ratio `2^(n/16 - 1)`.

- [Draft paper](docs/paper.pdf) and [LaTeX source](docs/paper.tex).
- [Exact optimizer and full symmetry distributions](least_symmetry.py).
- [Formal scope, paper mapping, and verification](VERIFICATION.md).
- [Prior-work audit and remaining limitations](RESEARCH.md).
- [Palomar preparation and reproduction](SUBMISSION.md).

## Run

```sh
python3 least_symmetry.py 48 --spectrum --trees
python3 least_symmetry.py 100000
python3 checks/verify.py
python3 checks/package.py
```

The normal algorithm uses `O(N log N)` candidate operations and `O(N)` shape descriptors through size `N`, using the credited sparse split enumeration. Full spectra use polynomially many coefficient states. Bit costs are separate; automorphism orders are output symbolically.

Known inputs are credited: the minimum-Colless sequence, its admissible root splits and tree characterization, and the standard identity `|Aut(T)| = 2^s(T)`. The earlier repository `.21` package counts all Colless minimizers; this question optimizes and refines their symmetry. No global catalogue or unrelated question files are changed.
