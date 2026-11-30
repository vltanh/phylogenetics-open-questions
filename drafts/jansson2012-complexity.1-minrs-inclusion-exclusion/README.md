# Faster exact minimally resolved supertrees

**Question:** `jansson2012-complexity.1` asks whether MinRS can be solved in
`O*(2^n)` time. This package gives a partial advance: an exact
**`O*((1 + sqrt(2))^n)` time, `O*(2^n)` space algorithm**, including recovery
of an optimal tree, improving the reported `O*((1 + sqrt(3))^n)` bound.
The original `2^n` target remains open.

The method applies classical weighted set-partition inclusion–exclusion to
the rooted-triplet component recurrence. The claimed contribution is this
application, its exponential bound, and its exact implementation and proof
package. It does not claim that inclusion–exclusion itself is new.

## Deliverables

- [Draft paper](docs/paper.pdf) and [LaTeX source](docs/paper.tex).
- [Lean library](lean/MinRSIE/Main.lean), with concrete integer polynomials and
  finite block families; no admitted implementation or Solution proofs.
- [Independent Palomar Challenge](lean/palomar/MinRSIE/Challenge.lean),
  [Solution](lean/palomar/MinRSIE/Solution.lean),
  [Comparator configuration](lean/palomar/MinRSIE/comparator.json), and
  [v0.4 metadata](lean/palomar/MinRSIE/formalization.yaml).
- [Exact reference implementation](checks/minrs.py) and
  [independent validation](checks/verify.py).
- [Statement correspondence](docs/theorem-map.md),
  [research ledger](docs/research-ledger.md), and reproducible submission archive.

## Result and model boundary

At a subset `S`, let `c(S)` count the non-singleton Aho components. Grouping
these components into root children is a weighted set-partition problem.
The local polynomial calculation takes `poly(n) * 2^c(S)` time. Since every
component uses at least two taxa,

`sum_{S subset L} 2^c(S) <= (1 + sqrt(2))^n`.

The signed polynomial is proved equal to a sum over actual covering tuples.
Encoding a block by the exponent `(N+1)*size + cost` makes coefficients at
degree `(N+1)*c + q`, for `q <= N`, count exact partitions of cost `q`.
The proof supports arbitrary slot-specific families, arbitrary nonnegative
integer costs, arbitrary natural cap `N`, and arbitrary numbers of slots.

The formal model is the **component-partition formulation**. Its equivalence
with rooted trees is published background from Semple (2003), Corollary 3.3,
and Jansson–Rajaby–Sung (2018), Lemmas 1–2; it is not formalized again here.
The source proof covers every numbered finite-algebra theorem in the paper.
The bit-operation analysis and Python execution are not a Lean machine-cost
formalization. These distinctions are also stated in the paper and metadata.

The proper-child condition is essential: the complete set of non-singleton
components may form one child if singleton taxa remain. The printed 2018
pseudocode omits this possibility. On its own seven-taxon motivating example,
the literal printed recurrence returns 3 internal nodes; the optimum is 2.
Our checker reproduces this boundary issue. We make no assertion about the
authors' released software.

## Run the algorithm and checks

Python 3.10+ and its standard library are sufficient:

```sh
python3 checks/minrs.py --example
python3 checks/minrs.py input.json
python3 checks/verify.py
python3 lean/scripts/sync_challenge_defs.py --check
python3 scripts/check_package.py
python3 scripts/package.py
```

Input JSON has `taxa`, a list of distinct labels, and `triplets`, a list of
three-label arrays `[a,b,c]` meaning `ab|c`. The program returns inconsistency
or the optimum internal-node count and a Newick witness. For the seven-taxon
example it returns `(a,(b,c,d,e,f,g));` with two internal nodes.

The exact validation passed:

| Check | Coverage |
|---|---:|
| Generic slot-dependent polynomial versus direct tuple enumeration | 300 cases |
| Every rooted-triplet input on at most four taxa | 4,106 inputs |
| Additional inputs on five to seven taxa | 232 inputs |
| Largest independently enumerated tree space | 39,208 seven-taxon trees |
| Returned witnesses | Leaf sets, triplet display, and objective checked |

These computations validate the prototype; the algebraic argument applies to
arbitrary finite input sizes. The implementation favors transparency over
constant-factor performance, so no practical speedup is claimed.

## Verification and Palomar status

**Source-reviewed, uncompiled Lean draft.** Lean compilation, the axiom audit,
Comparator, and NanoDa have not been run. The implementation and Solution
contain no `sorry`, `admit`, or new axioms. Nine placeholders occur deliberately
in the independent Challenge. All nine Challenge/Solution signatures and shared
definitions are checked for exact source agreement.

Lean is pinned to `v4.37.0-rc1`; Mathlib is locked by the copied dependency
manifest to `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. The following are the
remaining machine checks, not commands already claimed to have succeeded:

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/MinRSIE/comparator.json
```

The archive includes the manuscript, license, project and dependency files,
Challenge/Solution, metadata, reproducible checks, and a hash manifest. It is
prepared for submission, not submitted or accepted. Its entry project path is
`lean`. The metadata describes the uncompiled state explicitly.

## References and attribution

- Jansson, Lemence, Lingas (2012), [original question](https://doi.org/10.1137/100811489).
- Jansson, Rajaby, Sung (2018), [component dynamic program and reported bound](https://doi.org/10.3934/medsci.2018.2.181).
- Semple (2003), [rooted-tree component characterization](https://doi.org/10.1016/S0166-218X(02)00250-0).
- Björklund, Husfeldt, Koivisto (2009), [weighted set partitioning by inclusion–exclusion](https://doi.org/10.1137/070683933).

The-Anh Vu-Le directed the investigation. OpenAI Codex agents developed and
source-reviewed the mathematics, code, and draft. No human specialist review
or novelty certification is claimed. License: Apache-2.0, included here.
