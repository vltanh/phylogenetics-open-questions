# Small-prime fingerprints for phylogenetic path-multiplicity distances

**Question:** [`asano2012.3`](https://github.com/vltanh/phylogenetics-open-questions/blob/main/questions.tsv), the μ-distance part of Asano et al.'s 2012 question. The tripartition part remains open here.

**Strengthened result:** a practical randomized algorithm computes μ-distance fingerprints directly on the network using **O(log(M+2))-bit scalars**, even when path counts are exponentially large. It chooses a fresh small prime and fresh field weights in each round, without constructing full path-count vectors. For two networks with M vertices and E edges in total, t independent rounds:

* return a deterministic lower bound on the true multiset μ-distance;
* give the exact distance with probability at least `1 − binomial(M,2)/2^t`;
* monotonically improve the lower bound when coordinates are retained;
* perform exactly `tE` additions along graph edges.

This applies to every finite simple marked DAG, including repeated marks, internal marks and empty graphs. It does not extend network-isomorphism guarantees to a new class.

The small-prime guarantee includes **bad-prime control**, not an assumption that unequal integer vectors remain distinct modulo every prime. Each nonzero coordinate difference has at most M distinct prime divisors. A pool of `4M+3` odd primes limits their contribution, and a nonzero field coefficient gives the usual `1/p` collision bound. The resulting mixed-prime collision probability is at most one half per round.

The pool can be chosen below the explicit bound

`64 × (M+1) × bit_length(M+1)`.

The draft Lean development derives this from Mathlib's elementary Chebyshev bound, instantiates the binary-length parameter, and proves existence of the finite prime pool. A doubling Eratosthenes sieve constructs the pool with quasilinear indexed preprocessing; the immutable result is cached. Given the pool, arithmetic-bit work is `O(t(E + M log(2+M)) log(M+2))`, with `O(tM log(M+2))` fingerprint bits. Random-weight generation uses `O(t(d+1) log(M+2))` expected random bits. These bounds explicitly use unit-cost graph/index addressing; charging numerical index operations adds their bit cost. No full machine-cost or extracted-code proof is claimed.

The **original exact-integer method remains available and remains the default**. It uses weights in `0,…,Q−1`, error `binomial(M,2)/Q^t`, and arithmetic-bit cost `O(t(E+M log(2+M))(B+b)+tdb)`, where `Q=2^b` and `B=max(1,ceil(log2(P+1)))` for the largest total marked-path count P. It can be preferable when path counts are modest. The modular method removes this path-count bit-width dependence at the cost of additional coordinates. Neither method gives a deterministic equality certificate.

## Contents

| File | Purpose |
| --- | --- |
| [docs/paper.pdf](docs/paper.pdf), [docs/paper.tex](docs/paper.tex) | Complete draft paper and source |
| [algorithm.py](algorithm.py), [example.json](example.json) | Standalone implementation and runnable example |
| [checks/verify.py](checks/verify.py), [checks/modular_verify.py](checks/modular_verify.py) | Independent integer and modular checks; saved JSON results alongside |
| [docs/RESEARCH.md](docs/RESEARCH.md) | Prior-work screen, selection decisions, remaining questions |
| [docs/VERIFICATION.md](docs/VERIFICATION.md) | Exact formal boundary and verification status |
| [lean/MuFingerprint](lean/MuFingerprint) | Substantive graph, path, collision and distance proof drafts |
| [lean/palomar/MuFingerprint](lean/palomar/MuFingerprint) | Independent Challenge, Solution, Comparator and metadata |
| [SUBMISSION.md](SUBMISSION.md) | Palomar package instructions |
| [submission.zip](submission.zip), [SHA256SUMS](SHA256SUMS) | Reproducible standalone package and hashes |

## Run

Python 3.10 or newer; the algorithm and mathematical checks use only the standard library.

```sh
python algorithm.py example.json
python algorithm.py example.json --method modular --error 1/1000000 --seed 17
python algorithm.py example.json --bits 4 --error 1/1000000 --seed 17 --trajectory
python checks/verify.py
python checks/modular_verify.py
python lean/scripts/sync_palomar.py
python checks/package_check.py
```

The example's exact μ-distance is **4**. The modular demonstration uses 26 rounds, 51 pool primes (largest 239), eight-bit stored scalars, and error bound `33/33554432 < 10^-6`. A separate 100-diamond check has `2^100` marked paths but only 14-bit modular scalars. For the original method, with 4-bit weights, the requested error `1/1000000` selects seven rounds and 77 edge additions; the rigorous failure bound is `33/134217728`. The recorded seeded demonstration returns 4 at every refinement stage. The default uses independent random bits from `secrets.randbits`; `--seed` is for reproducible demonstrations, not a mathematical guarantee about a pseudorandom generator.

Input contains `first` and `second`, each with a `nodes` array of objects `{ "id": "…", "children": ["…"], "mark": "…" }`. Omit `mark` at unmarked vertices. The default validates rooted networks with exactly one mark per leaf, no marked internal vertices, and the same set of distinct leaf marks in both inputs. Use `--mode marked` for arbitrary marked DAGs, including empty graphs. Node order in the input is arbitrary; the parser obtains a sink-first topological order and rejects cycles, missing vertices, duplicate identifiers and parallel edges. The theorem applies to the resulting finite graph; parser correctness is checked experimentally, not formalized. `--trajectory` additionally sorts every coordinate prefix, which incurs extra work beyond the paper's final-output cost.

## Status

The paper's **40 formal targets** have matching Challenge and Solution statement text, and the Challenge contains an independent synchronized copy of the concrete definitions. The proof library and Solution have no admission placeholders or added axioms. The deliberate proof holes occur only in the independent Challenge.

**Lean elaboration, kernel checking, Comparator and NanoDa have not been run**, as compilation was excluded from the requested workflow. These are mathematically and source-reviewed draft proof scripts, not kernel-verified proofs. The supplied audit and package commands are ready for that next stage. Python checks, synchronization checks, metadata schema validation and PDF rendering are separate checks and do not substitute for kernel checking.

The path recurrence and universal linear hashing are established ideas, credited in the paper. This draft develops concrete integer and small-prime DAG algorithms, rigorous bad-prime and finite-error bounds, a quasilinear explicit prime supply, multiplicity treatment, refinement and bit accounting. The prior-work search found no duplicate of this particular algorithm, but it does not certify historical priority. It is a **partial randomized answer** to the original question, pending specialist review; it is not a deterministic or Las Vegas algorithm, a completed answer about tripartitions, or an accepted Palomar submission.
