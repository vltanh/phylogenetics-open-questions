# Integer fingerprints for phylogenetic path-multiplicity distances

**Question:** [`asano2012.3`](https://github.com/vltanh/phylogenetics-open-questions/blob/main/questions.tsv), the μ-distance part of Asano et al.'s 2012 question about extending faster network comparison. The tripartition part remains open here.

**Result:** an implementable randomized algorithm evaluates exact integer fingerprints directly on the network, avoiding a full path-count vector at every vertex. For two networks with **M vertices and E edges in total**, t independent fingerprints with weights in `0,…,Q−1` give an output that:

* always underestimates or equals the true multiset μ-distance;
* equals the true distance with probability at least `1 − binomial(M,2)/Q^t`;
* can only increase when more fingerprint coordinates are retained;
* uses exactly `tE` edge additions in its fingerprint sweeps.

The proof works for **every finite simple directed acyclic graph with optional vertex marks**, including repeated marks and marks at internal vertices. Ordinary phylogenetic networks are the leaf-marked specialization. It does not establish that μ-distance distinguishes every network class.

The arithmetic uses **integers, without modular reduction**. It therefore has no hidden characteristic assumption or upper bound on path multiplicities. Let `P` be the largest total number of marked paths from a vertex, `B=max(1,ceil(log2(P+1)))`, and `Q=2^b`. The numerical bit cost is

`O(t(E + M log(2+M))(B+b) + tdb)`,

where d is the number of target marks. For nonempty combined input, this is arithmetic-bit accounting on an indexed RAM, with unit-cost addressing/index arithmetic. It includes scalar initialization and deterministic comparison sorting. Stored fingerprint integers occupy `O(tM(B+b))` bits, in addition to the graph and random weights. An optional all-one sweep measures P. There is no claim of a uniform bit-complexity improvement in every parameter regime.

## Contents

| File | Purpose |
| --- | --- |
| [docs/paper.pdf](docs/paper.pdf), [docs/paper.tex](docs/paper.tex) | Complete draft paper and source |
| [algorithm.py](algorithm.py), [example.json](example.json) | Standalone implementation and runnable example |
| [checks/verify.py](checks/verify.py), [checks/results.json](checks/results.json) | Independent exact checks and observed results |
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
python algorithm.py example.json --bits 4 --error 1/1000000 --seed 17 --trajectory
python checks/verify.py
python lean/scripts/sync_palomar.py
python checks/package_check.py
```

The example's exact μ-distance is **4**. With 4-bit weights, the requested error `1/1000000` selects seven rounds and 77 edge additions; the rigorous failure bound is `33/134217728`. The recorded seeded demonstration returns 4 at every refinement stage. The default uses independent random bits from `secrets.randbits`; `--seed` is for reproducible demonstrations, not a mathematical guarantee about a pseudorandom generator.

Input contains `first` and `second`, each with a `nodes` array of objects `{ "id": "…", "children": ["…"], "mark": "…" }`. Omit `mark` at unmarked vertices. The default validates rooted networks with exactly one mark per leaf, no marked internal vertices, and the same set of distinct leaf marks in both inputs. Use `--mode marked` for arbitrary marked DAGs, including empty graphs. Node order in the input is arbitrary; the parser obtains a sink-first topological order and rejects cycles, missing vertices, duplicate identifiers and parallel edges. The theorem applies to the resulting finite graph; parser correctness is checked experimentally, not formalized. `--trajectory` additionally sorts every coordinate prefix, which incurs extra work beyond the paper's final-output cost.

## Status

The paper's **23 formal targets** have matching Challenge and Solution statement text, and the Challenge contains an independent synchronized copy of the concrete definitions. The proof library and Solution have no admission placeholders or added axioms. The deliberate proof holes occur only in the independent Challenge.

**Lean elaboration, kernel checking, Comparator and NanoDa have not been run**, as compilation was excluded from the requested workflow. These are mathematically and source-reviewed draft proof scripts, not kernel-verified proofs. The supplied audit and package commands are ready for that next stage. Python checks, synchronization checks, metadata schema validation and PDF rendering are separate checks and do not substitute for kernel checking.

The path recurrence and universal linear hashing are established ideas, credited in the paper. This draft develops their concrete integer-DAG combination, one-sided finite error guarantee, multiplicity treatment, refinement property and bit accounting. The prior-work search found no duplicate of this particular algorithm, but it does not certify historical priority. It is a **partial randomized answer** to the original question, pending specialist review; it is not a deterministic or Las Vegas algorithm, a completed answer about tripartitions, or an accepted Palomar submission.
