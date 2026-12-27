# Reconstructing binary normal networks from rooted triples in the presence of near-stacks

[Manuscript](docs/paper.pdf) · [TeX](docs/paper.tex) · [Source and prior work](SOURCE_AUDIT.md) · [Proof map](docs/FORMALIZATION.md)

This draft proves [Francis and Semple's Conjecture 1.4](https://doi.org/10.1007/s00285-026-02483-2) for `francis2026.1`. Binary normal networks on the same leaf set without near-sibling reticulations display the same rooted triples exactly when they are isomorphic by a map fixing all leaves. The theorem allows arbitrary near-stacks.

The proof computes a candidate visibility set from the triples. A test using a single representative detects an oriented reticulated cherry. A rigidity lemma rules out a false pair when a reticulation lies immediately above the putative cherry parent. The reduction stays in the class and the visibility set determines how to undo it. The [graph theorem](lean/NearStack/Embedding.lean) uses embedded subdivisions. The [switching theorem](lean/NearStack/Equivalence.lean) uses clusters.

## Reconstruct a network

Run the [solver](checks/recognition.py) with Python 3.10 or later from this folder.

```sh
python3 -B checks/recognition.py checks/recognition_example.json
```

The input gives `labels`, a nonempty array of distinct nonnegative integers, and `triples`, the complete set of displayed triples. A row `[a,b,c]` means that the close pair is `a,b` and the outgroup is `c`. The output gives a root and directed edges with negative identifiers for internal vertices. A failed test or a mismatch with the final triple table gives an error. The reconstruction algorithm takes $O(n^5)$ time and $O(n^3)$ space with constant-time triple lookup.

## Verification

```sh
python3 -B checks/decision.py
python3 -B checks/recognition.py --through 9
python3 -B checks/verify.py --through 10
python3 -B checks/sync_palomar.py --check
python3 -B checks/package_submission.py
sha256sum -c MANIFEST.sha256
```

The decision check includes impossible inputs. The reconstruction check compares the algorithm with switchings and verifies the recovered isomorphism. The ten-leaf census tests every minimizing relabelling and can use substantial time and memory. The proof of injectivity applies to arbitrary finite leaf sets independently of the census.

[Lean replay instructions](docs/FORMALIZATION.md) · [Source archive](submission/palomar-submission.tar.gz) · [Checksum](submission/SHA256SUMS) · [Comparator configuration](lean/palomar/NearStack/comparator.json)
