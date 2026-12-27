# Verification

Run from this package directory with Python 3.10 or newer.

```sh
python checks/verify.py
python checks/build_archive.py
sha256sum -c palomar-source.sha256
```

The deterministic examples use synthetic labeled networks. The verifier enumerates all directed paths independently of the reference's postorder vector recurrence and directly computes multiset symmetric difference for 50 synthetic weighted median profiles and 16,460 candidate completions. It checks 350 input path-vector multisets, validates generated candidates as rooted binary networks, and reproduces the six-taxon nested counterexample. Expected counts appear in [results.json](checks/results.json).

The manuscript gives the graph interpretation, fixed-entry and unique-owner lemmas, exact loss and dynamic program, and nested loss counterexample. [Model.lean](lean/EdgeMuConsensus/Model.lean) contains finite tagged-key and weighted-profile abstractions underlying the path counts, multiplicity and list recurrence. The Lean draft states seven mathematical targets. The graph translation, explicit path enumeration, and machine-time bound are handled in the paper and Python checks. The Challenge and Solution target statements match as source text. All seven Solution proofs remain unfinished.

The Lake toolchain and immutable dependency revisions are pinned. Lean elaboration and Comparator were deferred. The archive is a standalone copy of the draft and includes the relevant paper, source, metadata and runnable checks.
