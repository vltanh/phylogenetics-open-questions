# Verification

Run from this directory with Python 3.10 or newer.

```sh
python checks/verify.py
python checks/build_archive.py
sha256sum -c palomar-source.sha256
```

The deterministic verification uses exact rational arithmetic and synthetic inputs. It independently enumerates possible root locations for 8,528 template assignments across 192 profiles, including 259 assignments with several root locations. It compares with the partition function and every template marginal for 864 choices of reference root. It checks 732 sets of strict-majority predicates on feasible profiles.

The level-2 test enumerates all binary edge orientations and enforces acyclicity and the leaf degrees. It covers nine assignments, finds 44 root orientations and compares 88 full-network clade multisets against the port signatures. It checks the half-threshold counterexample and the exact (2/7) conditioned support of each incompatible local mode. The expected counters are in [results.json](checks/results.json).

The draft Lean source gives the abstract routing and entry-port model, unique canonical centre, owner partition, side-message product, multiaffine marginal operation, strict-majority subtree intersection and the finite loss/count witness. The paper proves the graph interpretation of routing, port masks and hybrid signatures. Linear operation counts, executable reverse-mode traversal and graph realizations are handled in the paper and Python. Challenge and Solution statements match as source text and the seven Solution proofs are unfinished.

The standalone archive contains the manuscript, exact reference and checks, pinned Lean source and Palomar metadata. Lean and Comparator were deferred. The static checks do not establish elaboration or kernel verification.
