# Certifying the peak of a likelihood island after a ratchet search

This research draft addresses `morrison2007.2`. Given a fixed likelihood cutoff and a tree returned by a ratchet search, it audits the maximum likelihood within the tree's SPR island. Certified score intervals give sharp bounds on certain and possible island members, peak score and candidate loss. F81 matrix envelopes bound the continuous branch-length profile, and a tree dynamic program gives exact individual site optima at fixed stationary frequencies. A mathematical extension covers arbitrary fixed positive-rate reversible generators with finitely many fixed rate categories.

The [manuscript](docs/paper.pdf) includes proofs and scope. The [source audit](SOURCE_AUDIT.md) distinguishes related published methods and the earlier catalogue draft about capped ratchet ascent. Branch and topology searches may still be expensive. Integration with RAxML or TreeFinder and performance on empirical alignments remain untested.

Run the exact-arithmetic reference checks with Python 3.10 or later.

```sh
python checks/verify.py
```

The code uses unrooted binary trees, independent equally modelled sites with nonnegative integer weights, positive fixed state frequencies and missing observations. For each topology, a full branch cube is considered. Given exact score intervals, the island audit also works with alternate rearrangement and likelihood callbacks.

The draft Lean pins Lean 4.37.0-rc1 and Mathlib commit `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. All six theorem proofs are explicit placeholders. Lean and Comparator compilation were deferred. The targets express the abstract graph audit, finite likelihood polynomial, F81 bounds, corner optimum and cut dynamic program. The explicit unrooted SPR traversal, matrix-exponential extension and correspondence between the finite graph and recursive tree presentations are covered in the manuscript and implementation where indicated.

The [standalone Palomar source archive](submission/palomar-submission.tar.gz) includes the manuscript, exact checks, Lean pins and metadata. Verify it against [SHA256SUMS](submission/SHA256SUMS). Regenerate with `python checks/sync_palomar.py` followed by `python checks/package_submission.py`.

David A. Morrison posed the question. The-Anh Vu-Le directed the catalogue work. OpenAI Codex developed the derivation, checks, manuscript and draft Lean. This contribution is an unreviewed draft.
