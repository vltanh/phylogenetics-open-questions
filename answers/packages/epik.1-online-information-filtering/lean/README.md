# Lean proof draft — conditional formalization

The core `OnlineMI` module proves finite suffix probability-product bounds and certified pruning with an explicit `BoundCertificate` record. `BoundCertificate.sound` is a **proof obligation**, not an asserted theorem about EPIK's actual logarithmic MI function. The mathematical paper proves that the EPIK functional satisfies the vertex/group bounds, but the Lean development does not yet formalize the analytic convexity/entropy argument or the best-first heap's refinement. Research result Claimed; formal status Partial.

`lean/scripts_sync.py` mechanically constructs an independent Challenge and Solution. Challenge holes are intentional. The Solution duplicates canonical proof sources using independent Challenge definitions. **Not compiled**; source synchronization is not kernel verification.
