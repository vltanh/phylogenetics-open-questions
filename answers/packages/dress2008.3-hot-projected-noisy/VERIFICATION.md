# Verification

`python checks/verify.py` checks 49 binary and 81 four-state shuffle histograms against independent permutation enumeration. It checks 882 binary and multistate optimization cases against exhaustive subcolumn search, including the exact strict-tail score and the size optimum at the tested thresholds. One hundred synthetic alignment pairs are checked for exact pair credit, row order, input swap equivalence, and invariance under rotations and reflection of the circle.

A 24-row witness has no identical whole columns and retains 264 shared pairs. A 12-row witness retains 55 pairs in a largest 11-row subcolumn at score 4/5. The full class has score zero.

The paper was built with Tectonic. The Palomar metadata, declaration list, pinned manifest, and archive were checked statically. All seven Lean theorem proofs are unfinished. Lean and Comparator were deferred.
