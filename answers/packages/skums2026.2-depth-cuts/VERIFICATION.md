# Verification

Run `python checks/verify.py` from the package root and compare its output with [results.json](checks/results.json). The checker verifies two native SDP points exactly with rational arithmetic. It checks every subset at every level for all 315 labeled eight-leaf balanced trees, tests cut-tree fundamental cuts against exhaustive minimum cuts, and compares odd-cut answers with brute-force odd-subset enumeration.

The reference code contains a rational certificate for non-PSD cross-level matrices, the deepest-matching projection, a rational Gomory–Hu separator and the balanced subset formula. It can be called on candidates from an SDP solver. The package uses synthetic matrices and contains no solver integration or timing comparison.

Run `python checks/build_archive.py` to rebuild the standalone source and checksum. The manuscript PDF was rendered with Tectonic. The pinned Lean draft has ten unfinished theorems in each of Challenge and Solution. It models the cross-level PSD identity, native deepest degrees, odd cut conversion, balanced cardinality inequalities and exact witnesses. The manuscript supplies the tree interpretation and relies on the published odd-cut algorithm for separation. Lean and Comparator compilation, elaboration and axiom auditing are deferred.
