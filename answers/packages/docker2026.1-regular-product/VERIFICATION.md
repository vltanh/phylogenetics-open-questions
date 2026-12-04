# Verification

Run `python checks/verify.py` from the package root and compare its output with [results.json](checks/results.json). The independent checker exhausts raw orientation masks, tests acyclicity and shortcuts by bitset transitive closure, and compares the resulting sets for Cartesian products with the factorwise lifts. It checks the full sets with one source, including products with more than one sink. It also checks explicit cubic-source regular lifts at each degree from 4 through 16 by arc-deletion reachability.

The reference code constructs Cartesian products and preserves the two designated terminal vertices. Its lift and restriction functions expose the proof's correspondence and can check explicit orientation certificates. The checks use only the Python standard library and synthetic graphs.

Run `python checks/build_archive.py` to reproduce the pinned standalone archive and checksum. The PDF was rendered with Tectonic. The draft Lean uses relation paths, arc removal, source and sink predicates, and the Cartesian graph relation. It has nine unfinished proof targets in each of Challenge and Solution. The complexity reduction and its published cubic premise are in the manuscript. Lean and Comparator compilation, elaboration and axiom auditing are deferred.
