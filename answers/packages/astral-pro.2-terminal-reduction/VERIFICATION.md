# Verification

Run `python -B checks/verify.py` and compare with [results.json](checks/results.json).

The checker compares root costs and exact quartet class maps under pendant expansions of labelled core genealogies. It tests mixed moments against independent Yule calculations and uses explicit geometric sums with controlled tails for weighted presence.

The Lean model uses the tree, rooting and quartet definitions of the pinned #1189 source. Its interface requires the good event to contain at least one ancestral copy. This supplies the second moment bound for the lower envelope. The coupling construction, PGF algorithms and corrected restricted search remain manuscript arguments.
