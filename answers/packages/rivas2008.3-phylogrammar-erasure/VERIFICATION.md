# Verification

Run from this directory with Python 3.10 or later.

    python -B checks/verify.py

The standard-library reference checks 13 exact tree emission masses,
16 multitrack right-linear and general chart comparisons, 31 nested
probability enclosures against derivation enumeration, and 5 nested
derivative comparisons against bounded derivations. It verifies 20
closed-form endpoint indel count identities. One joint EM step on
five synthetic words increases likelihood by a factor of approximately
2.49. [Recorded output](checks/results.json)

The PDF is built from the included manuscript. Six Lean theorem
signatures match between Challenge and Solution. Six proof bodies
are unfinished. Lean and Comparator execution are deferred.
The exact source checks, Python results, archive integrity, and
catalogue status are distinct from formal proof verification.
