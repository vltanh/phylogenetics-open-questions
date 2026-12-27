# Verification

Run `python checks/verify.py` at the package root. The checker compares induced-quartet enumeration with the compressed dynamic program on binary, contracted and missing-taxon fixtures. It also checks the pooled-histogram counterexample and the whole-split criterion. [Recorded results](checks/results.json)

The native replay compares free support and full outputs and resolves the alternative quartet profiles from the coverage and unmatched ledgers. [Pinned native replay](checks/native-results.json)

    python checks/verify.py --native /path/to/splitalignerfast --scratch /path/to/scratch

From the Lean directory, run `lake build` and `lake env lean scripts/Audit.lean`. The Comparator configuration lists the finite ledger and obstruction statements.
