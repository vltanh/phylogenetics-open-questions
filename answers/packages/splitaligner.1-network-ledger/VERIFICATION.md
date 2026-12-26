# Verification

Run these commands at the package root.

    python checks/verify.py
    python code/project.py examples/two-galls.json examples/four-taxon-gene.json
    sha256sum -c palomar-source.sha256

The exact checker enumerates full switchings, computes vertex partitions by traversing the switched trees, and finds bridges by removing each arc. It compares coordinate state probabilities, split marginals, RF distributions and exact topology probabilities with the local calculation. The two-gall example has a fixed quartet even though the number of witnesses varies with the parental choices. [Recorded results](checks/results.json)

For the native tree replay, build SplitAligner Fast at `8f2a3f2c0d42b6eac960f83ce877a1f5f3754a5d`. The fixtures compare recovered and unrecovered fused groups in its `composites.jsonl` export with the adapter tree limit. [Pinned native source](https://github.com/wujiaqi06/SplitAligner/tree/8f2a3f2c0d42b6eac960f83ce877a1f5f3754a5d/fast)

    python checks/verify.py --native-splitaligner /path/to/splitalignerfast --scratch /path/to/scratch

From the Lean directory, run `lake build` and `lake env lean scripts/Audit.lean`. The Comparator configuration lists the finite cut and ledger declarations.
