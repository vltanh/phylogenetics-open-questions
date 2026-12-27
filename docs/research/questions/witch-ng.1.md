# Sparse matching for WITCH-NG consensus

A sparse matcher preserves the WITCH-NG traceback, including ties. With linear input enumeration it takes $O(r\log(r+1)+r\log(b+1)+n)$ operations and $O(r+b+n)$ space for $r$ supplied cells, $b$ active columns and query length $n$. On generated fragments of backbone width 960, the median paired speedup was 64.01 times for matching and 1.114 times for the full add command. All recorded alignments match the upstream control byte for byte.

Liu and Warnow ask for a faster consensus dynamic program. The integrated Rust matcher replaces the dense grid with sparse chaining and reproduces the complete assignment under identical aggregated weights and rounding. The end-to-end benchmark includes model training and search. With many profiles the overall speedup can be negligible. Performance depends on support density, hardware and workload.

[Paper](../../../answers/packages/witch-ng.1-sparse-consensus/docs/paper.pdf) · [Proof map](../../../answers/packages/witch-ng.1-sparse-consensus/README.md)
