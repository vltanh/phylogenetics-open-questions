# Guide-tree progressive alignment of two partial-order MSAs

**Question:** [lee2002.2](../../../questions/lee2002.2.json)

**Outcome:** Published resolution

Lee, Grasso and Sharlow align an input sequence to the growing partial-order MSA (PO-MSA) in their original implementation. The discussion identifies the effect of sequence insertion order. The future-work section proposes a guide tree to select cluster merges and explicitly calls for aligning two PO-MSAs at each merge. [Lee, Grasso and Sharlow (2002), pp. 461 and 463](https://doi.org/10.1093/bioinformatics/18.3.452)

## Published algorithm

Grasso and Lee's sequel gives the proposed algorithm. In Eq. (1), a dynamic programming cell corresponds to a pair of nodes, one from each DAG. The diagonal move considers every pair of immediate predecessors, adding the substitution score of the two current nodes. The two gap moves advance through one DAG while holding the other node fixed. Topological sweeps ensure the three types of predecessor cells have already been evaluated. Traceback provides the graph-node correspondence for the merger. The global mode considers possible graph starts and ends on both sides. Exactness here concerns a best pair of graph paths under the scoring recurrence. Such paths may recombine parts of the original sequence paths. The truncated non-affine gap implementation uses a heuristic because it discards competing scores with different gap lengths. [Grasso and Lee (2004), “The PO–PO alignment algorithm,” Eq. (1), and “Global PO–PO alignment scoring” and “Truncated gap penalties,” pp. 1548–1549](https://doi.org/10.1093/bioinformatics/bth126)

Each leaf starts as a single-sequence graph. Figure 1 and the overview show the two child PO-MSAs being aligned and fused at each internal node. The paper uses Kruskal-style single-linkage clustering of pairwise similarities to construct the guide tree. The input FASTA order no longer prescribes the merge schedule. The result still depends on the guide tree, scoring and tie choices. The authors compare iterative and progressive modes in Figure 3, including iterative and progressive runs with the same global scoring and truncated penalties. Each child graph retains its original sequence paths through the dynamic programming step. [Grasso and Lee (2004), Figure 1, Algorithm, pp. 1547–1548, and Results, pp. 1550–1551, Figure 3](https://doi.org/10.1093/bioinformatics/bth126)

## Archived implementation check

The POA V2 source reads two alignments with `-read_msa` and `-read_msa2` and accepts sequences plus explicit pair scores with `-do_progressive` and `-read_pairscores`. In `buildup_lpo.c`, `read_seqpair_scorefile` sorts scores in descending order. `buildup_progressive_lpo` skips pairs already in the same cluster and calls `buildup_pairwise_lpo` on two current graphs. This is the paper's single-linkage procedure. The help string in `main.c` calls it neighbor joining, which describes a different procedure. The two-graph alignment routine is `align_lpo_po` in `align_lpo_po2.c`. [POA V2 upstream source, SHA-256 d98d8251af558f442d909a6527694825ef6f79881b7636cad4925792559092c2](https://deb.debian.org/debian/pool/main/p/poa/poa_2.0+20060928.orig.tar.gz)

A local build of that archive aligned four synthetic sequences, `A=ACDEFG`, `B=ACDEYFG`, `C=AWDEFG`, and `D=AWDEYFG`. The supplied scores for AB, CD, AC, BD, AD and BC were 100, 90, 40, 30, 20 and 10. With `-do_global` and the bundled `blosum80.mat`, both FASTA orders ABCD and DACB merged AB and CD before merging the two groups, as confirmed by the logged cluster sizes and scores. Importing AB and CD separately as two-sequence CLUSTAL alignments, each with a gap before F in the shorter row, exercised the graph-to-graph merger directly. All three runs produced the same labelled aligned rows.

```
A  ACDE-FG
B  ACDEYFG
C  AWDE-FG
D  AWDEYFG
```

The repository's existing [Grasso–Lee branch-profile package](../grasso2004.2-faithful-branch-profiles/SOURCE_NOTES.md) addresses the sequel's separate question about how to score a branching pair of graphs. The sequel itself supplies the PO–PO and progressive algorithms requested here.

Research direction by The-Anh Vu-Le. OpenAI Codex checked the source, compared the algorithm to the original question and ran the archived implementation. Credit for the published algorithm belongs to Grasso and Lee.
