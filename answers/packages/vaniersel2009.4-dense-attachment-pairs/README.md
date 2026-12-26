# Quintic level-two reconstruction from dense rooted triplets

For a positive input containing at least one rooted triplet on every three taxa, the algorithm constructs a compatible reduced rooted binary network of level at most two or decides that none exists. The manuscript proves a deterministic $O(n^5)$ word-operation bound, an $O_k(n^{3k+1})$ bound for explicit simple level-$k$ enumeration, and a cubic observation-cell lower bound at each fixed level $k\ge 2$.

[Manuscript](docs/paper.pdf) · [Claim map](CLAIM_MAP.md) · [Sources](docs/CREDITS.md)

```sh
python3 -B checks/verify.py
python3 -B checks/example.py --graphs path/to/triplets.txt
python3 -B checks/package.py --check
```

The input file has one triplet per line with the outgroup last. The example command emits a witness arc list, checks its displayed profile by explicit switching, and tries the lower level caps. This independent output check can be exponential in the total reticulation count. The constructor implements cap two and the lower caps. The explicit simple fixed-level enumeration bound is a manuscript result.

The Lean targets cover switching for a two-parent marked leaf, integer rectangle scoring, and concatenation of component intervals. The extracted [source archive](palomar-source.zip) contains [Comparator metadata](lean/palomar/AttachmentPairs/formalization.yaml). The manuscript supplies the network search, complexity and lower-bound proofs. The applicability evidence comes from finite synthetic tables.
