# Enumerating legal minimal separators with missing character data

[Paper](docs/paper.pdf) · [TeX](docs/paper.tex) · [Sources](docs/SOURCE_AUDIT.md) · [Formalization](docs/FORMALIZATION.md) · [Local checks](SUBMISSION.md)

**Claimed** for [gusfield2010.2](../../../questions/gusfield2010.2.json). Gusfield's complete-data running time cannot hold for explicit enumeration with unrestricted missing entries. If every column has at most `h` missing entries, the legal minimal separators smaller than the column count can be listed in `O(2^(k+h) n m²)` time for `n` taxa, `m` characters and up to `k` states per character.

## Why the list can be large

For each positive `r`, a connected partition-intersection graph from a compatible binary matrix has `2^r + 1` minimal separators of the states of a single character. All are legal and smaller than the number of characters. The matrix has `2r + 2` columns and `5r + 2` distinct rows observing two characters each. Both states occur in every column. Filling missing entries by zero gives a perfect phylogeny on a star.

The branch choices give exactly `2^r` minimal separators of a pair of zero states. Each choice extends to an inclusion-minimal parallel family separating every same-character pair. Among these choices the number of ordered crossing pairs is `4^r + 2^r - 2·3^r`. The obstruction concerns explicit output. Other representations and smaller programs that avoid listing the family remain possible.

## Enumerate a matrix

```sh
python3 -B checks/separators.py checks/example.json
python3 -B checks/separators.py checks/example.json --max-size 1
```

The [example](checks/example.json) has a single branch. Each row is a taxon, each column a character, each state a nonnegative integer and each missing entry `null`. The [program](checks/separators.py) accepts nonempty rectangular matrices. It outputs a list of separators, each a list of pairs `[column, state]` with zero-based column indices. The optional inclusive size limit must be below the column count.

A column groups equal observed states and assigns each missing entry its own block. Every small separator is the set of states split by some binary assignment to the blocks of a column. For a cutoff `b`, it suffices to process any `b+1` columns. The program takes those with fewest blocks and tests candidates by traversing surviving state vertices through taxon rows.

## Verification

**AI reviewed and Lean verified.** The [proof map](docs/FORMALIZATION.md) details the exact enumeration predicate, the combinatorial bounds, the star witness and the crossing and coverage proofs. The [dense construction](variants/gusfield2010.2-dense-missing-data-separators/README.md) studies a separate family with small fractions of missing entries.
