# Sharp side-count tests for shortest-distance reconstruction

**Claimed for vaniersel2020.3**, with a dependency on the earlier repository proof for networks with two-attachment blobs. A predicate on the sorted numbers of cut edges incident to the three sides of each rank-two blob guarantees reconstruction of every admitted network exactly when it excludes (1,1,1), (0,1,2) and (0,1,3). Competitors may have any side counts. Two sides with at least two ports each are sufficient. [Manuscript](docs/paper.pdf) · [TeX source](docs/paper.tex)

An ambiguous six-taxon graph has one central rank-two blob with three singly occupied sides. Each of its three possible pendant reductions puts one leaf on each of the two nonattachment sides. The exclusion of the pendant form (k,0,0,0) by itself therefore fails. In both indistinguishable networks, the distance within each designated leaf pair is three and every cross distance is eight.

## Relation to previous work

The 2020 source asks for an individual network characterization and proposes a sufficient side condition. Huber and colleagues gave the individual criterion for networks without two-port blobs. The previous repository manuscript transfers that criterion to unrestricted level-two networks by recovering each suppressed diamond count. This package adds the sharp classification of all local side-count tests and identifies the boundary of the proposed pendant-form condition. The sharp witness gadgets specialize Huber et al.’s published alt-path examples. [Original source, p. 28](https://doi.org/10.1016/j.aam.2020.102075) · [Published reduced theorem](https://doi.org/10.1016/j.dam.2021.09.026) · [Previous manuscript and source audit](https://github.com/vltanh/phylogenetics-open-questions/tree/2b251263fd852bebe337fac1150d232635b4c5f3/answers/packages/huber2022.3-macaron-suppression)

## Reproduction

Run the following in the package directory.

```sh
python -B checks/witnesses.py
```

The checker verifies twelve pairs of literal graphs by computing their shortest matrices, all bridge components, side profiles and a label-preserving isomorphism obstruction. The [standalone Lake project](lean/lakefile.toml) contains five explicit proof gaps. Lean compilation and the comparator were deferred. [Source bridge and check record](docs/AUDIT.md) · [Palomar configuration](lean/palomar/SideProfiles/comparator.json)

The Formal Phylogenetics project provided the question and earlier manuscript. OpenAI Codex (GPT-6) developed this paper, executable calculations and draft Lean statements. Human mathematical review is pending.
