# Distance and HGT reconstruction routes screened

Date: November 29, 2026 (America/Chicago). This is an audit and stopping record, not a claim to have
resolved a listed question. No new question directory or PR was created for
these routes.

The subsequent sparse-dual optimization attempt for NeighborNet is recorded
separately in [neighbor-dual-stopping.md](neighbor-dual-stopping.md). It establishes
constant-size coordinate updates and preserves diagnostic benchmark failures,
but does not claim a generally faster optimizer.

## Repository exclusion check

The parent audit covered current directories, all fetched remote branches,
reachable history, and 286 pull requests (including their bodies). Its scope and base commit are recorded in `research/selection.md`. **willson2006.1** was excluded because
`willson2006.1-robust-tom-completion` already approaches it; **willson2012.1** was
also excluded because two earlier directories approach it. No historical
directory or PR-body match was found for willson2008, phipps2012, or
hendriksen2019.2–.4. The existing hendriksen2019.1 directory was inspected for
overlap: its scope is realization, not the conjectures and grafting question
below. These searches establish the audit scope, not a universal novelty
guarantee.

## Willson 2008: source access prevented model-safe work

Questions **willson2008.1–.5** concern relaxing assumptions A5–A8, hybrid
recognition, nonbinary characters, Markov models, and homoplasy at ordinary
vertices in Stephen J. Willson, *Reconstruction of certain phylogenetic
networks from the genomes at their leaves*, Journal of Theoretical Biology
252 (2008), 338–349, DOI
[10.1016/j.jtbi.2008.02.015](https://doi.org/10.1016/j.jtbi.2008.02.015).

The indexed abstract reports uniqueness under a simple binary inheritance
model, with backmutations at hybrid vertices, and polynomial reconstruction
under additional hypotheses. The original PDF link
`http://www.public.iastate.edu/~swillson/ReconstructNormalHomopap6.pdf` was
identified in the phylogenetic-networks bibliography, but the old host was
unavailable. The current Iowa State faculty site and several migrated-file
paths did not supply the article; the publisher endpoint was also
inaccessible. The exact A5–A8 assumptions were therefore **not recovered**.
No theorem was proposed by silently substituting a different model.

Willson's later *Properties of normal phylogenetic networks* (2010) was
identified as related literature. Its uniqueness characterization under a
simple inheritance model is not, on the evidence inspected, a verified
resolution of all five 2008 questions. Literature status remains unconfirmed.

## Phipps–Bereg 2012: algorithm unavailable

Questions **phipps2012.1–.5** concern minimum-face COOP metric realizations,
hardness, optimality certificates, correctness of Algorithm A2, and
conversion to split networks. Primary reference: Phipps and Bereg,
*Optimizing Phylogenetic Networks for Circular Split Systems*, IEEE/ACM
Transactions on Computational Biology and Bioinformatics 9 (2012), 535–547,
DOI [10.1109/TCBB.2011.109](https://doi.org/10.1109/TCBB.2011.109).

The primary author publication list
[Bereg's papers](https://personal.utdallas.edu/~besp/papers1.html) confirms
the reference. The publisher endpoint is
[IEEE document 5963638](https://ieeexplore.ieee.org/document/5963638/).
Only the abstract was retrieved: it describes one-face conditions and a
heuristic for realizations with few faces. The original software site
`http://www.utdallas.edu/~sxb027100/PhippsNetwork/` and its migrated personal
site counterpart were unavailable. A related 2011 dissertation,
*Planar phylogenetic network optimization*, was identified but its full text
was not obtained. A2 itself and its precise invariants were **not read**;
correctness or a counterexample would therefore be premature. No claim that
the literature has or has not solved the questions is made.

## Hendriksen–Francis 2019: model read; no completed result

Questions **hendriksen2019.2–.4** were investigated using the full primary
paper [*Tree-metrizable HGT networks*, arXiv:1908.08647](https://arxiv.org/abs/1908.08647)
([PDF](https://arxiv.org/pdf/1908.08647)), published as DOI
[10.1016/j.mbs.2019.108283](https://doi.org/10.1016/j.mbs.2019.108283).
The model has a distinguished underlying rooted tree, horizontal arcs at
equal time, positive tree-edge lengths, zero horizontal lengths, and
independent positive inheritance probabilities. Tree-metrizability is
existential over these parameters.

* **.2 (grafting):** characterize which tree-metrizable networks can be
  grafted onto an arbitrary tree while retaining tree-metrizability. The
  source proves this for enhanced caterpillar networks (Theorem 6.7).
  For a *fixed weighted* network, the expected root-to-leaf distance profile
  must extend the expected leaf tree metric by a single attachment point
  and an extra stem. This is the ordinary tree-metric extension condition;
  it does not by itself characterize unweighted HGT topologies or solve
  the existential parameter problem. It was not promoted as a new theorem.
* **.3 (Conjecture 7.1):** bounds cherries in a minimal blob support by
  level, with exceptions. The printed conjecture appears to omit the
  tree-metrizable assumption present in the preceding discussion and
  Theorem 6.5. An answer exploiting that omission would not address the
  intended research question and was not pursued.
* **.4 (Conjecture 7.2):** an n-leaf tree-metrizable minimal blob support
  should have at least n−2 reticulation arcs. The source's quartet
  obstruction rules out a network displaying exactly two unrooted
  quartet topologies on some four leaves; displaying one or three is a
  necessary condition, not a sufficient metric characterization.
  A possible route would establish that n>r+2 forces such an obstructed
  quartet. No proof of that combinatorial implication was found.

Exploratory enumeration of one proposed cubic generator (K4 with a leaf
on each subdivided edge) found no temporal HGT orientations under the
particular generator construction. This is neither an exhaustive search
over level-three networks nor evidence proving the conjecture. The draft
enumerator was kept as temporary analysis only. Broad title/conjecture and
quartet searches found no primary subsequent solution, but the search
cannot justify a definitive literature-unsolved claim.

## Additional modern route screened

Bordewich–Semple–Tokac, *Constructing Tree-Child Networks from Distance
Matrices*, DOI [10.1007/s00453-017-0320-6](https://doi.org/10.1007/s00453-017-0320-6),
was read through its primary [author PDF](https://www.math.canterbury.ac.nz/~c.semple/papers/BST17.pdf).
The generic stack-free reconstruction conjecture, necessity of paired
reticulation weights, and updating multisets after a two-reticulation
cherry remain potential directions. A proposed weakening of genericity
in Lemma 5 would only replace a sufficient no-collision hypothesis by a
targeted no-collision hypothesis; it would not settle generic stack-free
reconstruction. No result was claimed and this route was not selected.

## Stopping decision

The older routes were blocked by missing primary models; the HGT and
stack-free routes had no completed proof with substantial scope. To
prioritize throughput and correctness, this investigation was parked and
effort redirected to an independent source-level audit of the concrete
NeighborNet matrix and NNLS certificate formalizations. None of the above
questions should be marked Claimed, solved, or partially solved by this
screening record.

---

# Triplet reconstruction screening, 29 November 2026

Repository inspected at main commit `0960bcc7ac47dc7e28b8be676aaefecac5665507`,
including all fetched remote branch histories, not only the checkout.

| Question | Repository/literature finding | Decision |
|---|---|---|
| `willson2012.1` | History contains extensive `willson2012.1-hybrid-indegree` and `willson2012.1-multiparent-distance-fibres` projects. | Excluded as previously worked. |
| `vaniersel2011.6` | No matching question directory/history found. The original question asks unrestricted recognition of reflective triplet sets. The fixed-level version is already polynomial in van Iersel–Kelk (2011), as explicitly proved in the source paper and van Iersel's thesis, §4.8. | Parked. No valid new characterization or complexity proof established. |
| `vaniersel2009.11` | Same fixed-level reflection results answer the bounded-level part; unrestricted reflection remains beyond the checked result. | Parked, not represented as newly solved. |
| `vaniersel2009.12`, `to2009.2`, `to2009.6`, `habib2012.5` | No matching question paths found. Dense/fixed-level algorithms are known. Enumeration of completions parameterized by missing triples would be elementary and does not establish a substantial new result. | Parked. |
| `byrka2010.1` | Existing commit `7188b47f` adds a full-triplet generator dynamic program. | Excluded as previously worked. |
| `gambette2017-challenge.2` | No matching history found. The source excludes cycles of length three, proves saturation plus 4-outwards sufficient for uniqueness under inclusion, and asks necessity. Joining rigid gall components under an isolated ordinary branch is a possible counterexample route, but no proof was established. | Parked as an unproved idea. |

Primary sources checked:

- van Iersel and Kelk, *Constructing the Simplest Possible Phylogenetic Network from Triplets*, Algorithmica 60 (2011), 207–235. DOI: <https://doi.org/10.1007/s00453-009-9333-0>. Author manuscript: <https://pure.tue.nl/ws/files/3731025/1546227192628.pdf>.
- van Iersel, *Algorithms, Haplotypes and Phylogenetic Networks*, thesis, §4.8: <https://ir.cwi.nl/pub/17418/17418B.pdf>.
- Willson, *Tree-average distances on certain phylogenetic networks have their weights uniquely determined*, Algorithms for Molecular Biology 7:13 (2012): <https://doi.org/10.1186/1748-7188-7-13>.
- Gambette, Huber and Kelk, *On the challenge of reconstructing level-1 phylogenetic networks from triplets and clusters*, J. Math. Biol. 74 (2017), 1729–1751: <https://doi.org/10.1007/s00285-016-1068-3>, especially definitions and §8.

Searches included exact question identifiers in all git history and paths, exact
phrases “reflective triplet set”, “reflective triplet complexity”, “triplet sets
reflected NP”, and source-paper follow-up references. These searches did not
establish a new theorem. Work was redirected to the independently derived exact
spectral conditioning result for `neighbor-net.1`.
