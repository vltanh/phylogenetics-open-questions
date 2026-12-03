# Similarity-guided multiple neighbor joining

For `dasilva2005.1`, the draft retains multiple locally short neighbor-joining choices and compares their committed splits. It treats similarity as agreement among tree topologies. The two search modes let users choose how to use that agreement.

- Exact search keeps one record per split set, with a sharp Robinson–Foulds lower bound from every state to a supplied binary reference. A separate lower bound prunes states whose eventual balanced minimum evolution length must exceed a supplied cap.
- A bounded search keeps the lowest-length candidate. Its farthest-first rule achieves at least half the best minimum split distance attainable within each currently eligible frontier. The local source tolerance, a frontier length band and the final score cap remain under user control.

[Paper PDF](docs/paper.pdf) · [TeX](docs/paper.tex) · [Theorem map](docs/theorem-map.tsv) · [Standalone Palomar archive](submission/palomar-submission.tar.gz)

## Source and prior work

Da Silva et al. pp. 529–530 define the local length threshold and note that different join histories can return the same topology. The example on p. 531 uses relative slack 0.0002. The Conclusions on p. 533 ask for similarity in the decision process. Pearson, Robins and Zhang already use split-distance tiers around a leading partial topology, pp. 807–808 and 810. Matsen's Theorem 2 and Algorithm 22 use a sharp completion bound for rooted subtree-prune-and-regraft distance in a different setting with multiple matrices. Davidson and Martín del Campo distinguish join histories from unrooted outputs in their decision-cone analysis. [Da Silva et al.](https://geneticsmr.com/wp-content/uploads/2024/04/4-3-wob03.pdf) · [Pearson et al.](https://doi.org/10.1093/oxfordjournals.molbev.a026165) · [Matsen](https://doi.org/10.1089/cmb.2009.0201) · [Davidson and Martín del Campo](https://arxiv.org/abs/2007.09345)

The all-state PR and repository search covered the stable ID and the names of both NJ variants. Merged PR #562 implements the published GNJ group quotas efficiently and discusses retaining original history records. Open PR #976 ranks distinct output topologies for character-based tree scores. The manuscript cites Buneman for split compatibility, Pauplin for the BME length, and earlier metric dispersion algorithms. [PR #562](https://github.com/vltanh/phylogenetics-open-questions/pull/562) · [PR #976](https://github.com/vltanh/phylogenetics-open-questions/pull/976)

## Run the exact search

Use a JSON square array of symmetric dissimilarities with a zero diagonal. Integer and rational string entries are accepted. Each tree is returned as an unweighted Newick topology labelled `t0`, `t1`, and so on, with a separate exact rational length and list of split masks. Each mask uses the smaller integer of its two complementary sides.

```sh
python3 checks/mnj.py checks/quartet.json --relative 0.0002
python3 checks/mnj.py checks/quartet.json --absolute 2 --max-length 6 --reference 3 --radius 0
python3 checks/mnj.py checks/quartet.json --absolute 2 --beam 2 --beam-slack 1
python3 -B checks/verify.py
```

The checker compares against full history expansion and graph-based scores on 135 small cases. It checks 405 combined length and reference constraints, 88,200 sharp bounds and 90 synthetic dispersion instances. On the eight-cherry fixture, 40,320 histories collapse to one frontier state after all eight true cherries have been joined. The algorithm leaves empirical accuracy and the 22-OTU case-study replication for further study. The beam guarantee applies within the generated frontier and the exact mode can take exponential time.

The manuscript gives mathematical proofs. The pinned Lean draft uses a fixed anchor for split representatives and records nine unfinished proof bodies. Lean compilation and Comparator execution were deferred. Lean uses `leanprover/lean4:v4.37.0-rc1` and Mathlib revision `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`.

Ana Estela A. da Silva, Wilfredo J. P. Villanueva, Helder Knidel, Vinícius Bonato, Sérgio F. dos Reis and Fernando J. Von Zuben posed the question. The-Anh Vu-Le directed the research. OpenAI Codex developed the mathematical draft, implementation, checks and Lean statements.
