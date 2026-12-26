# Formulation and related results

- Dagstuhl Report 19443 gives the original question in §5.1, item 8, p. 150, and discusses both obstacles in §4.3, pp. 148–149. [Primary source](https://doi.org/10.4230/DagRep.9.10.134)
- Kelk and Scornavacca prove constructive FPT for individual softwired clusters in extended Lemma 7 and Theorem 3. Independent switching choices make this the relaxation used for the host graph. They explicitly raise the whole-tree question. [Primary source](https://arxiv.org/abs/1108.3653)
- Van Iersel, Kelk and Scornavacca use contraction display on equal leaf sets, restrict to binary output in Observation 1, and give the tree-count and outdegree kernels and XP algorithm in Theorems 1–3. [Primary source](https://arxiv.org/abs/1311.4045)
- Kelk and Scornavacca posed the unbounded tree count/degree case and its possible parameterized hardness earlier. [Primary source](https://arxiv.org/abs/1207.7034)
- Aho, Sagiv, Szymanski and Ullman give the rooted-triple BUILD algorithm. [Primary source](https://doi.org/10.1137/0210030)
- The companion manuscript for overlapping leaf sets uses compatible local trees for resolved inputs. It does not enforce simultaneous soft cluster requirements for an unbounded profile. The finite program here adapts the earlier local BUILD, assembly and DAG enumeration routines. [Repository PR 620](https://github.com/vltanh/phylogenetics-open-questions/pull/620)

The repository and all-state PR search included the question identifiers, published titles and related cluster/overlap work. Related catalog rows are `kelk2012-fixed.1` and `kelk2014.1`. The chain-reduction request `kelk2012-fixed.2` and hardness question `kelk2012-fixed.3` have different conclusions and remain open. No published solution covering unbounded tree count and outdegree with rank alone was identified in the original sources, later literature searches, or earlier PRs.
