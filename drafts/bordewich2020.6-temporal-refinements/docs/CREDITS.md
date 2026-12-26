# Primary sources and repository connections

- Dagstuhl report 19443 poses the equal-leaf temporal question in §5.1, item 5, p. 150. Item 10 records the leaf-set convention; §4.5 defines temporal as including tree-child. [Report](https://doi.org/10.4230/DagRep.9.10.134)
- Borst, van Iersel, Jones and Kelk give a constructive binary-input oracle in journal Theorem 3.19 and the sequence construction of §2. Journal Lemma 5.6 relates arbitrary nonbinary profiles to neighbor-cover cherry picking, Lemma 5.7 treats zero-cost siblings, and Lemma 5.14 proves the FPT runtime for two nonbinary inputs. The first arXiv version numbers some lemmas differently. [Published article](https://doi.org/10.1007/s00453-022-00946-8)
- Van Iersel, Kelk and Scornavacca, Theorems 1–3, give bounds for general networks; the kernel does not require temporal or tree-child output. [Primary source](https://arxiv.org/abs/1311.4045)
- The binary-output subroutine here builds on the sparse-edit reconstruction and display-graph decomposition for ordinary networks. [Repository PR 620](https://github.com/vltanh/phylogenetics-open-questions/pull/620)
- The separate unbounded-degree hybridization question has new restricted algorithms for independent and coupled clusters in arbitrary networks. Its witnesses can fail the temporal test. [Repository PR 627](https://github.com/vltanh/phylogenetics-open-questions/pull/627)

Search included the question text, temporal hybridization, nonbinary tree sets, all-state repository PRs and related published FPT results. No general published construction for the parameters of this question was located. The `borst2022.3` catalog entry concerns alternative distance-to-temporality metrics.
