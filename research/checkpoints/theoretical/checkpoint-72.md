# Research checkpoint, December 1, 2026

The [ledger](question-prs.tsv) lists 72 distinct question PRs. At the latest check, 32 had merged and 40 were open. Each standalone source tree matches its PR directory. The [catalogue](https://github.com/vltanh/phylogenetics-open-questions/blob/86112267c40311c22a06ca3b25ea5e78fa93a3d0/questions.tsv) has 4,527 theoretical entries at commit `86112267c40311c22a06ca3b25ea5e78fa93a3d0`.

## Publication of the two local drafts

**bordewich2020.4 · Claimed.** Sparse trinet reconstruction is fixed-parameter tractable in the treewidth of the taxon co-occurrence graph. The algorithm also constructs a maximum-weight witness. The executable returned the optimum on all 46 tested weighted instances against four- and five-taxon exhaustive enumeration. The uncompiled source has 20 theorem targets and 13 explicit implementation proof holes. [PR #599](https://github.com/vltanh/phylogenetics-open-questions/pull/599) · [Standalone source](https://github.com/vltanh/phylogenetics-open-questions/tree/21b3769ac7364f49de61bfb5f0f620e0de9fa56a)

**gramm2003-fixedparameter.1 · Claimed.** Complete minimum quartet inconsistency has a deterministic logarithmic approximation. The earlier linear guarantee can be combined with it to attain the smaller factor. A constant approximation remains open. All 243 five-taxon quartet tables attained the optimum. Among all 59,049 five-taxon rooted triplet tables, the implementation attained the optimum on 49,046. The largest observed ratio was 5/2. The uncompiled source has 27 theorem targets and 3 explicit implementation proof holes. [PR #600](https://github.com/vltanh/phylogenetics-open-questions/pull/600) · [Standalone source](https://github.com/vltanh/phylogenetics-open-questions/tree/d9bbba2288f5ffe482147866859ba2435ff432af)

Both manuscripts received an independent mathematical review. The package metadata, source layout and comparator target lists passed static checks. Lean compilation, kernel verification and Palomar submission are pending.

## Preceding 13 question PRs
| PR | Question | Status | Contribution |
|---|---|---|---|
| [586](https://github.com/vltanh/phylogenetics-open-questions/pull/586) | Carrillo 1988.3 | Claimed + Literature | Exact affine-gap dominance tests for multiple alignment. |
| [587](https://github.com/vltanh/phylogenetics-open-questions/pull/587) | Kingman 1982.1 | Literature | Published convergence results and a finite-sample analysis of ranked holding times under Wright–Fisher sampling. |
| [588](https://github.com/vltanh/phylogenetics-open-questions/pull/588) | Eickmeyer 2008.2 | Partial | Certified bounds on the neighbor-joining topology radius and an exact final-quartet case. |
| [589](https://github.com/vltanh/phylogenetics-open-questions/pull/589) | Steel 2000.2 | Claimed | Count split support across compatible unrooted parent trees, including polytomies. |
| [590](https://github.com/vltanh/phylogenetics-open-questions/pull/590) | Neyman 1971.10 | Claimed + Literature | Identifiability of alphabet size and rates in repeated multiplicative models. |
| [591](https://github.com/vltanh/phylogenetics-open-questions/pull/591) | Waterman 1992.3 | Claimed + Literature | Recover all scoring-parameter regions for three-parameter local alignment. |
| [592](https://github.com/vltanh/phylogenetics-open-questions/pull/592) | Bryant 2006.1 | Claimed + Literature | Identifies the published general compatibility algorithm and gives explicit fixed-parameter bounds for bounded-degree inputs. |
| [593](https://github.com/vltanh/phylogenetics-open-questions/pull/593) | Felsenstein 1973.3 | Partial | Conditional triplet distances under finite drift, including examples of a strict ranking reversal. |
| [594](https://github.com/vltanh/phylogenetics-open-questions/pull/594) | Tönges 1996.1 | Claimed + Literature | APX-hardness of optimizing one divide-and-conquer alignment cut. |
| [595](https://github.com/vltanh/phylogenetics-open-questions/pull/595) | Hogeweg 1984.2 | Claimed | Sharp quartet parsimony ratio for stable guides and a family with exponentially many better trees. |
| [596](https://github.com/vltanh/phylogenetics-open-questions/pull/596) | Wu 2006.1 | Claimed | Complete quartet inconsistency is NP-hard even with a supplied tree making at most n^(1+ε) errors, for every fixed ε > 0. |
| [597](https://github.com/vltanh/phylogenetics-open-questions/pull/597) | Fischer 2023.18 | Claimed | Exact means and variances for the B₁ index under Yule and uniform trees, with limiting distributions. |
| [598](https://github.com/vltanh/phylogenetics-open-questions/pull/598) | Fischer 2023.28 | Claimed | Characterizes locality for the Colless-like family and gives sharp witnesses for failure. |

These packages passed static source and metadata checks. Together they contain 212 Lean targets and 90 explicit proof holes in the implementations. The remaining proof scripts also await compilation and kernel checking. Palomar packages were prepared as standalone sources. Submission is pending.

## Literature screening

The symmetry-node variance question, Fischer 2023.36, reached literature screening. The relevant comparison is between [Chapter 18 of the survey](https://doi.org/10.1007/978-3-031-39800-1_18) and [Bóna and Flajolet, Theorem 2(ii)](inference/sources/bona.pdf). No PR has been opened for that question in this research run.
