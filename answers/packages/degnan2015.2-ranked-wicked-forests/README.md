# The smallest ranked wicked forests and their exact interval region

[Manuscript](docs/paper.pdf) · [TeX](docs/paper.tex) · [Proof map](docs/FORMALIZATION.md) · [Verification](VERIFICATION.md)

The minimum in [Degnan and Rhodes, Section 4](https://doi.org/10.1016/j.tpb.2015.08.007) (`degnan2015.2`) is **five taxa**. A forest at this minimum has exactly two members. Every such pair, up to simultaneous relabeling, has merger clades

| Ranking | Youngest | Next | Next | Root |
| --- | --- | --- | --- | --- |
| L | de | ab | abc | abcde |
| R | ab | de | cde | abcde |

At consecutive intervals log(1000/999), log(1000/999), log(10/9) each tree generates the other's ranked gene topology more often than its own. The exact difference is 865438021/20000000000000. Their unranked labeled topologies differ as well.

The manuscript gives a necessary and sufficient polynomial condition independently on each member. The time from the penultimate merger to the root ranges over the open interval from 0 to log((1+√7)/3) in coalescent units. The [model](docs/REPORT.md) uses one lineage per species with a common population clock and a nontrivial forest.
