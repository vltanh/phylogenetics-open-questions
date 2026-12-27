# Backbone constraints for a rooted mtDNA origin criterion

The backbone construction reduces an MRCA depth threshold to a union of partial Newick backbones. Depth two gives the African-root rule that Penny et al. used on a binary mtDNA gene tree rooted by a chimpanzee outgroup. A set of two African and two non-African tips already shows why one monophyly or nonmonophyly constraint cannot express the rule. [Huelsenbeck, Hillis and Nielsen, pp. 547–549 and 555–556](https://doi.org/10.1093/sysbio/45.4.546), [Penny et al., p. 874](https://doi.org/10.1093/oxfordjournals.molbev.a040263).

For a target set of non-African tips and a fixed outgroup, generate one backbone for each ordered pair of African witnesses. A constrained search on each backbone and the maximum over those searches give the null profile likelihood when each search reaches its maximum. Repeat the full union maximization on the observed alignment and every parametric bootstrap replicate. IQ-TREE uses heuristic optimization. The example tests the topological restriction imposed by the stated mtDNA rule. Testing demographic origins with migration or ancestral-area likelihoods requires a corresponding geographic process model. An unrestricted internal-area assignment alone allows an African root on every topology. [IQ-TREE 2, New Options for Tree Search](https://doi.org/10.1093/molbev/msaa015), [IQ-TREE constraint semantics](https://iqtree.github.io/doc/Advanced-Tutorial#constrained-tree-search).

SOWHAT already automates paired constrained and unrestricted searches with a supplied constraint tree. Huelsenbeck and Imennov analyze the same geographic example by continental root-state parsimony and posterior weighting of trees. These published approaches motivate the input format and the difference between a topology constraint and an ancestral-area analysis. [Church, Ryan and Dunn, Fig. 1 and Implementation](https://doi.org/10.1093/sysbio/syv055), [Huelsenbeck and Imennov, pp. 156–158 and 161–164](https://doi.org/10.1080/106351502753475934).

## Files and checks

- [Draft manuscript](docs/paper.pdf) and [TeX source](docs/paper.tex).
- [Backbone generator](code/backbones.py) using Python 3.10 or newer and the standard library. Pass the alignment's unique outgroup label, its complete target set and the complete complement among ingroup labels. The generator accepts alphanumeric labels with periods, underscores or hyphens. It prints one Newick tree per feasible witness list. Apply each tree separately with IQ-TREE's `-g` option. `UNCONSTRAINED` denotes a backbone with no nontrivial split. `INFEASIBLE` means no tree can satisfy the threshold.
- [Executable checks](checks/verify.py) enumerate small rooted topologies and evaluate the depth threshold and split identities. [Independent checks](checks/independent.py) compare emitted constraints with root paths and edge-deletion splits on a labelled unrooted graph.
- [Lean proofs](lean/AfricanRootBackbones/Results.lean), [claim map](docs/CLAIM_MAP.md) and [standalone Palomar archive](palomar-source.zip). The formal profile identity assumes per-topology scores as input. [Credits](docs/CREDITS.md).

Run these commands from the package directory.

~~~sh
python code/backbones.py --outgroup o --target x y z --other a b c --depth 2
python checks/verify.py
python checks/independent.py
python checks/verify.py --iqtree /path/to/iqtree2
python checks/package.py --check
cd lean
lake build
lake env lean scripts/Audit.lean
~~~

The optional smoke test used IQ-TREE 2.4.0, source revision
977cc4324234b36fbfb80b326b8e43b73952e365. The Linux x86-64 archive's SHA-256 is
49c58e26f192dd5e0045110cee0af151203dfa0bd79fa03d01fcfc3e44ca2f1b.
The smoke tests cover both multifurcating and singleton-target backbones. The fitted trees display the required splits after restricting to the constraint taxa. [IQ-TREE 2.4.0 release](https://github.com/iqtree/iqtree2/releases/tag/v2.4.0).
