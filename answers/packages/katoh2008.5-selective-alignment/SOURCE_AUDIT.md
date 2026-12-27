# Source audit for katoh2008.5

| Source | Verified scope |
| --- | --- |
| [Katoh and Toh 2008](https://doi.org/10.1093/bib/bbn013), pp. 294–295, “Determining an appropriate set of sequences and positions to be included within an MSA” | The authors discuss unusual and fragmentary rows, propose automatic inclusion and suggest alternating MSA and MaxAlign. They warn that a region common to all pairwise local alignments can miss alignable residues. |
| [Gouveia-Oliveira, Sackett and Pedersen 2007](https://doi.org/10.1186/1471-2105-8-312), Overview and Methods | MaxAlign starts from a given alignment. Its objective is the retained row count times the number of fully occupied columns. It includes heuristic and exact branch-and-bound searches over row subsets. |
| [Katoh and Frith 2012](https://doi.org/10.1093/bioinformatics/bts578), §2, and [Katoh and Standley 2013](https://doi.org/10.1093/molbev/mst010), “Adding Unaligned Sequences into an MSA” | MAFFT adds supplied rows or fragments to a preexisting backbone. Choosing that backbone and choosing the fragments are separate inputs. |
| [Katoh and Standley 2016](https://doi.org/10.1093/bioinformatics/btw108), §2 | A variable scoring matrix downweights low-similarity matches and lets alignments shift segments away from unrelated regions. The paper studies the over-alignment/accuracy tradeoff, including deliberately nonhomologous random flanks. It does not give an exact simultaneous retention guarantee. |
| [Bradley et al. 2009](https://doi.org/10.1371/journal.pcbi.1000392), “Sequence annealing” | FSA computes posterior pair and gap scores and uses sequence annealing. Its objective and input probabilities differ from this exact multiway decision. |
| [Herman et al. 2015](https://doi.org/10.1186/s12859-015-0516-1), Eqs. (16)–(19), § “Efficient algorithms”, Algorithm 2 | This is direct prior work for the exact column marginal, false-positive threshold and occupancy-proportional risk. Any additive risk can be optimized over paths in their observed column-context DAG. Their context representation distinguishes gap placements so full paths form valid complete alignments. The present decision space uses non-singleton exact columns, discards the context constraint and allows all order-consistent subsets. Example 3 shows a strict difference. |
| [Pitschi, Devauchelle and Corel 2010](https://doi.org/10.1186/1471-2105-11-445), Methods, and [Corel et al. 2010](https://doi.org/10.1093/bioinformatics/btq082), §§3.3–3.4 | Succession graphs encode the order constraints of given partial columns. Their methods remove arcs and then residues or use selected anchors to construct complete alignments. The earlier cycle test is explicitly credited. |
| [Whelan, Irisarri and Burki 2018](https://doi.org/10.1093/bioinformatics/bty448), §2, and [Whelan, Irisarri and Burki 2019](https://doi.org/10.1093/molbev/msz142), Materials and Methods | PREQUAL masks low-confidence residues by pairwise posterior support before MSA. Divvier clusters residues of each given MSA column, then partially filters it or splits it into multiple columns. Those are different evidence and search spaces from a coherent ensemble of full alignments. |
| [CIAlign](https://doi.org/10.7717/peerj.12983), Methods | Offers options to remove divergent rows and insertions or crop ends in an existing MSA. It is useful precedent for reporting retained rows and positions and does not establish the simultaneous posterior threshold. |

Repository and all-state GitHub searches on 2026-12-03 checked the stable ID,
the paper name, MaxAlign, WeaveAlign, Divvier, and related terms. No prior
answer package or pull request targeted this question. Two live related
pull requests were inspected. [#306](https://github.com/vltanh/phylogenetics-open-questions/pull/306)
studies weighting deduplicated PSAR samples rather than selecting compatible
columns from a supplied distribution.
[#1134](https://github.com/vltanh/phylogenetics-open-questions/pull/1134)
bounds events within a specified column from pairwise marginal evidence.
Here exact column probabilities are supplied by a coherent multiway law,
and the new threshold concerns the simultaneous compatibility of
different columns under sequence order.
