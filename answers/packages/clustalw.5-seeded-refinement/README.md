# Iterative refinement of multiple CLUSTAL W starts

Thompson, Higgins and Gibson proposed running CLUSTAL W with different starting parameters and refining the alignment from each run using an objective function. They allowed either stochastic or iterative optimization. The proposal appears on p. 4680 in the closing paragraph of “Comparison with other methods.” The following sentence asks how to design a position- and sequence-sensitive refinement objective (`clustalw.6`). [Thompson, Higgins and Gibson (1994), *Nucleic Acids Research* 22(22), 4673–4680](https://doi.org/10.1093/nar/22.22.4673).

## Published implementation

Wallace, O’Sullivan and Higgins ran CLUSTAL W with two guide-tree settings on each benchmark input. The default derives distances from dynamic-programming pairwise alignments and uses neighbor joining. The `-quicktree` setting uses a faster $k$-tuple-based guide-tree calculation. Their `Iteration.pl` script then refines the alignment from each setting independently. Thus the two starts differ by an actual CLUSTAL W option. [Wallace, O’Sullivan and Higgins (2005), *Bioinformatics* 21(8), 1408–1414, “Implementation” and “Results”, pp. 1410–1411](https://doi.org/10.1093/bioinformatics/bti159).

The script scores each complete alignment with the sum-of-pairs (SP) objective through SAGA's command-line scoring mode. It splits the alignment into two profiles, deletes all-gap columns from each profile, and realigns the profiles. The profile realigner uses either CLUSTAL W 1.83's Average Score or MUSCLE 3.3's log-expectation score to propose a candidate. SP determines whether the script accepts that candidate. The remove-first rule accepts the first improving single-sequence realignment. Best-first evaluates single-sequence realignments and takes the best improvement. The stochastic variant proposes random two-profile splits. The first two methods can stop when the score converges, and the paper describes a cap of $2N^2$ profile realignments for $N$ sequences. [Wallace et al., “Algorithms” and “Implementation”, pp. 1409–1410](https://doi.org/10.1093/bioinformatics/bti159).

Tables 1 and 2 report the mean percentage of correct reference columns on HOM184 and HOM37. The values below compare each starting alignment with the output of the same best-first search using log-expectation profile proposals. This is a comparison against reference alignments, separate from the SP criterion used for acceptance. The two starting settings both benefit on average in both benchmarks. These mean results support the workflow on the tested inputs. They give no guarantee of global SP optimality or improvement in reference accuracy for every alignment. [Wallace et al., Tables 1 and 2, p. 1411](https://academic.oup.com/bioinformatics/article-pdf/21/8/1408/48973137/bioinformatics_21_8_1408.pdf#page=4).

| CLUSTAL W setting | HOM184 start | HOM184 refined | HOM37 start | HOM37 refined |
| --- | ---: | ---: | ---: | ---: |
| Default | 59.87 | 61.44 | 32.52 | 34.55 |
| Quicktree | 59.32 | 60.88 | 29.88 | 32.71 |

## Earlier and later implementations

- Notredame and Higgins used random initial populations in SAGA and explicitly suggested a potential hybrid using CLUSTAL W with several parameter settings. Wallace et al. called SAGA to score the candidates in an independently implemented search. [Notredame and Higgins (1996), *Nucleic Acids Research* 24(8), 1515–1524, Discussion, p. 1523](https://tcoffee.org/Publications/Ps_pdf/saga_paper.pdf#page=9).
- Gotoh's RIO and RIW experiments ran five refinement trials from one initial alignment per sequence set, retaining the best objective score. These experiments vary the randomized refinement while holding the starting alignment fixed within each set. [Gotoh (1996), *Journal of Molecular Biology* 264(4), 823–838, “Alignment methods”, p. 835](https://doi.org/10.1006/jmbi.1996.0679).
- Clustal W 2.0 later added native remove-first refinement under a weighted sum-of-pairs criterion. Its `-Iteration=Alignment` option refines the completed alignment and `-Iteration=Tree` applies the procedure during progressive alignment. The two-setting comparison above comes from Wallace et al. [Larkin et al. (2007), *Bioinformatics* 23(21), 2947–2948, “New features”](https://doi.org/10.1093/bioinformatics/btm404).

The catalogue resolution concerns the practical refinement workflow in `clustalw.5`. The benchmark varies the guide-tree setting and makes no claim about the best gap costs or the best way to combine multiple initializations. Mathematical and experimental credit belongs to the cited authors. The-Anh Vu-Le directed the research and OpenAI Codex checked the source correspondence.
