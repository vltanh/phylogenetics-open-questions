# Research record

## Selection

Catalogue ID: `davidson2018.1`; hub `species-tree`; family `Quartet inference`; theoretical open problem, publication year 2018. The original author question is in Section 4, Question 1, p. 1014. It asks whether QMC can be modified to return a tree from its EQS or from some linear-size definitive quartet encoding.

The repository directories, remote branches and PR titles/bodies were screened for existing attempts before selection. No attempt for `davidson2018.1` was found. Questions already represented by directories or prior PRs were excluded. This is an attempt-screening result, not a claim that every related published idea is new.

The EQS route was prioritized because it gives an algorithm for all numbers of taxa and a reusable quotient theorem, with a short local criterion already available in QMC's good-edge graph. The source paper itself notes that existing linked-system reconstruction is fast; merely wrapping such a decoder in a QMC front end would add little. The substantive work here is proving the stronger path-coverage guarantee for zero-good contraction and the efficient update bound.

## Primary sources checked

1. R. Davidson, M. Lawhorn, J. Rusinko, and N. Weber, *Efficient Quartet Representations of Trees and Applications to Supertree and Summary Methods*. IEEE/ACM TCBB 15 (2018), 1010–1015. [DOI](https://doi.org/10.1109/TCBB.2016.2638911); [author version](https://arxiv.org/abs/1512.05302); [full author PDF](https://par.nsf.gov/servlets/purl/10026000). The EQS definition supplies one distinguishing quartet for each pair of internal vertices. The original Question 1 and its two alternatives were read in full.
2. S. Snir and S. Rao, *Quartet MaxCut: a fast algorithm for amalgamating quartet trees*. Molecular Phylogenetics and Evolution 62 (2012), 1–8. [DOI](https://doi.org/10.1016/j.ympev.2011.06.021). Source for good/bad quartet graph terminology.
3. J.-H. Cho, D. Joe, and Y. R. Kim, *Quartet consistency count method for reconstructing phylogenetic trees*. Communications of the Korean Mathematical Society 25 (2010), 149–160. [DOI](https://doi.org/10.4134/CKMS.2010.25.1.149); [author version](https://arxiv.org/abs/q-bio/0610020). This earlier work uses quartet counts for cherry selection from quartet-consistent dissimilarity maps. Generic quartet counting and cherry reconstruction are credited; our claim is the sparse path-coverage/quotient guarantee, not priority for cherry picking.
4. C. Semple and M. Steel, *Phylogenetics*, Oxford University Press (2003). Background for compatible split families and their tree representation.

Searches combined EQS/efficient quartet system, QMC/Quartet MaxCut, zero-good graph, cherry contraction, path coverage, quotient survival, and the question title. Related cherry-forcing connectivity criteria and full-quartet consistency count methods were distinguished from the present hypothesis. No prior statement of the specific theorem was found in the sources examined. This bounded search cannot certify historical priority; expert literature review remains appropriate.

## Established mathematical result

A quartet list is path-covering when every record is displayed and every pair of internal vertices has a record distinguishing its path. EQS is a special case by definition. For such a list, the zero-good pairs are exactly the cherries. The key converse chooses the two incident leaf tripods; if they differ, a path witness separates the two leaves.

The stronger preservation theorem contracts any partition whose fibers are tree sides. A quotient tripod lifts to an original tripod. A path witness between two lifted tripods survives because its image occupies four distinct off-path branches. A separate compatibility argument proves survival of all displayed records and the binary side-family axioms.

Any sequence of legal cherry contractions therefore recovers the original tree. The record-update implementation charges each moved occurrence only when its original cluster size doubles. A separate pair-counting argument proves a quadratic barrier for arbitrary safe zero-pair selection.

The hypotheses and proof are expressed directly in finite compatible side families, quartet memberships and quotient inverse images. Correctness and preservation are theorems, not assumptions encoded as structure fields.

## Parked routes and what remains open

An initial exact-ratio MaxCut route searched for small EQS cut obstructions and examined the representative-taxon-set lemma. Exhaustive small-tree and sampled larger-tree experiments found no counterexample. These finite searches neither prove the existing heuristic exact nor disprove the lemma. That route was parked when the stronger constructive cherry invariant became available; no alleged flaw in the source paper is asserted.

The separate linear-size definitive-encoding alternative remains open here. The two-record five-leaf example in the paper is definitive but has a false zero-good pair, showing why arbitrary zero choices can fail outside path coverage. The quadratic barrier applies only to this certificate, not to other reconstruction strategies. Noise tolerance, statistical behavior on gene-tree mixtures, and empirical speed relative to current QMC implementations also remain outside this theorem.

## Review and scope

Independent agents reviewed the quotient/zero-good model, the reconstruction proof and source scripts, and the counting/runtime arithmetic. Concrete source issues found during review were repaired. The executable checks use a separate literal graph model and both queue orders. Details and reproducible counts are in `VERIFICATION.md`.

Lean compilation was deliberately omitted as requested. All statements about formal verification are source-review statements; the package is prepared for the next checking stage and has not been submitted to Palomar.
