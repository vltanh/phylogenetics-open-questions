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

The separate linear-size definitive-encoding alternative remains open here. The two-record five-leaf example in the paper is definitive but has a false zero-good pair, showing why arbitrary zero choices can fail outside path coverage. The quadratic barrier applies only to this certificate, not to other reconstruction strategies. The continuation adds the deterministic weighted noise theorem below. Statistical behavior on gene-tree mixtures and empirical speed relative to current QMC implementations remain outside the results.

## Review and scope

Independent agents reviewed the quotient/zero-good model, the reconstruction proof and source scripts, and the counting/runtime arithmetic. Concrete source issues found during review were repaired. The executable checks use a separate literal graph model and both queue orders. Details and reproducible counts are in `VERIFICATION.md`.

Lean compilation was deliberately omitted as requested. All statements about formal verification are source-review statements; the package is prepared for the next checking stage and has not been submitted to Palomar.

## Continuation: weighted exact recovery

The linear-size alternative was re-examined first. Moan and Rusinko's [primary linked-system paper](https://arxiv.org/abs/1405.2464) explicitly uses established Böcker definitive-set criteria and constructs `n−3` quartet systems. A wrapper around that reconstruction would repeat known work, so this route was parked without a new claim.

The selected advance is minimum weighted good support with a quotient-preserved local vertex-pollution margin. Correct observed mass between every pair of internal vertices is at least `λ`; wrong observed mass across every vertex is at most `ε < λ`. True cherries have support at most `ε`, while every noncherry has support at least `λ`. Under a pendant quotient, every path witness survives and every newly measured pollution pattern pulls back to the same original vertex pattern. Therefore the margins hold after every correct contraction, and induction proves recovery under arbitrary minimum ties.

This permits many errors spread across vertices. The concrete six-taxon example has local pollution `3/4` and total error weight `3/2` despite clean coverage `1`. Global contamination below coverage and deletion-plus-insertion budgets below original coverage follow as corollaries. The strict boundary is witnessed and formally stated on four taxa, including a complete wrong run at equality. The principal theorem is for arbitrary numbers of taxa and nonnegative real weights; the runnable mode uses exact rationals.

Additional primary literature was checked: Della Vedova and Wareham, [Optimal algorithms for local vertex quartet cleaning](https://doi.org/10.1093/bioinformatics/18.10.1297), studies complete quartet topology sets and error-correction bounds; Arvanitakis et al., [Optimal Phylogenetic Reconstruction from Sampled Quartets](https://arxiv.org/abs/2604.17461), proves approximate quartet-distance recovery from random samples under classification noise. These established topics are credited. The present claim is the stated sparse weighted path-mass/local-pollution guarantee for this contraction algorithm and its quotient proof, not priority for quartet cleaning or general robustness.

The global certificate by itself does not correct one full unit-weight error in a single unit-weight EQS. That limitation is explicit in the manuscript and README. No optimal decoding radius, full statistical species-tree consistency theorem, or new linear-size encoding is claimed.

The coordinating agent implemented the indexed-heap weighted decoder and independent tests. The theorem author reviewed the implementation; the coordinating agent independently reviewed the new geometry, quotient and reconstruction Lean sources against the paper and pinned Mathlib APIs. No Lean compilation was performed.

## Closure: the original QMC recursion, 29 November 2026

**Result status: Claimed** for the original disjunctive Question 1 through its EQS alternative. The earlier front-end description left the QMC integration too implicit. The continuation now specifies a local guard at every QMC node: select a zero-good two-taxon cut before invoking the ordinary cut oracle, retain QMC's two artificial-taxon children and record routing, and graft the returned child graphs exactly as in the original algorithm. This is implemented in `qmc_guard.py`, with the caller's original cut oracle receiving unchanged inputs at unguarded nodes.

Re-read the original recursive rule in Snir and Rao (2012), Section 2.1.1, p. 3: records with three taxa in one part are passed to that child with the fourth label replaced by its artificial taxon; two--two records stop; the artificial leaves are removed on return and their incident edges joined. The primary article text was accessible through its indexed full-text copy; the author's 2010 PDF endpoint timed out. Han and Molloy's primary TREE-QMC article (2023), DOI https://doi.org/10.1101/gr.277629.122, independently restates this recursion. The supplied implementation preserves these operations rather than relabeling a standalone contraction decoder.

The guarded pair's first child is a three-leaf terminal. The second child is literally the existing cherry quotient after its attachment is named by one removed leaf. The new Lean module proves that record equality, emptiness of the first child's records, and equality of the union of lifted child split families with cherry expansion. Its execution relation permits any result at an unguarded subtree; the theorem proves zero such oracle calls on every path-covering input. Thus no assumption about MaxCut exactness is hidden in the claim.

The question asks for reconstruction from EQS **or** from some linear-size definitive encoding. The first arm is now claimed in the QMC framework; pursuing a novel linear encoding is not necessary to close that stated disjunction, and the established linked-system constructions are still credited. The reference recursive implementation is deliberately inspectable and slower; the existing efficient contraction implementation supplies the equivalent fast execution on the guaranteed class. No improvement to unmodified QMC, heterogeneous-gene statistical consistency, or arbitrary-input approximation ratio is asserted.

Targeted new checks cover all 5,400 ordered-record/pair-cut routing cases on six labels, 54 recovered trees under two guard orders through 80 taxa, agreement with independent literal edge splits and the efficient decoder, and actual ordinary-oracle calls on conflicting data. The missing-oracle error, invalid cuts, and preserved ordinary star return are checked. The new source files and theorem correspondence are reviewed before the publication refresh; Lean compilation remains omitted.
