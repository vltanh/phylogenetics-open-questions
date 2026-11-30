# Selection, source audit and remaining work

## Why this question

`smirnov2020.2` asks about the damage a fixed guide can cause when GTM is iterated from a good starting tree, including perfect decomposition and exact constraint trees. The two-block case has a concrete graph model and allows a sharp, arbitrary-size result. It was selected after the older supertree questions were assigned to other agents and existing draft PRs were excluded.

No existing question directory or searched PR covered this question at selection. Previously worked directions excluded include Wilkinson triplet/quartet and MSS consensus properties, the MinRS/MinIS improvements, SDM calibration constraints, the RF–MRP threshold, and compatible-input q-MAXRTC hardness. FastMulRFS already addresses the multi-labeled FastRFS extension. NJMerge's failure question was not selected because TreeMerge and NJMerge-2 already provide relevant published methods and a generic fallback wrapper would be weak progress.

## Sources actually checked

1. **Smirnov and Warnow (2020)**, *Unblended disjoint tree merging using GTM improves species tree estimation*, BMC Genomics 21(Suppl 2):235. [DOI](https://doi.org/10.1186/s12864-020-6605-1); [full text](https://pmc.ncbi.nlm.nih.gov/articles/PMC7161100/). Definitions 1–3 and Theorem 2 specify the unblended optimizer. The Discussion (paragraphs beginning with the proposed iterative strategy and a caterpillar thought experiment) states the precise motivating question. Full main text was inspected; no new claim is made for GTM optimality, root displacement or the qualitative possibility of high error.
2. **Tabatabaee, Sarker and Warnow (2022)**, *Quintet Rooting*, Bioinformatics 38(Suppl 1):i109–i117. [DOI](https://doi.org/10.1093/bioinformatics/btac224); [full text](https://pmc.ncbi.nlm.nih.gov/articles/PMC9236578/). Evaluation Criteria explicitly states that clade distance is twice root-edge distance and locates its proof in Supplementary Section S5, Lemma 1. That identity is credited as prior work. The direct finite-set proof here serves alignment and the two-block application.
3. **DISCO+QR (2023)**. [Primary article](https://academic.oup.com/bioinformaticsadvances/article/3/1/vbad015/7030706). Its indexed primary text repeats the identity and credits Tabatabaee et al. It led to source 2; the accessible original source is the authority used in the paper.
4. **Disjoint Tree Mergers for Large-Scale Maximum Likelihood Tree Estimation (2021)**. [Primary PDF](https://mdpi-res.com/d_attachment/algorithms/algorithms-14-00148/article_deploy/algorithms-14-00148-v2.pdf?version=1620463506). Its indexed methodology describes centroid decomposition and uses the starting tree as guide. It does not supply a retrieved sharp fixed-guide iteration theorem.
5. **Recent progress on methods for estimating and updating large phylogenies (2022)**. [Primary review](https://pmc.ncbi.nlm.nih.gov/articles/PMC9393559/). The retrieved DTM discussion reports performance and consistency, not the fixed-guide extremal result.

Searches on November 29, 2026 used combinations of “Guide Tree Merger”, “GTM”, “guide”, “worst”, “centroid”, “iterative”, “attachment”, “Robinson-Foulds” and “root placement”. Search coverage was bounded. Absence from retrieved sources does not establish publication priority.

## Mathematical record

Established and included in the paper/Lean draft:

- Complete finite side family after rooting at an attachment edge, and its exact difference under a root move.
- Constraint recovery, attachment injectivity, and product count of distinct two-tree mergers.
- Exact sum of attachment losses and fixed-constraint error diameter.
- Sharp global two-block FN maximum `n−4` for every pair of block sizes at least three.
- Unique centroid bridge for equal block sizes and unique zero-objective guide optimum.
- Persistence at every positive iterate, with a literal nonvacuous execution from a perfect true starting tree.

## Exploratory calculation kept outside the formal claim

For a caterpillar on `a=m+2` leaves rooted at an endpoint edge, exactly one attachment edge has distance zero and exactly two edges have each distance `1,…,m`. Thus a uniform attachment has mean `m(m+1)/(2m+1)`. For a uniform guide among all unblended mergers of two caterpillars, the normalized mean is

`[(a−2)(a−1)/(2a−3) + (b−2)(b−1)/(2b−3)]/(a+b−3)`.

The histogram was checked for 3–100 leaves and the elementary derivation is clear. It was deliberately left outside the paper and Palomar targets to prioritize a fully aligned proof of the stronger original iterative construction. This is uniform sampling of **feasible unblended guides**, not a claim about a uniformly random unrestricted guide or sequence-generated guide errors.

## Remaining questions

1. The exact error diameter for three or more disjoint constraint blocks and its dependence on the component connection tree.
2. Bounds when the fixed guide is restricted to a specified error radius from truth.
3. Statistical distributions of attachment positions induced by actual guide estimators.
4. Whether varying subset size or guide updates can avoid the persistent example while retaining useful guarantees.
5. A compiled Lean replay and direct formalization of the native graph/tree and GTM implementation boundaries.
