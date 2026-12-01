# Research and source record

## Selected question

`bonet2012.1`, Quartet amalgamation and optimization, combinatorics, 2012: exact algorithms, including parameterized algorithms, for small to medium cBetweenness and Quartet Compatibility instances that return all solutions. This package addresses only Quartet Compatibility, parameterized by the number of requests omitting a common taxon.

Original primary source: Bonet, Linz and St. John, *The Complexity of Finding Multiple Solutions to Betweenness and Quartet Compatibility*, DOI [10.1109/TCBB.2011.108](https://doi.org/10.1109/TCBB.2011.108), [author preprint 1101.2170](https://arxiv.org/pdf/1101.2170), conclusion, preprint pp. 21–22. The source proves another-solution hardness and asks for exact/all-solutions algorithms, then notes that a shared taxon permits rooted-triple compatibility and uniqueness tests.

## Result and intended direction

For a chosen anchor, only its `k` missing requests require branching. Each such quartet is the disjunction of two pairs of rooted triples. This produces a `2^k` feasibility oracle on unrestricted taxon count. Canonical leaf insertion, pruned using full prefix triple constraints, turns it into a duplicate-free, polynomial-space enumerator with fixed-parameter delay. The two-output and supplied-solution stopping rules directly address the source's uniqueness/another-solution motivation.

The result is a restricted-class algorithm, not a resolution of unrestricted enumeration, general maximum quartet optimization, or the cBetweenness question. No experimental claim of competitiveness with existing solvers is made.

## Prior-art checks and stopped route

- **Bryant–Steel (2001):** [author PDF](https://www.math.canterbury.ac.nz/~m.steel/Non_UC/files/research/j_alg2.pdf), Sections 2.2–2.3, equations (4), (15), Corollary 2.1. This already gives decomposition-table counting and enumeration of optimal trees. The initially considered `bonet2012.2` packed-optimum-DAG/counting route was stopped as a duplicate of this core result; no new-result package is claimed for it.
- **Gramm–Niedermeier (2003):** [DOI 10.1016/S0022-0000(03)00077-1](https://doi.org/10.1016/S0022-0000(03)00077-1). Their abstract explicitly says the minimum-error complete MQI algorithm can produce all solutions for minimal error budget. All-solutions enumeration itself is therefore not new.
- **Aho et al. (1981):** [DOI 10.1137/0210030](https://doi.org/10.1137/0210030). BUILD is a cited subroutine, not a new algorithm of this package.
- **Bryant–Steel (1995):** [author PDF](https://www.maths.otago.ac.nz/~dbryant/Papers/95Extension.pdf). Rooted triple systems and their defining trees are established background; binary prefix identification is explicitly exposed as a formal interface.
- **Later species terraces:** The 2024 paper [Terraces in species tree inference from gene trees](https://doi.org/10.1186/s12862-024-02309-z) discusses same-score tree classes. The abandoned packed-DAG route was not presented as first discovery of equal-score multiplicity.
- Searches on 29 November 2026 included `quartet compatibility common taxon parameter`, `quartet compatibility anchor parameterized`, `quartet compatibility 2^k`, `quartet compatibility exceptions`, `rooted triples enumerate all compatible trees polynomial delay`, and primary-source follow-up. No exact near-anchor parameterization was found. This is a scoped search result, not proof of historical novelty.

## Checks and limits

The checker receipt is `checks/verification.json`. The formal target/definition receipt comes from `python lean/scripts/sync.py --check`. No Lean compilation, kernel axiom inspection, Comparator/NanoDa execution or external submission was performed. Parent-agent review checked the mathematical reduction, source-level operation bound and explicit formal contracts; several source proof issues found during review were repaired before handoff. No human line-by-line review is claimed.

## Next work

- Compile and repair any elaboration issues, then run the prepared axiom and Comparator audits.
- Formalize the two classical background interfaces to close the formal dependency boundary.
- Replace full prefix triples by a proved compact defining set and improve polynomial factors.
- Check the exact parameterization against expert literature knowledge before asserting novelty.
- Study measured scaling and alternatives when the best anchor leaves large `k`.
