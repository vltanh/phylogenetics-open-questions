# Sources and provenance

Carrillo and Lipman (§8) asked for a detailed multiple alignment algorithm exploiting the relation to projected pairs. Lipman, Altschul and Kececioglu implemented such a method in MSA. Gupta, Kececioglu and Schäffer later improved the space and time behavior of its shortest-path search. Historical implementations also offered heuristic cutoffs tighter than the sufficient guarantee. [Carrillo and Lipman (1988)](https://doi.org/10.1137/0148063), [Lipman et al. (1989)](https://doi.org/10.1073/pnas.86.12.4412), [Gupta et al. (1995)](https://doi.org/10.1089/cmb.1995.2.459).

The Horn satisfiability algorithm and implication closure are classical. In this application current-cell feasibility ensures that every local two-variable relation admits the zero assignment, so the only absent patterns give implications or a conflict. This identifies all eligible successor columns under arbitrary pair cells, and makes the extension oracle independent of how the pair bounds are chosen. [Dowling and Gallier (1984)](https://doi.org/10.1016/0743-1066(84)90014-1).

We checked the original papers, earlier repository PRs, exact sum-of-pairs shortest paths, A* and partial expansion, incremental Carrillo–Lipman methods, and work on alignment decision diagrams. The historical implementation resolves the catalogue request. We found no source giving this particular local Horn formulation and reachable-cell/arc enumeration bound.

The research agent wrote the paper, Lean and implementation. The coordinating agent compared the mathematical result, signatures and running-time assumptions. No human peer review or independent kernel replay is recorded.
