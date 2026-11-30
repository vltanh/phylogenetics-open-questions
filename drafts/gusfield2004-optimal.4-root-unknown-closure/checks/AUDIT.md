# Audit and dependencies

- Source checked: Gusfield 2005, journal abstract and technical report Sections 1.2–1.5, Theorems 2.2, 2.4, 3.6. Published answer covers both decision and optimum on feasible input.
- Original catalogue link: https://doi.org/10.1142/S0219720004000521
- Resolution link: https://doi.org/10.1016/j.jcss.2004.12.009
- Explicit distinction: root-relative conflict graph versus root-independent four-gamete incompatibility graph.
- Lean scope: three abstract interface theorems only, with a helper for predicate equivalence. They do not encode the entire cited network algorithm. The hypotheses are sourced, not discharged in Lean. No claim of kernel verification or submission readiness until compilation and package validation.
- Paper theorem ↔ Lean: two-way minimization = chooseBest_spec; finite scan = scan_spec; global transfer = root_unknown_global.
- No novel algorithmic speed claim. The scan is polynomial but slower than the 2005 construction.
- Related question gusfield2004-fine.1: convex graph matching can solve vertex cover in linear time in explicit graph size, but obtaining the conflict graph from a raw matrix within input-linear time has not been established here. Do not mark that row Claimed.
