# Verification record

**Mathematical status: Claimed. Formal status: source-reviewed, uncompiled draft.**

Final local package review: **29 November 2026 (America/Chicago)**, matching
the manuscript's draft date.

Completed:

- Original question and exact network conventions read from Cardona et al. (2014).
- Luks's full primary paper checked for the exact colour-stabilizer theorem and
  Γ_d closure needed by the reduction.
- Coordinating-agent adversarial mathematical review; the target filter was
  changed to the complete old-plus-port pair domain to retain empty-fiber kernels.
- Constructive Lean drafts for the target quotient, converse unique literal lift,
  exact stage, fiber count liftability, multiplicative kernel/product equivalence,
  reachability layers, finite step bound and simultaneous-swap propagation.
- `python3 checks/verify.py`: all 1,099 forward-ordered DAGs through five vertices,
  150 cyclic anchored inputs, 3,186 exact stage comparisons, 600 isomorphism pairs,
  6,154 census port lifts, 4,592 target quotients and a 1,000-leaf star pass.
- Missing-anchor cyclic component rejected.
- `python3 lean/scripts/sync.py --check`: 22 literal independent target statements
  and complete Solution/definitions align. No admissions or custom axiom
  declarations appear in the library or Solution.
- Official v0.4 `formalization.yaml` metadata schema validation passes.
- The final six-page PDF was built with pdfLaTeX and every page was visually
  inspected. A bibliography page break keeps the references together; the
  rebuilt final pages were inspected again. No TeX warnings or layout defects
  remain.
- `python3 checks/package.py` creates the final archive, verifies every archived
  byte against its source, and records SHA-256 checksums and the source manifest.

The proof scripts have not been compiled or elaborated. The runtime axiom audit,
Comparator and NanoDa have not run. The exhaustive backend is an exact small-case
check, not the polynomial Luks backend. Group-algorithm and complexity semantics
remain outside Lean, as stated in the paper.

Remote-tree verification remains part of the coordinating integration. No
Palomar submission or acceptance has occurred.
