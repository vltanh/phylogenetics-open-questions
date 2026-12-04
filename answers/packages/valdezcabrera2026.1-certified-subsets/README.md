# Certified subset filtering for Towering geodesics

This draft advances [valdezcabrera2026.1](../../../questions/valdezcabrera2026.1.json). A feasible incumbent length gives a budget on the union of the scheduled leaf subsets. It rules out all extensions of a prefix once the total pendant variation exceeds that budget. Radial projection onto a guaranteed retained leaf set gives a further lower bound.

When the budget permits at most one distinct operated leaf for two full-level endpoints, the paper proves exact global optimality of the best ordinary BHV or singleton prune-and-regraft path. This takes at most one original BHV calculation and one retained-level BHV calculation per leaf. The general worst-case schedule search remains open.

- [Paper PDF](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Source audit and claims](docs/RESEARCH.md)
- [Exact rational filter](src/towering_budget.py) and [checks](checks/verify.py)
- [Pinned standalone Palomar source](SUBMISSION.md)

Run the checks with `python -B checks/verify.py`. The Python implementation uses the standard library. Supply endpoint pendant maps and a feasible squared upper bound to `PendantBudget`. The optional callback supplies a certified squared BHV lower bound on the retained set. Exact BHV distances and singleton collapse norms may be computed independently before passing their scores to the singleton certificate.

María A. Valdez-Cabrera and Amy D. Willis formulated the problem and proved the single-pruning length formulas. Megan Owen and J. Scott Provan supplied the BHV algorithm. The-Anh Vu-Le directed this draft. OpenAI Codex drafted the bounds, checks and Lean statements. Four Lean proof bodies remain unfinished. Lean, Comparator and NanoDa were deferred.
