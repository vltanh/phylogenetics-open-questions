# Bernstein pruning for alternate population branches

The [manuscript](docs/paper.pdf) gives an exact finite branch operator for neutral multiple mergers and proves the finite-dimensional obstruction for polynomial selection. For selected processes, capped Bernstein pruning gives a likelihood lower bound. A scalar degree calculation accounts for total omitted likelihood mass, including mass dropped by rational uniformization.

The Python reference implements the coefficient transformations, the degree-cap rule and the rational branch operators. Run `python -B checks/verify.py` for the exact tests. [Research scope and sources](docs/RESEARCH.md)

The Lean project proves the Bernstein split product, the per-pattern bound from a total likelihood mass deficit, and the conditional ascertainment interval. [Standalone source and replay](SUBMISSION.md)

Bryant et al. posed the question and derived the neutral recursion. Cordero, Hummel, Schertzer, and Véchambre supplied the Bernstein duality results. The-Anh Vu-Le directed the research, with help from OpenAI Codex.
