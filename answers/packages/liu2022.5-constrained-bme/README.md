# Constrained BNNI for ASTRID and hardness of exact optimization

A binary refinement of a full-taxon unrooted backbone admits nearest-neighbor interchanges centered on its added edges. Protected edges give a connected search graph that factors over the original vertices. A rational relative improvement threshold gives a polynomial-time local BME guarantee. With a consistent NJst-J seed the local search preserves consistency under the complete-gene multispecies coalescent for a valid backbone.

The exact threshold decision problem is NP-complete for backbones of maximum degree four, including when the dissimilarity is the internode mean of an explicit list of complete unweighted binary gene trees.

- [Manuscript](docs/paper.pdf), [TeX source](docs/paper.tex), and [primary-source scope](RESEARCH.md).
- [Protected BNNI reference](checks/constrained_bme.py), [exact fixtures](checks/verify.py), and [independent graph and gene-list checks](checks/independent.py).
- [Lean scope and replay](docs/FORMALIZATION.md) and [standalone archive](submission/palomar-submission.tar.gz).

Run `python3 checks/verify.py` and `python3 checks/independent.py` from the package directory. The reference consumes complete gene trees or their nonnegative rational internode matrix and constructs a feasible seed from the backbone. The consistency statement uses NJst-J as its seed. Production FastME integration, constrained SPR, and polynomial termination of unthresholded strict descent are outside the procedure.
