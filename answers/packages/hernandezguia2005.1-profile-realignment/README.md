# Reversible profile realignment for multiple-alignment annealing

Draft answer to `hernandezguia2005.1`. The method mixes canonical-column versions of the short lattice moves with a profile update that fixes each group's internal alignment and resamples the entire merge. It targets a sum-of-pairs Gibbs law using conditional heat-bath draws or tempered draws with Hastings acceptance. [Hernández-Guía, Mulet and Rodríguez-Pérez, Sections I and III and Figure 3](https://doi.org/10.1103/PhysRevE.72.031915)

The profile grid is quadratic in the profile widths at fixed alphabet size for additive scores. For projected singleton gap charges, pairs of identical occupancy patterns share a gap state. A polynomial recurrence handles a single row against an arbitrary canonical profile. When there are at most two distinct words and each diagonal self-alignment is pairwise optimal, singleton and word-type moves give a non-increasing path to an optimum. The manuscript also gives a jump probability for a synthetic PAM250 instance.

- [Manuscript](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Exact sampler](checks/realign.py), [reference checks](checks/verify.py) and [independent transition checks](checks/verify_independent.py)
- [Lean results](lean/ProfileAnnealing/Main.lean), [statement map](lean/palomar/ProfileAnnealing/formalization.yaml) and [standalone archive](submission/palomar-submission.tar.gz)

The Python reference takes integer costs, a symmetric substitution score and rational Boltzmann bases. A canonical profile has equal row widths and contains no all-gap columns. An empty word is valid. Each cut uses distinct row indices and leaves both groups nonempty. The exact checks use synthetic alignments.

    python3 checks/verify.py
    python3 checks/verify_independent.py

Lean checks projected singleton counting, occupancy multiplicities, preservation of within-group pair projections, the conditional partition identity, marked detailed balance and support, concave duplicate transfers, and the final probability bound given the estimates on competing mass. Whole-row history reconstruction, the global duplicate path construction and the PAM250 counting estimates are manuscript arguments. General fast mixing and empirical choices of cooling schedules remain open.

    cd lean
    lake build
    lake env lean scripts/Audit.lean

M. Hernández-Guía, R. Mulet and S. Rodríguez-Pérez posed the question. The-Anh Vu-Le directed the research.
