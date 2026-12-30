# Exact post-catastrophe Yule genus-size distribution

**Claimed.** The pinned Lean build and local axiom audit passed. See Yule (1925), Section IV, p. 60.

The exact odds update is x ↦ px+y+pxy, weighted by p(1+x)/(1+px), with a newborn-cohort term; y=exp(su)-1. The formula computes every normalized expected genus-size probability, including finite initial age, and iterates for arbitrary finite extinction histories. The related fitting question remains separate.

The [primary result](../../README.md) gives the same recovery law in normalized form. This variant uses unnormalized expected-count measures, including the zero birth-rate endpoints. Its Lean library proves the all-cohort PGF, total mass and normalized identity as separate results. The exact check includes 96 finite mixture cases.

- The [manuscript](docs/paper.md) gives the model, proofs, probability formula and literature.
- The [Lean proofs](lean/YuleRecovery/Main.lean) cover the seven named algebraic statements.
- [Palomar](lean/palomar/YuleRecovery/): Challenge, Solution, Comparator config and metadata.
- [Exact arithmetic checks](checks/verify.py).

Related published work: Reed and Hughes (2007), DOI 10.1186/1742-4682-4-12, and Lambert (2025), DOI 10.1098/rstb.2023.0305. The manuscript distinguishes the models. No exact prior resolution of this specific recurrence was identified in the searches; this is not a priority guarantee.

Run the following commands from this directory.

    python3 checks/verify.py
    cd lean
    lake exe cache get
    lake build
    lake env lean scripts/Audit.lean

All seven library theorems and their seven Solution counterparts passed the local axiom audit. The manuscript supplies the stochastic-process and measure interpretation. The independent Challenge contains seven intentional target holes. Comparator and NanoDa validation are pending.

Apache-2.0 (repository license).
