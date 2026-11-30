# Exact post-catastrophe Yule genus-size distribution

**Claimed (mathematical result), Lean draft not compiled.** Question yule1925.3 (1925), Section IV p. 60.

The exact odds update is x ↦ px+y+pxy, weighted by p(1+x)/(1+px), with a newborn-cohort term; y=exp(su)-1. The formula computes every normalized expected genus-size probability, including finite initial age, and iterates for arbitrary finite extinction histories. The separate fitting question yule1925.2 is not claimed.

- [Draft paper](docs/paper.md): model, proof, explicit probability formula, literature and scope.
- [Lean statements and proofs](lean/YuleRecovery/Main.lean); all algebraic statements align with the manuscript's numbered lemmas.
- [Palomar](lean/palomar/YuleRecovery/): Challenge, Solution, Comparator config and metadata.
- [Exact arithmetic checks](checks/verify.py).

Related published work: Reed and Hughes (2007), DOI 10.1186/1742-4682-4-12, and Lambert (2025), DOI 10.1098/rstb.2023.0305. The manuscript distinguishes the models. No exact prior resolution of this specific recurrence was identified in the searches; this is not a priority guarantee.

Reproduction:

    python3 checks/verify.py
    cd lean
    lake exe cache get
    lake build
    lake env lean scripts/Audit.lean
    lake env lake comparator --config=palomar/YuleRecovery/comparator.json

Lean/Mathlib pin mirrors the Fischer–Pott reference package. No Lean compilation or Comparator run has been performed. The mathematical claim concerns expected-frequency distributions, not the full realized stochastic process. The source proofs are draft-reviewed algebra, with no intentional solution sorries; the measure/probability application is in the paper. Palomar is source-layout prepared, not submission-validated. No human review is claimed.

Apache-2.0 (repository license).
