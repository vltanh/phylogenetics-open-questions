# Recovering cycle parameters from compressed BROOQS quartet scores

[Question](../../../questions/brooqs.8.json) | [Paper](docs/paper.pdf) | [Lean scope](LEAN_GENERAL_SCOPE.md)

Four-point comparisons recover the cycle order with a positive error margin. The BROOQS minimum pair locates the hybrid. For d ≥ 5 the oriented F matrix determines the inheritance weight and the nonhybrid path survivals. The inverse is rational for d = 6 and d ≥ 8 and uses a square root for d = 5 and 7. Forward evaluation tests exact membership. With d = 4 a fixed orientation leaves an open interval of inheritance weights.

The input uses one representative from each of four distinct components of a level-1 cycle, with strictly positive finite lengths and both parental weights positive. Only the full population matrix has the required aggregation. Incoming hybrid and attachment lengths disappear from this law. Reversal complements the inheritance weight. The inference result assumes the components are given.

## Exact calculator

Install the dependencies in `checks/requirements.txt`. Run `python code/general_cycle.py examples/five_cycle.json` from this directory. Supply a symmetric matrix under `F` with rational entries as JSON strings, or supply `parameters` as the inheritance weight followed by path survivals. The calculator requires at least five components. It places the hybrid first and then the neighbour with smaller input index. Convert a returned path survival x to a coalescent length using −log(x).

The exact image test can reject empirical frequencies even when the inferred order is correct. The paper gives deterministic error margins and explains how to apply the inverse to estimates.

## Reproduction

```bash
python checks/check_package.py
python checks/verify.py
python checks/verify_six_cycle.py
python checks/verify_six_symbolic.py
python checks/verify_aggregation.py
python checks/verify_general_cycles.py
cd lean
lake build
lake env lean scripts/Audit.lean
lake env lean scripts/AuditSix.lean
lake env lean scripts/AuditGeneral.lean
```

The pinned Lake build and axiom audit pass for the library and Solution. Local Comparator accepts the Solution against the independent Challenge with Lean, NanoDa and verified Con-Ron.
