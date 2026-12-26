# Equilibrium sequence rebirth without an immortal link

**Question:** `hein2000.8` — does a tractable process exist in which a sequence is born from an equilibrium law and killed, without TKF91's immortal link?

**Result:** an explicit such process, a complete characterization of its finite target length laws, and an exact ordered-word likelihood. The model has residue substitutions and single deletions, plus whole-sequence rebirths drawn from its **actual stationary word law**. Its closed binomial instance has a peaked, nongeometric length distribution.

The pinned Lean build, axiom audit and local Comparator replay passed for all 99 targets. NanoDa replay and peer review are pending. Generic regeneration theory is credited to Wang–Pollock–Roberts–Steinsaltz; the specialized finite-target classification and ordered-word construction are the claims of this draft.

## Main results

For deletion rate `μ > 0`, a finite target length law is feasible exactly when its positive support is an initial segment `0,…,M`. Every feasible equilibrium-redraw hazard is

\[
q_n=\kappa-\mu n+\mu(n+1)p_{n+1}/p_n,
\qquad \kappa\ge\mu M.
\]

The stationary mean whole-sequence rebirth rate is `κ`; its sharp minimum `μM` is independent of the target shape. A constant equilibrium-redraw clock permits only the empty equilibrium.

For `N ∼ Binomial(L,p)`, `0<p<1`, the optimal hazard is

\[
q_n=\mu(L-n)/(1-p).
\]

Let `P_t` be any substitution transition matrix with stationary composition `π`. For ancestor `x` and descendant `y`, the explicit transition kernel is

\[
K_t(x,y)=C_tA_t^{|y|}D_t^{|x|-|y|}F_t(x,y)
 +\eta(y)\{1-C_t(A_t+D_t)^{|x|}\},
\]

where the first term is zero if `|y|>|x|`,

\[
A_t=e^{\mu pt/(1-p)},\quad D_t=(1-p)(A_t-1)/p,
\quad C_t=e^{-\mu Lt/(1-p)},
\]

and `F_t` sums all ordered survivor-position choices with their substitution probabilities. Its dynamic program costs **O((|x|+1)(|y|+1)) time and O(|y|+1) memory**, given `P_t`. The actual ancestral-word average is proved explicitly:

\[
\sum_z\eta(z)S_t(z,y)=e^{-\mu Lt}\eta(y).
\]

Thus newborn cohorts have exponential whole-sequence lifetimes and retain the equilibrium word law conditional on survival. For example, `L=150,p=0.8` gives mean length 120 and variance 24.

## Scope

The process has **no local insertion within a surviving lineage**; length increases occur at whole-sequence birth. It is generally nonreversible, so the implemented likelihood is oriented from an observed ancestor to a descendant. A common-ancestor two-tip extension is recorded as unformalized future work in `RESEARCH.md`.

The sharp rate bound also imposes rapid turnover: for a nontrivial finite target the expected local deletions in one birth-to-rebirth lifetime are at most one; for the optimal binomial family the expectation is `p`. This construction resolves the stated process-existence question within the explicit model, without claiming biological goodness of fit, unbounded capacity, or a local-homology test.

## Files and use

- `docs/paper.pdf`, `docs/paper.tex`: seven-page paper with nine numbered results and complete mathematical proofs.
- `lean/SequenceRebirth/`: concrete definitions and proof scripts; 99 target statements.
- `lean/palomar/SequenceRebirth/`: independent `Challenge.lean`, proof-library-backed `Solution.lean`, Comparator configuration, definition inventory, and official v0.4 metadata.
- `checks/likelihood.py`: stable logarithmic implementation of the binomial kernel and a killed-length-matrix fallback for arbitrary feasible finite targets.
- `COVERAGE.md`: exact paper/source correspondence and standard background bridges.
- `VERIFICATION.md`: checks, counts, toolchain pins and review limits.
- `submission.zip`, `submission.sha256`, `MANIFEST.sha256`: deterministic standalone package and checksums.

From this directory:

```bash
python -m pip install -r checks/requirements.txt
python checks/likelihood.py checks/example.json
python checks/model.py
python checks/subsequence.py
python checks/source_check.py
python checks/package.py --check
```

The supplied example gives likelihood `0.01373243151283601` and posterior probability of no whole-sequence rebirth `0.9671996136055327`. Ordinary probabilities may underflow; logarithms are retained. JSON represents a zero probability's log as the string `"-Infinity"`. The Python program is not extracted Lean code and does not certify floating-point rounding.

Lean is pinned to `leanprover/lean4:v4.37.0-rc1` and Mathlib commit `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. To reproduce the build and library axiom inventory, run `lake build` and `lake env lean Audit.lean` from `lean/`. Challenge placeholders are intentional specification holes. Proof-library and Solution files contain no `sorry`, `admit`, added axioms or unsafe proof escape.

## Sources

Hein et al. (2000), discussion p. 276: [author PDF](https://www.stats.ox.ac.uk/~hein/articles/Hein.jmb.00.pdf), [DOI](https://doi.org/10.1006/jmbi.2000.4061).

Wang et al. (2021), *Regeneration-enriched Markov processes with application to Monte Carlo*: [DOI](https://doi.org/10.1214/20-AAP1602), [author manuscript](https://arxiv.org/abs/1910.05037).

Norris (1997), *Markov Chains*, Chapter 2: [DOI](https://doi.org/10.1017/CBO9780511810633). Standard finite-CTMC existence/uniqueness supplies the stated process interpretation of the explicitly derived coefficients; that library is outside the finite-word formalization.
