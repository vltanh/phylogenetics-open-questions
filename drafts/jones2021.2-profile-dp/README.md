# An explicit response-profile algorithm for maximum parsimony distance

**Status: Claimed — constructive answer to `jones2021.2`; uncompiled Lean draft.**

Jones, Kelk and Stougie asked for an explicit fixed-parameter algorithm that
does not apply a kernel reduction. This package supplies a dynamic program on
the display graph of the original two unrooted binary phylogenetic trees. It
keeps complete responses to the minimizing boundary colors, normalizes each
response by its minimum, and retains the largest offset for each profile.
The algorithm returns the distance and a witnessing character.

The [paper](docs/paper.pdf) gives the transitions, their correctness proofs and
the full parameter calibration. For a bag containing `s` maximizing and `r`
minimizing vertices, at most

```text
q^s (3r + 1)^(q^r)
```

records are retained. Published state, agreement-forest and treewidth bounds
turn the explicit bounded-state algorithm into an FPT algorithm in the full
distance. **The fact that maximum parsimony distance is FPT was already known.**
The proposed contribution is the constructive recurrence on the original
display graph. No improved asymptotic bound or practical speed advantage is
claimed.

## Contents

| Component | Location |
| --- | --- |
| Draft paper and source | `docs/paper.pdf`, `docs/paper.tex` |
| Finite response and graph-score proof library | `lean/ProfileDP/` |
| Independent 19-target Challenge, Solution and metadata | `lean/palomar/ProfileDP/` |
| Exact algorithm with witness recovery | `checks/profile_dp.py` |
| Independent oracle comparisons | `checks/verify.py`, `checks/results.json` |
| Literature audit and precise scope | `RESEARCH.md`, `STATUS.md`, `PROOF_MAP.md` |
| Verification and handoff instructions | `VERIFICATION.md`, `SUBMISSION.md` |
| Palomar-ready archive and integrity records | `submission.zip`, `MANIFEST.sha256`, `submission.zip.sha256` |

## Run the algorithm

```sh
python3 checks/profile_dp.py examples/quartet.json --states 2
python3 checks/profile_dp.py examples/quartet.json
python3 checks/verify.py
```

The implementation uses Python's standard library. The example returns
distance one together with a character and independently recomputed Fitch
scores. `--states q` computes the exact distance restricted to at most `q`
states. Without that option, a supplied agreement forest is checked and used
to bound the alphabet; otherwise `q = number of taxa` gives an exact fallback.

The default min-fill elimination order is a heuristic. The theoretical FPT
guarantee uses the credited agreement-forest approximation and bounded-width
decomposition subroutines. Those subroutines are not reimplemented here;
the program accepts and checks the resulting forest and elimination orders.
The fallback remains exact but does not carry that parameterized runtime
guarantee.

## Formal verification boundary

**Lean was source-reviewed, not compiled or kernel checked.** The package has
19 matching public proof targets, an independent Challenge, a Solution, pinned
dependencies, an axiom-audit script and a Comparator/NanoDa configuration.
Their execution and external Palomar submission remain pending.

The formal draft proves the finite graph game identity, boundary sensitivity,
profile compression, the exact response-family identities for every transition,
and the inductive correctness, optimum preservation and attainability of the
complete response-program evaluator. It also proves the finite record bound
and the conditional parameter arithmetic. The paper's standard construction
from a valid nice graph decomposition to that program is an explicit interface;
its graph/set bookkeeping and a refinement proof for the Python implementation
are not formalized. Literature theorems are credited inputs, not hidden axioms.

The accompanying [proof map](PROOF_MAP.md) identifies each formal target and
these limits. The PR should remain a claim until independently reviewed.
