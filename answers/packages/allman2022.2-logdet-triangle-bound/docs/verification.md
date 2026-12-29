# Verification record

[Lean 4.37.0-rc1](../lean/lean-toolchain) and its [pinned dependencies](../lean/lake-manifest.json) compile the proof library and exported Solution. The [axiom report](axiom-audit.txt) lists the dependencies of library results and their exported counterparts. The proof audit checks all declarations of the local library and Solution. The exported statements pass Comparator with the default Lean kernel, verified Con-Ron and NanoDa.

[Finite and mixture checks](../checks/verify.py) enumerate replicated binary laws using exact fractions, verify the second moment, exercise a finite exchangeability counterexample and test the rational matrix screen. The numerical tests integrate reversible site distributions under different clocks and stationary probabilities, including a finite triangle example with normalized sister coordinate about 0.4999708546.

[Region checks](../checks/verify_regions.py) test excluded boundaries exactly, draw interior ratio triples, construct ages and rates and use a numerical eigendecomposition of the generator to reconstruct their pattern determinants. These are checks of the formulas, separate from the proof. The [proof map](FORMALIZATION.md) gives the formal scope and the [commands](../VERIFICATION.md) reproduce the checks.
