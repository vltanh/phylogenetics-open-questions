# Verification record

[Lean 4.37.0-rc1](../lean/lean-toolchain) and its [pinned dependencies](../lean/lake-manifest.json) compile the proof library and exported Solution. The [axiom report](axiom-audit.txt) lists the dependencies of library results and their exported counterparts. The proof audit checks all declarations of the local library and Solution. The exported statements pass Comparator with the default Lean kernel, verified Con-Ron and NanoDa.

[Quadrature checks](../checks/verify.py) exercise the full range of the two-lineage moment domain on a rational grid, including endpoints and zero variance. They evaluate basis observation channels, count normalization, likelihood call bounds and inversion of the coalescence probabilities.

[DNA checks](../checks/verify_msci.py) use a direct backwards calculation on nucleotide words. In each finite epoch a Poisson clock bounds the combined mutation and merger rate. A pair can merge without loss only when its words agree. The infinite root uses the jump chain and the uniform ancestral distribution. Comparisons include simultaneous and successive pulses and a beta law via positive quadrature. These floating-point comparisons are numerical tests.

The same script checks exact cancellation of probabilities summed over DNA outcomes, a panmictic pair formula for blocks, rational beta moments, the design contrast, dependent joint laws with identical marginals, parser rejection and Taylor bounds. A donor and hybrid with identical left and root pair rates give an independent formula for the integrated multilocus posterior. The [synthetic example](../checks/loci.json) supplies a regression case for comparing stratum models. See the [proof map](FORMALIZATION.md) and [commands](../VERIFICATION.md).
