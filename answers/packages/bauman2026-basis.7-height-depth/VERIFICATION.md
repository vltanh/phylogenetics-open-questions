# Verification

Run `python -B checks/verify.py` and compare with [results.json](checks/results.json).

The independent uniform forward leaf-splitting checker represents 409,114 equally weighted histories across sizes one through ten. It verified every mean and covariance of the five-index joint output at those sizes, in addition to the exact height laws. Eight selected height-depth coordinate tables matched the directly enumerated counts. The small-size affine representation and the repeated-leaf-graft obstructions were checked. The six-leaf (B_1) mean and variance agree with the values in #597, and the new exact (B_1,B_2) covariance there is (1319/21600). The CLI output was exercised at six leaves.

The manuscript was rendered from TeX to PDF. Palomar schema, paired statement headers, immutable dependency revisions, deterministic archive and extracted replay were checked. Lean and Comparator compilation were deferred. Challenge and Solution each have eight placeholders. The Lean draft covers the key representations, the general affine obstructions, the indistinguishable-profile witnesses, and the height-conditioned root-split identity. The efficient implementation and storage proof remain manuscript and reference-code results.
