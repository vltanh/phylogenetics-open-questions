# Verification

```sh
python3 checks/verify.py
(cd lean && lake build && lake env lean scripts/Audit.lean)
sha256sum -c palomar-source.sha256
```

The Python checker enumerates orientations of small products and compares the resulting sets with the lifts of factor orientations. It uses transitive closure for raw orientations and arc-deletion reachability for the explicit regular certificates. It also enumerates the fixed-terminal orientations of small crown graphs. [Recorded output](checks/results.json)

[Lean proofs](lean/RegularOrientation/Proofs.lean) verify square commutation, finite source reachability, reachability in each slice, and factorwise orientation. They establish lift and restriction, the degree formula, existence and uniqueness for the designated endpoints of the edge and crown factors, and the existence equivalences for designated and free terminals. The manuscript invokes the published cubic theorems and establishes the polynomial size of the construction and the certificate verifier.
