# Verified local package and standalone archive

**Catalogue status: Partial. Supplied-law advance: verified.** The full pinned build, all twenty original targets, con-ron, NanoDa and the default Lean kernel pass. The enforcing audit checks 212 public/private declarations with only the three standard permitted axioms. The literal unspecified same-group sampling law and higher composite grouping remain unresolved. See docs/AUDIT.md and checks/integration-verification.json.

The standalone source archive is submission.zip, with MANIFEST.sha256 and submission.sha256. The package includes the manuscript/PDF, seven-module proof library, independent Challenge/Solution, original comparator configuration, metadata, pinned manifest, numerical scripts, requirements, official schema and Apache-2.0 license. No external registry submission or acceptance is claimed.

```sh
python3 checks/package.py --check
cd lean
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/SokalDrop/comparator.json
```

`python3 checks/package.py` regenerates the deterministic archive; check mode compares its exact expected bytes and manifest without reexecuting Lean. Run `checks/verify.py` using the pinned NumPy/SciPy environment for the independent numerical checks. The integrated project path is drafts/sokal1958.1-selective-correlation-drop/lean, or lean/ within the unpacked standalone directory. Intentional Challenge holes are excluded from the package audit.
