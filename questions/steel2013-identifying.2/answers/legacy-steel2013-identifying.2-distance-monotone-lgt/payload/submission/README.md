# Palomar submission package

**State:** prepared source package; source-reviewed, uncompiled Lean draft.
**Catalogue label:** Partial. **Scoped mathematical claims:** Claimed.
No external submission, successful Lean build, Comparator run, NanoDa check,
or extracted used-axiom audit has occurred.

`palomar-submission.zip` contains this one question's files. It preserves the
reference layout: the Lean project root is `lean/` inside the archive, and the
paper is `docs/paper.pdf`. The standalone Challenge, Solution, Comparator config,
and v0.4 metadata are under `lean/palomar/DistanceLGT/`.

## Contents and integrity

- 26 substantive target statements, including literal generator identities,
  dynamic cone preservation, infinite Poisson flow, finite schedules, limiting
  margins, fork sharpness, and exponential-decay implications.
- Verbatim definitions shared between the proof-source environment and the
  independent Challenge environment. Solution imports `DistanceLGT.Sharp` and
  does not import Challenge.
- Toolchain `leanprover/lean4:v4.37.0-rc1`, Mathlib tag `v4.37.0-rc1`, and complete
  dependency manifest; Mathlib commit
  `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`.
- Source-review report, exact/numerical checker, prior-work audit, manuscript,
  and original definitions/proofs.
- `MANIFEST.sha256` records every packaged source/PDF file; `SHA256SUMS` records
  the zip digest. No `.lake`, toolchain binary, or cache is shipped.

From the question directory, these commands regenerate and inspect the package:

```sh
python checks/check_package.py
python submission/build.py
python checks/check_package.py --check-archive
```

Running the build twice with unchanged inputs produces identical bytes. The
already-built PDF is included as an input; changing a separately generated PDF's
timestamps can legitimately change the archive checksum. These scripts perform
no network submission.

## Validation still to perform

Use **separate extracted copies** for ordinary development and Comparator.
Do not copy an existing `.lake` directory into the Comparator copy.

In a development copy's `lean/` directory, once the pinned Lean toolchain is
installed, ordinary elaboration and the used-axiom audit are:

```sh
lake update
lake exe cache get
lake build
lake env lean scripts/Audit.lean
```

Inspect any elaboration errors and the actual axiom output. Deliberate `sorry`
placeholders occur only in Challenge, not in any proof source or Solution.
If successful, update the review metadata with actual evidence rather than
treating the static admission scan as kernel verification. The current metadata
intentionally omits actual used-axiom fields. The intended permitted axioms are
the standard `propext`, `Quot.sound`, and `Classical.choice`.

In a **fresh** extraction's `lean/` directory, with **no existing `.lake`**, run
the Comparator built into the pinned Lake toolchain:

```sh
lake comparator --config=palomar/DistanceLGT/comparator.json
```

This command requires the supported nonprivileged Linux sandbox environment
with `bwrap`, and the pinned toolchain's binaries, including `nanoda_bin`, on
`PATH`. No separately added Comparator dependency is required. It must be run
in the fresh copy rather than the development copy where cache/build steps have
already populated `.lake`. The configuration enables NanoDa but no successful
NanoDa result is claimed.

After successful validation, submit the checked Lean project and metadata plus
the accompanying paper using the destination's current submission interface.
The package does not claim that preparing the archive itself constitutes
submission or acceptance. Authorship attribution is left for the maintainer.

## Formal scope to disclose with submission

The submitted draft proves concrete deterministic results for the literal
four-species generator, its exact finite Poisson flows, schedule composition,
bounded-mass limits, and closed forms. The paper records CTMC interpretation,
existence of integrable-rate step approximations, older three-taxon consistency,
and standard sampling facts as literature dependencies. The central invariant
cone and positivity are proved from the explicit dynamics, not assumed as
hypotheses. Arbitrary numbers of species and a full arbitrary-profile fork
classification remain open here.
