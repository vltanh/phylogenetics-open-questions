# Palomar submission interface

**Status: Partial; source-reviewed and uncompiled.** This package contains the eight elementary targets corresponding to Lemma 2.1 through Corollary 3.4 of the accompanying paper. The representation-theoretic and polynomial-ideal applications remain paper proofs with an explicit formalization boundary.

`Challenge.lean` imports only Mathlib and independently contains the shared definitions and exact target signatures. Its eight intentional `sorry` terms are submission targets. `Solution.lean` imports only Mathlib and copies all six proof modules in dependency order; it contains no admissions or custom axioms. Both files consistently use `CompatibleEdgesChallenge`, including the inductive types.

`comparator.json` selects the eight targets and permits only `propext`, `Quot.sound`, and `Classical.choice`. NanoDa checking is configured. Neither Comparator nor NanoDa has been run. `formalization.yaml` validates against the official v0.4 schema copied to `scripts/formalization-v0.4.schema.json`.

From the Lean project directory, the static interface check is:

```sh
python scripts/sync_interfaces.py --check
```

If its Python dependencies are unavailable, install the versions in `scripts/requirements.txt`. Running the script without `--check` regenerates the Challenge, Solution, comparator configuration, and deferred axiom-audit script from the proof library. It does not compile Lean.

The following verification remains to be performed after compilation is desired:

```sh
lake build
lake env lean scripts/Audit.lean
```

Then run Comparator with `comparator.json`. No elaboration, kernel acceptance, executed axiom audit, or Palomar acceptance is claimed by this source-reviewed draft. Dependency revisions are pinned in the project manifest.
