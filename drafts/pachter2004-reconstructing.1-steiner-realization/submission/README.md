# Palomar source package

The pinned Lean build and axiom audit passed for the four conditional witness targets. Palomar submission remains pending.

`palomar-source.zip` places the Lean project at its root:

- `lakefile.toml`, `lake-manifest.json`, `lean-toolchain`;
- `SteinerRealization/Defs.lean` and `Main.lean`;
- `palomar/SteinerRealization/Challenge.lean` and `Solution.lean`;
- Comparator configuration and `formalization.yaml` beside those files;
- `scripts/Audit.lean` for a future axiom report;
- paper, scope/review notes, executable checks and license.

The independent Challenge contains four expected theorem holes. The Solution
does not import it. There are zero placeholders or custom axioms in the library
and Solution. The exact external pairwise theorem is an explicit parameter;
the paper's graph/LP/NP applications are outside the formal target.

The theorem targets are:

```
SteinerRealizationChallenge.protected_card_le
SteinerRealizationChallenge.transport_realizes
SteinerRealizationChallenge.finite_realization_reduction
SteinerRealizationChallenge.explicit_table_arithmetic
```

The supplied Comparator permits only `propext`, `Quot.sound`, and
`Classical.choice`, and enables NanoDa for a future validation run. The audited targets depend only on those axioms. Comparator and NanoDa replay remain pending. Exact source inventory
and hashes accompany the archive.

To rebuild the archive from the question directory:

```sh
python submission/build_package.py
```
