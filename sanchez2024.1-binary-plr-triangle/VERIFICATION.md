# Verification record

Checked on 2026-11-29 with Lean `v4.37.0-rc1` and the Mathlib revision recorded
in `lean/lake-manifest.json`.

## Passed

- Direct compilation by the pinned Lean compiler of `Defs`, `Witnesses`,
  `Weights`, `Main`, and `Real`, followed by the separate Palomar Challenge and
  Solution. The final real-valued module, Challenge, and Solution were also
  compiled with `-DautoImplicit=false`, matching the package option.
- `lean/scripts/Audit.lean`: every audited result depends on a subset of
  `propext`, `Classical.choice`, and `Quot.sound`. No `sorryAx`, compiler-trust
  axiom, or custom axiom occurs in the solution proofs.
- `python3 lean/scripts/sync_challenge_defs.py --check`: every model definition
  copied into the independent Challenge exactly matches the library source.
- `python3 checks/verify.py`: all six triples satisfy independently implemented
  reconciliation and LCA checks and have the stated exact directed and symmetric
  component costs.
- LaTeX built the six-page `docs/paper.pdf`; cross-references resolved, no
  overfull boxes or build warnings remained, and every page was rendered and
  visually checked. The final theorem-alignment table includes the exact cost
  and compact positivity declarations.

Only the Challenge contains proof holes: eight intentional statement
placeholders. The solution modules contain none.

Direct compilation used a locally available dependency cache because the
workspace's shared cache had been partially rebuilt. It did not replace any
mathematical proof with an external computation. The finite proofs use
`decide +kernel`; weighted identities and inequalities use ordinary proof terms.

## Comparator: blocked by environment, not passed

The documented command was attempted:

```sh
cd lean
lake env lake comparator --config=palomar/BinaryPLR/comparator.json --json
```

Dependency resolution succeeded. The sandbox could not start the Challenge
build, reporting exactly:

```text
bwrap: loopback: Failed to create NETLINK_ROUTE socket: Operation not permitted
```

Comparator therefore reported failure before statement comparison, axiom
comparison, or its Lean/NanoDa recheck. No sandbox protections were disabled.
The official `--challenge-from-export` / `--solution-from-export` mode was
considered as documented in `lake comparator --help`. Exporting the already
compiled Challenge with the toolchain's `leanexport` was attempted first, but
the exporter was killed with exit signal 9 after writing an incomplete export.
No result from that partial export is used or distributed.

**No successful Comparator or NanoDa run is claimed.** Run the supplied
Comparator configuration on a host supporting bubblewrap before submission.
It is configured to verify all eight Solution statements, the allowed standard
axioms, and the Lean and NanoDa kernels.

## Review limits

This is a proposed resolution pending human review. The model-to-paper
correspondence was checked by the writing agent and the coordinating agent;
that is AI review. No independent human review or endorsement by the source
authors is claimed. In particular, the distinction between the original general
reconciliation class and already least duplication-resolved inputs is explicit
in the paper and README.
