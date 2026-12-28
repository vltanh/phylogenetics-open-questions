# Verification record

Checked on 2026-11-29 with Lean `v4.37.0-rc1` and the Mathlib revision recorded
in `lean/lake-manifest.json`.

## Passed

- Direct compilation by the pinned Lean compiler of `Defs`, `WitnessDefs`, `Witnesses`,
  `Weights`, `Main`, `RealDefs`, and `Real`, followed by the separate Palomar Challenge and
  Solution. The final real-valued module, Challenge, and Solution were also
  compiled with `-DautoImplicit=false`, matching the package option.
- `lean/scripts/Audit.lean`: every audited result depends on a subset of
  `propext`, `Classical.choice`, and `Quot.sound`. No `sorryAx`, compiler-trust
  axiom, or custom axiom occurs in the solution proofs.
- `python3 lean/scripts/sync_challenge_defs.py --check`: the Challenge imports only
  canonical definition modules; all eight theorem statements match the Solution.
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

## Comparator: accepted, including both kernels

The clean sandboxed build in [GitHub Actions run 46278119417](https://github.com/vltanh/phylogenetics-open-questions/actions/runs/46278119417/job/141395902434)
accepted all eight targets at commit `9adb75714a3b9711d2d048edda75112f1209d771`.
The complete report is [docs/comparator-ci-report.json](docs/comparator-ci-report.json):
`sandboxed: true`, statement comparison and axiom checks successful, and both
`Lean default` and `nanoda` kernel reports successful. Comparator built and
exported Challenge and Solution from a checkout with no project build cache.

The Challenge imports the same pure model definitions as the Solution, without
importing research proofs. This avoids elaboration-generated auxiliary
constants differing between copied definitions. The synchronization script
audits that import boundary and exact theorem statements.

An earlier local attempt was blocked by the host's NETLINK_ROUTE restriction;
the historical report is retained separately. An initial CI comparison also
exposed the copied-definition issue. Neither unsuccessful attempt is treated
as verification. The accepted run above used the required bubblewrap sandbox
without disabling any protection.

## Review limits

This is a proposed resolution pending human review. The model-to-paper
correspondence was checked by the writing agent and the coordinating agent;
that is AI review. No independent human review or endorsement by the source
authors is claimed. In particular, the distinction between the original general
reconciliation class and already least duplication-resolved inputs is explicit
in the paper and README.
