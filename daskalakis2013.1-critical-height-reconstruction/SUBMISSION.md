# Palomar handoff

The submission-ready targets are the 43 certificate theorems listed in
`lean/palomar/CriticalHeight/comparator.json`. Their independent statements and
supporting definitions are in `Challenge.lean`; the matching proof wrappers are
in `Solution.lean`.

Project path:

```
daskalakis2013.1-critical-height-reconstruction/lean
```

Comparator configuration:

```
palomar/CriticalHeight/comparator.json
```

Metadata:

```
palomar/CriticalHeight/formalization.yaml
```

The packet deliberately does not present the manuscript's CTMC construction or
the published distorted-tree assembly theorem as proved Lean targets. See
`COVERAGE.md` for their exact boundary. The strongest target is
`marked_reconstruction_certificate`: it derives the four-term risk for an
infinite-support history law from actual finite Markov marking laws. Conditional
bias, variance and zero cross moments are derived. Prefix moments, deterministic
homology realization, and the global observed-state projection equality remain
explicit interfaces; the packet does not claim their CTMC construction.

Before external submission, run the pinned Lean build, executable axiom audit,
using the commands in the README, then configure and run Comparator/NanoDa.
None has been run in this pass.
The only allowed kernel axioms in the comparator configuration are `propext`,
`Quot.sound`, and `Classical.choice`; this is a policy list, not a completed
dependency report.

No Palomar registration, upload, acceptance, or original-author endorsement is
claimed. The deterministic `submission.zip` contains the paper, sources,
metadata, exact checks, license and per-file SHA-256 manifest.
