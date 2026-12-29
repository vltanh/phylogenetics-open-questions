# Verification record

Date: 29 November 2026. Lean and Mathlib: `v4.37.0-rc1`.

| Check | Result |
| --- | --- |
| Direct Lean compilation of Defs, Query, Construction, Count, Dimension, Main, Randomized | Passed |
| Independent Palomar Challenge | Passed; eight intentional statement placeholders |
| Palomar Solution | Passed; no omitted proofs |
| Axiom audit of all 17 exported/main proof steps | Only `propext`, `Classical.choice`, `Quot.sound`; no `sorryAx` |
| Exact copied-definition synchronization | Passed |
| Supplementary finite checks | 96 parameter pairs; 7,912 critical flips; passed |
| Paper PDF | Five pages; references resolved; visually checked |
| Challenge/Solution export with bundled `leanexport` | Passed |
| Comparator statement comparison (all eight targets) | Passed |
| Comparator permitted-axiom check | Passed |
| Sandboxed independent Lean-default and NanoDa replay | Blocked before kernel startup by the container sandbox |

The direct compiler commands used one worker (`-j 1`) and
`-DautoImplicit=false`, compiling each file to its own `.olean`. The portable
`lean/scripts/verify.py` records this module order for reproduction. A fresh
`lake build` was not used as an additional verification gate. Dependency
artifacts were supplied by the pinned Mathlib cache.

The source statements match the manuscript as documented in the README's
paper-to-theorem map. Compatibility is defined by laminar column supports;
the classical equivalence with tree realization is cited background.
Randomized algorithms use a finite uniform seed space. The finite Python
checks supplement the uniform proofs and make no claim about all inputs.

## Independent replay limitation

The exact machine-readable result is in
[comparator-report.json](comparator-report.json). Comparator's sandbox stayed
enabled. Both its Lean-default and NanoDa subprocesses failed to start with:

```text
bwrap: loopback: Failed to create NETLINK_ROUTE socket: Operation not permitted
```

Thus the overall Comparator exit status is failure, even though statement
comparison and permitted-axiom checking succeeded. The report does not show
a kernel rejection of the exported proof: the kernel processes never started.
No sandbox bypass was used. Direct Lean source compilation and the axiom
audit passed separately. Re-run `python3 scripts/compare_exports.py` from
`lean/` in an environment that permits Comparator's sandbox to complete this
additional independent replay check. The recorded export-input run does not
claim a fresh source rebuild inside Comparator.
