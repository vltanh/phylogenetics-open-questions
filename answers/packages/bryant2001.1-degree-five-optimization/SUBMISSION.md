# Palomar submission handoff

The complete fixed-degree claim for `bryant2001.1` has passed the pinned Lean
build, the enforcing 217-declaration audit and all 24 Comparator targets with
both NanoDa and Lean default kernels. It has not been externally submitted.

The repository package is `drafts/bryant2001.1-degree-five-optimization`.
The extracted archive places that package's contents at its root. In either
package, the selected project is `lean`, the Comparator configuration is
`lean/palomar/DegreeFive/comparator.json`, the metadata is
`lean/palomar/DegreeFive/formalization.yaml`, and the paper is `docs/paper.pdf`.
`PALOMAR.json` records these coordinates. Use the final reviewed integrated
commit when preparing any external submission; the historical scoped source
revision records the earlier draft rather than the repaired package.

Run the companion checks from the question directory:

```sh
python checks/verify.py
python lean/scripts/check_interfaces.py
python checks/check_submission.py
python checks/package_submission.py --check
```

The metadata checker uses Python 3.11+, PyYAML and jsonschema. Reproduce the
formal checks from `lean/`:

```sh
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/DegreeFive/comparator.json
```

Lean/Mathlib are pinned to `v4.37.0-rc1`; the Mathlib revision is
`31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. The audit imports every library
module and Solution with `import all`, excludes Challenge, and permits only
`propext`, `Quot.sound` and `Classical.choice`.

`palomar-submission.zip` contains the complete source/PDF payload and
`PAYLOAD.sha256`. Rebuild it with `python checks/package_submission.py`.
`palomar-submission.zip.sha256` records the byte-reproducible archive hash.
The coordinate file and archive outputs are excluded from their own payload.

The formal targets verify the new finite combinatorics. Published Bryant–Steel
tree/table and quartet-DP results remain credited mathematical background.
RAM accounting, rational bit complexity, the interval illustration and
Python/trie extraction remain outside the kernel claims. REVIEW.md records
source alignment and scope. No external Palomar acceptance, human specialist
review or source-author endorsement is claimed.
