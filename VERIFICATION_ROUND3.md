# Verification receipt: third hardness batch

Date: 29 November 2026. Base commit:
`0960bcc7ac47dc7e28b8be676aaefecac5665507`.

## What was checked

Three research agents worked on separate questions. The coordinating agent
reviewed the mathematical arguments, the source models, and the correspondence
between the paper claims and Lean statements. A separate agent cross-reviewed
the alignment and common-outgroup proof sources. Primary-source inspection
included the exact-cubic extension of the Vertex Cover/Independent Set hardness
theorem; bounded degree alone would not justify the network construction.

| Package | Palomar targets | Independent finite evidence |
| --- | ---: | --- |
| One-letter star guides | 11 | All 32,768 six-vertex graphs and 70 guides: 2,293,760 comparisons; 491,120 literal column-alignment/guide comparisons; 8,192 metric triangles; 1,470 graph shortest paths. |
| Common-outgroup MinIS | 22 | 42,226 literal rooted trees; exact optima for 28,263 covered pair graphs; 145,476 injection pairs; 32 family instances. |
| Switching pruning | 17 | 2,903 rooted DAGs; 15,018 switchings; 178,878 arbitrary forbidden-set queries; 75 cubic-source networks, 76,872 switchings, and 900 weighted optimum pairs. |

The root's independently written checker additionally verifies 20,269
interior forbidden-set queries across 2,902 rooted DAGs and 15,017 switchings.
Its full report is [checks/independent_round3.json](checks/independent_round3.json).
Per-question reports and runnable enumerators are included in each directory.
These checks exercise literal objects, rather than merely comparing two
copies of a claimed score formula.

Static checks compare Challenge/Solution target statements, theorem-free
definitions, proof-library imports, toolchain pins, and absence of admissions
or custom axioms in supplied proofs. All three metadata files validate against
the official v0.4 schema. Fifty statements are registered in total. All three
five-page manuscripts were rendered and visually inspected.

The [integration checker](checks/check_hardness_round3.py) checks these
interfaces, catalogue references, dependency pins, PDFs, and records the
results in [checks/package_round3.json](checks/package_round3.json). Archive
verification is separate so the source checksums do not depend on themselves.

## Formal status

**Source-reviewed and uncompiled.** Lean compilation was not requested and was
not run. No successful elaboration, kernel check, runtime axiom audit,
Comparator run, or NanoDa run is asserted. No human review or exhaustive
publication-priority certification is asserted. External hardness theorems
are cited mathematical inputs to paper-level complexity consequences, not
axioms inserted into Lean.

The formalized scope is the finite mathematics stated in each theorem map.
The manuscripts separately identify complexity-class arguments, running-time
analyses, and standard model correspondences supplied in prose. In particular:

- The star-guide reduction uses a growing input alphabet and metric table;
  it does not establish fixed-alphabet hardness or multiplicative APX-hardness.
- The common-outgroup algorithm covers that complete subclass. Its negative
  approximation results concern BUILD, including two-tree nonbinary consensus;
  the general approximability of MinIS remains unresolved here.
- The pruning objective is measured before unary suppression. It is not the
  deep-coalescence score, and the full reconciliation dynamic-programming
  extension remains open.

## Reproduction

```sh
python3 checks/check_hardness_round3.py --schema /path/to/formalization-v04-schema.json
python3 checks/independent_round3.py
python3 jansson2012-complexity.6-common-outgroup/checks/verify.py
python3 -B wawerka2021.2-switching-pruning/checks/verify.py
python3 checks/package_hardness_round3.py --verify
```

The individual package READMEs give executable examples and the outstanding
Lean/Comparator commands. The formal replay remains outstanding even when
all Python checks pass.
