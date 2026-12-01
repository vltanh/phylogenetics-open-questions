# Source, mathematical and formalization audit

Verification date: 1 December 2026 (America/Chicago).

## Original question and coverage

The complete published 2019 arXiv v3 source was read directly. Page 2 defines topological trees by suppressing unary vertices, defines d-ary as maximum outdegree d, and uses ordinary leaf-subset density and its asymptotic maximum. Page 3 lists I3(E4^3)=6/13 and explicitly leaves d>3 unknown; Figure 3(d), p4, shows the root with a cherry and two single-leaf branches. The formal Valid predicate has the same internal outdegree range 2..d. This is distinct from Figure 3(a)'s Q4, the target of catalogue row .2.

The manuscript gives I4=4/7, every Id=18/31 for d≥5, and unrestricted J=18/31. The finite upper bound covers every valid finite host, and complete four-ary/five-ary sequences attain the constants as ordinary density limits. Hence it answers the literal d>3 question. The status is **Claimed**: no published complete answer to those cases was found in the bounded review, and these are our unpublished values.

The 2021 follow-up's Theorem 1.2 proves matching-degree even-tree values. Its Theorem 4.3, pp.19–20, requires balanced branch sizes including empty slots; the padded vector(2,1,1,0,...) fails that condition. The extension for fewer nonempty balanced branches gives the upper bound 6(d−2)/(6d−5) here: 12/19 for d=4 and 18/25 for d=5, rather than the new exact constants. Its general supremum framework is credited background. The 2025 sums-of-squares paper concerns binary hosts. Search limits and duplicate review are recorded in repository-audit.md.

## Faithfulness and repairs

All 36 original theorem and lemma headers are preserved, after normalizing whitespace and the deprecated finite-sum binder `in` to `∈`. Mathematical definition bodies are unchanged apart from whitespace. Spaces prevent intended inequalities such as `≤ moment` and `≤ s` from being parsed as unrelated notation. All sixteen Challenge/Solution statements and the copied definitions remain synchronized.

Proof repairs supply explicit averaging coordinates a/2 and a/2 in the existing replacement lemma, retain the nonempty support's cardinality fact before destructuring it, make compact-minimizer continuity explicit, remove a redundant rfl, and give an explicit leaf-sum function. The two density-limit proofs use typed continuous numerator and denominator functions before division. They follow the original root-allocation identity, strict smoothing argument, compact minimum, finite induction, exact complete-tree recurrence and continuity proof. No hypothesis, range, model, coefficient, denominator, conclusion or proof route was changed.

## Measured checks

| Check | Result |
|---|---|
| Complete pinned build | Passed, batch 3710; Lean v4.37.0-rc1 |
| Mathlib | 31ce06eaadf4a200c0e1407c5f10953cf606b8f8 |
| Original compared targets | All 16 accepted by NanoDa and default Lean kernel |
| Enforcing audit |154 declarations; all five legacy library modules and Solution explicitly imported; public/private declarations enumerated from module data; Challenge excluded |
| Axioms | Only propext, Classical.choice, Quot.sound |
| Original theorem/lemma statements | All 36 preserved |
| Independent enumeration |1,408 hosts across repeated arity classes;75,754 actual four-leaf restrictions |
| Quartic and allocation arithmetic |28,628 integer partitions of total size ≤30 |
| Complete-tree exact counts | 18 cases, arities4/5 and heights0..8 |
| Finite optimizer | Arity5 through order20; agrees with independent leaf restriction at small orders |

The analytic quartics and the real-parameter smoothing reduction are general theorems, not a finite grid inference. The Python finite optimizer is supplementary and is not extracted from Lean or a formalized complexity result.

## Formal boundary

The concrete recursive finite tree counts explicit(2,1,1) leaf allocations plus selections entirely inside a child. The moment recurrence is proved from that definition. Density is the ordinary24c/[n(n−1)(n−2)(n−3)], and main statements are greatest attained limits along growing valid recursive trees. The manuscript's leaf-set allocation argument explains the representation. A separate graph-isomorphism/quotient construction and the general published convergence theory for per-order maxima are not formalized here. These boundaries are unchanged from the original package; no surrogate recurrence or desired extremal inequality is assumed.

Only Challenge has intentional proof holes. No solution sorry, admit, custom axiom, unsafe code or native_decide occurs. Source synchronization, the official metadata schema, rebuilt PDF and byte-verified deterministic archive complete the package checks. No external registry submission, source-author endorsement, human specialist review or proof of priority is asserted.
