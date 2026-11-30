# Status: Claimed

## Claimed result

The small compatible subsets in the construction used for Alon–Snir–Yuster (2014), Theorem 6.3, are fully closed. A stronger topology-independent sufficient condition is proved: every subfamily S of size at least two covers at least |S| + 4 taxa. The conclusion is hereditary and allows every resolution on every missing support.

The finite formal statement preserves the exact input family, its cardinality m, local threshold k, and rational global score bound b. It upgrades the twofold-coverage and support-separation witness to full local closure. This is the scope of the main paper and the fourteen compared declarations.

## Explicit background dependency

The semantic Lean statements take SlimCompatibilityTheorem as an argument. This is Grünewald's published slim-compatibility theorem for quartets, expressed with concrete binary trees and quartet display, together with extension by unused taxa.

The paper proves the new consequence using that published theorem. The Lean draft does not prove the background theorem or all standard representation facts connecting the tree encoding to graph trees. No custom axiom or hidden admission substitutes for these facts. Because the background is a hypothesis, an eventual successful axiom printout would not establish it.

ASY's probabilistic existence theorem is also a cited input when interpreting the finite witness-upgrade theorem asymptotically. The package proves the deterministic upgrade, not a fresh Lean construction of those random witnesses.

## Supplementary strengthening

The companion threshold note gives a complete mathematical probability argument for a local threshold of order n/√log n. It is marked Partial formalization and is outside the main-paper and Comparator claims. The deterministic bad-event equivalence and its implication to closure are formal targets; the probability space, union bounds, asymptotic limit, and global Chernoff bound are not.

## Completed checks

- Source review of all support cases and both branches of the semantic closure argument.
- Independent second-agent review of the core definitions and deterministic argument.
- Exact comparison of all fourteen Challenge/Solution target headers.
- Byte-for-byte comparison of copied canonical definitions.
- Static scan for solution holes, custom axioms, unsafe declarations, and native evaluation escapes.
- Exhaustive literal-tree closure and missing-support checks through seven taxa.
- Exact finite enumeration of the companion's support union bound.
- Main-tree, PR, branch, and primary literature audit.

## Not performed

- Lean elaboration, compilation, or kernel replay.
- Executed axiom audit.
- Comparator or Nanoda.
- Palomar submission, editorial review, or registration.
- Human expert review.

The source is a complete proof draft for the stated conditional deterministic theorems. “Claimed” records the mathematical research status; it does not mean kernel verified.

## Further work

The most direct formal extension is to prove or import the published slim theorem in the concrete tree representation, eliminating the background parameter. The probability argument in the companion note can then be formalized separately. Improving or proving optimal the n/√log n local scale remains open in this package. No hardness, efficient reconstruction algorithm, or characterization of all closed quartet families is claimed.
