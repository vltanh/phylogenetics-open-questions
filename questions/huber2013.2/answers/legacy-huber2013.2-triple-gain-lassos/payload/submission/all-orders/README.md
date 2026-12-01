# All-order fixed-topology subtree lasso Palomar supplement

Catalogue question: huber2013.2. Status: Partial. The five-target Mathlib-only
Challenge/Solution matches the general linear-observation proof in
docs/all_orders_rank_addendum.md and its PDF.
Theorem A covers unrooted tree edge weights; Theorem B covers rooted equidistant
heights. The combinatorial tree cut and height-matrix interpretations, rank
algorithms, and representable-matroid greedy are paper-level boundaries.
The kernel/weight-lasso equivalence is formalized from explicit rich-domain
hypotheses. No topology inference or general corralling theorem is claimed.

No Lean compilation, kernel, Comparator, NanoDa or Palomar execution has
been performed. Only the Challenge has intentional submission holes.
Existing eight-target sparse-triple package in PR #461 is unchanged.
Test: python3 checks/all_orders_rank_check.py.
