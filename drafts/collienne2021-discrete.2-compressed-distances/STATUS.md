# Result status: Claimed

## Original scope

Catalogue question `collienne2021-discrete.2` asks:

> Is there an algorithm that computes the distance between any two trees in DCTm with better running time than FindPath+ (O(mn)), for instance via an invariant that determines the distance without computing a shortest path?

Source: Collienne et al., *Discrete coalescent trees* (2021), Sections 4.3 and 5, [DOI](https://doi.org/10.1007/s00285-021-01685-0).

## Established result

An exact algorithm for **every valid input pair** on n taxa uses O(n²) word operations and O(n) working words, with O(log(m+1)+log(n+1))-bit words and binary-encoded heights. The scalar distance does not require expansion of a potentially Θ(mn)-long path. An optional shortest-path certificate has at most 2(n−1)² blocks.

This removes the linear dependence on m in the original general bound. Since valid inputs require m≥n−1, it never worsens the stated asymptotic operation bound and improves it when m/n grows. It matches the quadratic order when m=Θ(n); a subquadratic RNNI algorithm was not required by this question.

## Remaining gap and confidence

No mathematical subcase of the stated general distance-computation task is intentionally left unresolved. “Claimed” marks a proposed complete research answer, not external acceptance. Lean proofs were source-reviewed but **not compiled**; kernel verification, runtime axiom inspection, Comparator/NanoDa execution, and human peer review remain outstanding. The published FindPath+ optimality theorem is explicitly credited as background.

## Next step

The appropriate next step for this result is formal elaboration and independent mathematical review. Further research can seek subquadratic dependence on n, but that is a stronger problem. The ranked/discrete research track moves to an untouched question rather than presenting that stronger improvement as an outstanding part of this answer.
