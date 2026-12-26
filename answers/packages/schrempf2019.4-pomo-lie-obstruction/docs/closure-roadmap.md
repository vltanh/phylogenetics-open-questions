# PoMo closure continuation: unfinished directions

This note records work beyond the paper's proved scope. The manuscript and Palomar targets claim the scalar-line obstruction, an ambient column-envelope upper bound, and rank-one product extraction. **No exact enlarged Lie algebra or dimension formula is claimed.**

## Candidate exact closure

Let D be the common chain-drift matrix and let W be the span of D^j e_(F_a) over all fixed alleles and all nonnegative powers. The candidate sharp description, assuming every chain rate r_i is nonzero, is

    generated Lie algebra = R D + { A : A 1 = 0 and every column of A lies in W }.

The row-sum condition is essential. The verified ambient envelope omits that condition and is necessarily broader in general. The candidate cannot be obtained merely by comparing numerical dimensions.

A constructive route was developed and independently checked algebraically, but the full concrete bridge is unfinished:

1. For E = e_u(e_v-e_u)^T, u ≠ v, the formal rank-one lemma extracts ED and DE from Lie brackets once E and D belong to the generated space.
2. Starting with a single boundary-mutation edge F_a → P_(ab,0), the product ED is the three-term nearest-neighbor drift recurrence. Dividing by a nonzero r_i propagates the edge to the next count, eventually reaching F_b. The reverse boundary covers the other orientation.
3. The formal identity [E_(u,v),E_(v,w)] + E_(u,v) = E_(u,w), for u ≠ v and w ≠ u, transfers fixed-source controls between allele-pair chains. This should generate every fixed-source zero-row-sum rank-one matrix.
4. From D^j e_(F_a) f, with f 1 = 0, use
   D^(j+1)e_(F_a)f = [D,D^j e_(F_a)f] + D^j e_(F_a)(fD).
   The last row functional still has sum zero because D1=0.
5. Linearity and a column decomposition then give every zero-row-sum matrix with columns in W. The other containment follows from D-invariance of W.

The remaining Lean work is the uniform drift-row recurrence, the bridge from arbitrary directed mutation arrays to individual boundary edges, propagation through all finite chain indices, and the finite rank-one decomposition. Degenerate alphabets require separate trivial cases. No placeholder for this equality is included in the production library or submission Solution.

## Uniform rectangle certificate

For any four ordered alleles a < b < c < d and any polymorphic count i, consider the row functional

    h_i = e_(ac,i)^T - e_(ad,i)^T - e_(bc,i)^T + e_(bd,i)^T.

A promising direct certificate is h_i(D^j e_(F_x)) = 0 for all j and fixed alleles x. At a common count, all four chains have identical internal coefficients. Their lower boundary terms cancel as F_a−F_a−F_b+F_b, and their upper boundary terms cancel as F_c−F_d−F_c+F_d. Thus the family of rectangle relations is preserved by drift.

Formalizing this recurrence would certify W is a proper subspace for every K ≥ 4 and N ≥ 2, including the DNA case, without any nonzero-rate assumption. This observation is recorded as a next proof target; it is **not a proved theorem in the current Lean package**.

## Computation and limits

The exact checker constructs W by rational elimination until drift invariance is reached. It tests 27 combinations of K=2,…,4, N=2,…,4, and Moran/signed/partially-zero profiles. It checks generator-column containment, envelope commutator images, nested commutators, and rank-one extraction.

Earlier exploratory modular-rank calculations suggested additional dimension patterns for symmetric Moran drift, but those calculations were not characteristic-zero dimension proofs and are not included among manuscript claims. General drift profiles need not have the same symmetry or dimension.

## Next research questions

- Complete and independently verify the proposed exact closure with zero row sums.
- Prove properness through the rectangle certificate and determine its full set of independent relations.
- Give a finite Krylov-basis algorithm with a proved termination bound and characterize its dimension.
- Determine the nonnegative-rate cone of the resulting Lie algebra and assess whether its additional transitions have a useful population interpretation.
- Allow independently changing drift profiles; the current classification fixes the profile and permits only a common scalar drift factor.
