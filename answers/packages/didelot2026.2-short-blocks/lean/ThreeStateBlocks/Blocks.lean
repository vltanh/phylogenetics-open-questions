module

public import ThreeStateBlocks.Interpolation

set_option autoImplicit false

@[expose] public section

noncomputable section
open scoped BigOperators
open Finset
open scoped Matrix

namespace ThreeStateBlocks

variable {K : Type*} [Field K] {n : ℕ}

lemma pairWord (u : Fin 4) : word2 u = [firstBit u,lastBit u] := by
  fin_cases u <;> rfl

/-- `lem:split` Cut the likelihood at the middle hidden state, retaining the last transition. -/
theorem splitBlock (pi : Vec K n) (P : Mat K n) (p : Vec K n) :
    block pi P p = front pi P p * tail P p := by
  ext u v
  rw [Matrix.mul_apply]
  simp only [block, prob, List.foldl_append, front, tail, pairWord v,
    List.foldl_cons, List.foldl_nil, advance]
  rw [sum_comm]
  simp only [← mul_sum]
  simp only [sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  simp only [mul_sum]
  apply sum_congr rfl
  intro j _
  simp only [mul_assoc]

/-- `lem:split` The block rank never exceeds the hidden dimension. -/
theorem rankBound (pi : Vec K n) (P : Mat K n) (p : Vec K n) :
    (block pi P p).rank ≤ n := by
  rw [splitBlock]
  exact (Matrix.rank_mul_le_left _ _).trans (by simpa using
    (Matrix.rank_le_card_width (front pi P p)))

lemma tailPair (P : Mat K n) (p : Vec K n) (hP : unitRows P) :
    tail P p = pairRows P p false := by
  ext i u
  unfold unitRows at hP
  simp [tail, pairRows, hP]

lemma flip (P : Mat K n) (pi : Vec K n) (h : ∀ i, pi i ≠ 0) (i j : Fin n) :
    pi i * reverseChain P pi i j = pi j * P j i := by
  exact mul_div_cancel₀ _ (h i)

/-- `lem:factor` Stationary reversal preserves row sums and determinant. -/
theorem reverseKernel (P : Mat K n) (pi : Vec K n)
    (h : ∀ i, pi i ≠ 0) (hs : steady pi P) :
    unitRows (reverseChain P pi) ∧ (reverseChain P pi).det = P.det := by
  constructor
  · intro i
    simp only [reverseChain, div_eq_mul_inv, ← sum_mul, hs i, mul_inv_cancel₀ (h i)]
  · have identity : Matrix.diagonal pi * reverseChain P pi = Pᵀ * Matrix.diagonal pi := by
      ext i j
      rw [Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.transpose_apply,
        flip P pi h, mul_comm]
    have eq := congrArg Matrix.det identity
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, mul_comm P.det] at eq
    refine mul_left_cancel₀ ?_ eq
    rw [Matrix.det_diagonal]
    exact prod_ne_zero_iff.mpr (fun i _ => h i)

/-- `lem:factor` The stationary block factors through reversed and forward conditional pairs. -/
theorem stationaryBlock (pi : Vec K n) (P : Mat K n) (p : Vec K n)
    (hP : unitRows P) (h : ∀ i, pi i ≠ 0) :
    block pi P p =
      (pairRows (reverseChain P pi) p true)ᵀ * Matrix.diagonal pi * P * pairRows P p false := by
  rw [splitBlock, tailPair P p hP]
  congr 1
  ext u i
  rw [Matrix.mul_apply]
  simp only [front, pairWord, List.foldl_cons, List.foldl_nil, advance,
    Matrix.mul_diagonal, Matrix.transpose_apply, pairRows, ite_true]
  apply sum_congr rfl
  intro j _
  simp only [mul_sum, sum_mul]
  apply sum_congr rfl
  intro k _
  linear_combination -density p (firstBit u) k * density p (lastBit u) j * P j i * flip P pi h j k

/-- `thm:rank` An exact sufficient criterion for rank three in terms of conditional mean pairs. -/
theorem rankCriterion (pi : Vec K 3) (P : Mat K 3) (p : Vec K 3)
    (hP : unitRows P) (hpi : ∀ i, pi i ≠ 0) (hs : steady pi P)
    (hd : P.det ≠ 0) (hp : nonconstant p)
    (hf : identifyPair p (P.mulVec p))
    (hr : identifyPair p ((reverseChain P pi).mulVec p)) :
    (block pi P p).rank = 3 := by
  have hpairs (Q : Mat K 3) (hQ : unitRows Q) (he : Q.det ≠ 0)
      (h : identifyPair p (Q.mulVec p)) (rev : Bool) : (pairRows Q p rev).rank = 3 := by
    have hi := independentMoments Q p hp (nonconstantStep Q p hQ he hp) h
    simpa using LinearIndependent.rank_matrix (independentPairs Q p hQ hi rev)
  have ⟨hQ,hdet⟩ := reverseKernel P pi hpi hs
  have hf' := hpairs P hP hd hf false
  have hr' := hpairs _ hQ (hdet ▸ hd) hr true
  have hdiag : (Matrix.diagonal pi).det ≠ 0 := by
    rw [Matrix.det_diagonal]
    exact prod_ne_zero_iff.mpr (fun i _ => hpi i)
  apply le_antisymm (rankBound pi P p)
  rw [stationaryBlock pi P p hP hpi]
  have h := Matrix.rank_mul_ge
    ((pairRows (reverseChain P pi) p true)ᵀ * Matrix.diagonal pi * P)
    (pairRows P p false)
  rw [Matrix.rank_mul_eq_left_of_det_ne_zero _ _ hd,
    Matrix.rank_mul_eq_left_of_det_ne_zero _ _ hdiag, Matrix.rank_transpose,
    hr', hf', Fintype.card_fin] at h
  omega

/-- `thm:rank` Distinct means and nonsingularity force separation from every binary model. -/
theorem rankDistinct (pi : Vec K 3) (P : Mat K 3) (p : Vec K 3)
    (hP : unitRows P) (hpi : ∀ i, pi i ≠ 0) (hs : steady pi P)
    (hd : P.det ≠ 0) (hp : Function.Injective p) :
    (block pi P p).rank = 3 :=
  rankCriterion pi P p hP hpi hs hd (injNonconstant p hp)
    (fun _ _ h _ => hp h) (fun _ _ h _ => hp h)

/-- `lem:interpolate` The conditional block of the next two observations has rank three. -/
theorem futurePairs (P : Mat K 3) (p : Vec K 3)
    (hP : unitRows P) (hd : P.det ≠ 0) (hp : Function.Injective p) :
    (P * pairRows P p false).rank = 3 := by
  have h := LinearIndependent.rank_matrix (independentPairs P p hP
    (independentDistinct P p hP hd hp) false)
  rw [Matrix.rank_mul_eq_right_of_det_ne_zero _ _ hd, h, Fintype.card_fin]

end ThreeStateBlocks
