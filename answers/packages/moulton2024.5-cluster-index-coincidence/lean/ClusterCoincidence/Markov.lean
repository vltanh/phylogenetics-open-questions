import Mathlib

/-! Elementary finite stationary-measure lemmas used in the cancellation criterion.
The proof uses a singular matrix and absolute values; no Markov-chain theorem is assumed. -/
namespace ClusterCoincidence
open scoped BigOperators Matrix

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem stochastic_nonnegative_stationary [Nonempty V] (P : Matrix V V ℝ)
    (hp : ∀ i j, 0 ≤ P i j) (hr : ∀ i, ∑ j, P i j = 1) :
    ∃ v : V → ℝ, (∀ i, 0 ≤ v i) ∧ v ≠ 0 ∧ (∀ i, ∑ j, P j i * v j = v i) := by
  classical
  have hone : (fun _ : V => (1 : ℝ)) ≠ 0 := by
    intro h
    have hi := congrFun h (Classical.choice (inferInstance : Nonempty V))
    norm_num at hi
  have hker : (1 - P) *ᵥ (fun _ : V => (1 : ℝ)) = 0 := by
    ext i
    rw [Matrix.sub_mulVec, Matrix.one_mulVec]
    simp [Matrix.mulVec, dotProduct, hr]
  have hdet : (1 - P).det = 0 :=
    Matrix.exists_mulVec_eq_zero_iff.mp ⟨_, hone, hker⟩
  have hdetT : ((1 - P)ᵀ).det = 0 := by simpa only [Matrix.det_transpose] using hdet
  obtain ⟨v, hv, hMv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdetT
  have hstat : ∀ i, ∑ j, P j i * v j = v i := by
    have hvec : Pᵀ *ᵥ v = v := by
      have : v - Pᵀ *ᵥ v = 0 := by
        simpa only [Matrix.transpose_sub, Matrix.transpose_one, Matrix.sub_mulVec,
          Matrix.one_mulVec] using hMv
      exact (sub_eq_zero.mp this).symm
    intro i
    simpa only [Matrix.mulVec, dotProduct, Matrix.transpose_apply] using congrFun hvec i
  have hle : ∀ i, |v i| ≤ ∑ j, P j i * |v j| := by
    intro i
    calc
      |v i| = |∑ j, P j i * v j| := congrArg abs (hstat i).symm
      _ ≤ ∑ j, |P j i * v j| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j, P j i * |v j| := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [abs_mul, abs_of_nonneg (hp j i)]
  have htotal : (∑ i, ∑ j, P j i * |v j|) = ∑ i, |v i| := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j hj
    rw [← Finset.sum_mul, hr, one_mul]
  have hzero : (∑ i, ((∑ j, P j i * |v j|) - |v i|)) = 0 := by
    rw [Finset.sum_sub_distrib, htotal, sub_self]
  have hterm : ∀ i, (∑ j, P j i * |v j|) - |v i| = 0 := by
    intro i
    exact (Finset.sum_eq_zero_iff_of_nonneg
      (fun j _ => sub_nonneg.mpr (hle j))).mp hzero i (Finset.mem_univ i)
  refine ⟨fun i => |v i|, fun i => abs_nonneg _, ?_, ?_⟩
  · intro h
    apply hv
    funext i
    exact abs_eq_zero.mp (congrFun h i)
  · intro i
    exact sub_eq_zero.mp (hterm i)

theorem reverse_reachable {R : V → V → Prop}
    (hreturn : ∀ x y, R x y → Relation.ReflTransGen R y x)
    {x y : V} (hxy : Relation.ReflTransGen R x y) :
    Relation.ReflTransGen R y x := by
  induction hxy with
  | refl => exact .refl
  | @tail b c hab hbc ih => exact (hreturn b c hbc).trans ih

theorem stationary_positive_step (P : Matrix V V ℝ) (v : V → ℝ)
    (hp : ∀ i j, 0 ≤ P i j) (hv : ∀ i, 0 ≤ v i)
    (hs : ∀ i, ∑ j, P j i * v j = v i)
    {x y : V} (hxy : 0 < P x y) (hx : 0 < v x) : 0 < v y := by
  have hle : P x y * v x ≤ ∑ j, P j y * v j :=
    Finset.single_le_sum (fun j _ => mul_nonneg (hp j y) (hv j)) (Finset.mem_univ x)
  rw [hs] at hle
  exact lt_of_lt_of_le (mul_pos hxy hx) hle

theorem stationary_positive_reachable (P : Matrix V V ℝ) (v : V → ℝ)
    (hp : ∀ i j, 0 ≤ P i j) (hv : ∀ i, 0 ≤ v i)
    (hs : ∀ i, ∑ j, P j i * v j = v i)
    {x y : V} (hxy : Relation.ReflTransGen (fun i j => 0 < P i j) x y)
    (hx : 0 < v x) : 0 < v y := by
  induction hxy with
  | refl => exact hx
  | tail hab hbc ih => exact stationary_positive_step P v hp hv hs hbc ih

/-- Restrict to a nonempty closed set, construct a stationary vector there, and extend it by zero. -/
theorem stationary_on_closed_set (P : Matrix V V ℝ)
    (hp : ∀ i j, 0 ≤ P i j) (hr : ∀ i, ∑ j, P i j = 1)
    (S : Set V) (hS : S.Nonempty)
    (hclosed : ∀ i ∈ S, ∀ j, 0 < P i j → j ∈ S) :
    ∃ v : V → ℝ, (∀ i, 0 ≤ v i) ∧ v ≠ 0 ∧
      (∀ i, ∑ j, P j i * v j = v i) ∧ (∀ i ∉ S, v i = 0) := by
  classical
  letI : Nonempty S := ⟨⟨hS.choose, hS.choose_spec⟩⟩
  let Q : Matrix S S ℝ := fun i j => P i j
  have hQp : ∀ i j, 0 ≤ Q i j := fun i j => hp i j
  have hQr : ∀ i, ∑ j, Q i j = 1 := by
    intro i
    have heq : (∑ j : V, P i j) = ∑ j : S, Q i j := by
      apply Finset.sum_congr_set S
      · intro j hj
        rfl
      · intro j hj
        exact le_antisymm (le_of_not_gt (fun h => hj (hclosed i i.property j h))) (hp i j)
    rw [← heq, hr]
  obtain ⟨u, hu, hune, hus⟩ := stochastic_nonnegative_stationary Q hQp hQr
  let v : V → ℝ := fun i => if hi : i ∈ S then u ⟨i, hi⟩ else 0
  have hv : ∀ i, 0 ≤ v i := by
    intro i
    by_cases hi : i ∈ S
    · simpa [v, hi] using hu ⟨i, hi⟩
    · simp [v, hi]
  refine ⟨v, hv, ?_, ?_, ?_⟩
  · intro hz
    apply hune
    funext i
    have hi := congrFun hz i.val
    simpa [v, i.property] using hi
  · intro i
    by_cases hi : i ∈ S
    · have heq : (∑ j : V, P j i * v j) = ∑ j : S, Q j ⟨i, hi⟩ * u j := by
        apply Finset.sum_congr_set S
        · intro j hj
          simp [Q, v, hj]
        · intro j hj
          simp [v, hj]
      rw [heq, hus]
      simp [v, hi]
    · have heq : (∑ j : V, P j i * v j) = 0 := by
        apply Finset.sum_eq_zero
        intro j hj
        by_cases hjS : j ∈ S
        · have hji : P j i = 0 :=
            le_antisymm (le_of_not_gt (fun h => hi (hclosed j hjS i h))) (hp j i)
          simp [hji]
        · simp [v, hjS]
      rw [heq]
      simp [v, hi]
  · intro i hi
    simp [v, hi]

/-- A finite stochastic matrix has a strictly positive stationary vector when every positive
transition has a return path. This includes a disjoint union of closed communicating classes. -/
theorem stochastic_positive_stationary [Nonempty V] (P : Matrix V V ℝ)
    (hp : ∀ i j, 0 ≤ P i j) (hr : ∀ i, ∑ j, P i j = 1)
    (hreturn : ∀ i j, 0 < P i j →
      Relation.ReflTransGen (fun x y => 0 < P x y) j i) :
    ∃ v : V → ℝ, (∀ i, 0 < v i) ∧ (∀ i, ∑ j, P j i * v j = v i) := by
  classical
  have hroot : ∀ r : V, ∃ v : V → ℝ, (∀ i, 0 ≤ v i) ∧ 0 < v r ∧
      (∀ i, ∑ j, P j i * v j = v i) := by
    intro r
    let S : Set V := {i | Relation.ReflTransGen (fun x y => 0 < P x y) r i}
    have hS : S.Nonempty := ⟨r, Relation.ReflTransGen.refl⟩
    have hc : ∀ i ∈ S, ∀ j, 0 < P i j → j ∈ S := by
      intro i hi j hij
      exact hi.tail hij
    obtain ⟨v, hv, hvne, hvs, hvoff⟩ := stationary_on_closed_set P hp hr S hS hc
    have hex : ∃ i, v i ≠ 0 := by
      by_contra hn
      push_neg at hn
      exact hvne (funext hn)
    obtain ⟨i, hi⟩ := hex
    have hiS : i ∈ S := by
      by_contra h
      exact hi (hvoff i h)
    have hir : Relation.ReflTransGen (fun x y => 0 < P x y) i r :=
      reverse_reachable hreturn hiS
    have hiv : 0 < v i := lt_of_le_of_ne (hv i) (Ne.symm hi)
    exact ⟨v, hv, stationary_positive_reachable P v hp hv hvs hir hiv, hvs⟩
  choose f hf hdiag hstat using hroot
  refine ⟨fun i => ∑ r, f r i, ?_, ?_⟩
  · intro i
    exact lt_of_lt_of_le (hdiag i)
      (Finset.single_le_sum (fun r _ => hf r i) (Finset.mem_univ i))
  · intro i
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun r _ => hstat r i)

end ClusterCoincidence
