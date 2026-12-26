import Ambiguity.Channels

noncomputable section
namespace Ambiguity
open scoped BigOperators Matrix Kronecker Matrix.Norms.Frobenius

lemma card_real_pos (α : Type*) [Fintype α] [Nonempty α] :
    0 < (Fintype.card α : ℝ) := by exact_mod_cast Fintype.card_pos

lemma bound_pos (α : Type*) [Fintype α] [Nonempty α] : 0 < inverseBound α := by
  have hk : (1 : ℝ) ≤ Fintype.card α := by
    exact_mod_cast (Nat.succ_le_of_lt (Fintype.card_pos (α := α)))
  have hf : 0 < 16 * (Fintype.card α : ℝ) - 15 := by linarith
  unfold inverseBound
  exact mul_pos (sq_pos_of_pos (card_real_pos α)) hf

lemma sum_flat {α : Type*} [Fintype α]
    (e : (Pair α × Pair α) ≃ Pattern α) (f : Pattern α → ℝ) :
    (∑ i : Pair α, ∑ j : Pair α, f (e (i,j))) = ∑ x, f x := by
  rw [← Fintype.sum_prod_type (fun x : Pair α × Pair α => f (e x))]
  exact Equiv.sum_comp e f

theorem flat_norm_le_l1 {α : Type*} [Fintype α]
    (e : (Pair α × Pair α) ≃ Pattern α) (p q : Law α) :
    ‖flat e p - flat e q‖ ≤ l1dist p q := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
  simp only [Real.rpow_two, Real.norm_eq_abs, Matrix.sub_apply, flat]
  rw [sum_flat e (fun x => |p x - q x| ^ 2)]
  apply (Real.sqrt_le_iff).2
  refine ⟨Finset.sum_nonneg (fun x _ => abs_nonneg _), ?_⟩
  exact Finset.sum_sq_le_sq_sum_of_nonneg (fun x _ => abs_nonneg (p x-q x))

theorem inverse_pair_mul {α : Type*} [Fintype α] [Nonempty α] [DecidableEq α] :
    (inversePair : Matrix α α ℝ) * basePair = 1 ∧
      (basePair : Matrix α α ℝ) * inversePair = 1 := by
  have hk : (Fintype.card α : ℝ) ≠ 0 := ne_of_gt (card_real_pos α)
  have hleft : (inversePair : Matrix α α ℝ) * basePair = 1 := by
    ext i j
    change (∑ k : α, ((if i = k then 4 * (Fintype.card α : ℝ) else 0) - 3) *
      (((if k = j then (Fintype.card α : ℝ) else 0) + 3) /
        (4 * (Fintype.card α : ℝ)^2))) = (if i = j then 1 else 0)
    simp_rw [← mul_div_assoc]
    rw [← Finset.sum_div]
    simp only [sub_mul, mul_add, ite_mul, mul_ite, zero_mul, mul_zero,
      Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    split_ifs <;> field_simp [hk] <;> ring
  refine ⟨hleft, ?_⟩
  have hd : (inversePair : Matrix α α ℝ).transpose = inversePair := by
    ext i j; simp [inversePair, eq_comm]
  have hh : (basePair : Matrix α α ℝ).transpose = basePair := by
    ext i j; simp [basePair, eq_comm]
  have htrans := congrArg Matrix.transpose hleft
  simpa only [Matrix.transpose_mul, hd, hh, Matrix.transpose_one] using htrans

theorem inverse_witness_mul {α : Type*} [Fintype α] [Nonempty α] [DecidableEq α] :
    (inversePair ⊗ₖ inversePair : Matrix (Pair α) (Pair α) ℝ) *
      (basePair ⊗ₖ basePair) = 1 ∧
    (basePair ⊗ₖ basePair : Matrix (Pair α) (Pair α) ℝ) *
      (inversePair ⊗ₖ inversePair) = 1 := by
  obtain ⟨hleft,hright⟩ := (inverse_pair_mul (α := α))
  constructor
  · rw [← Matrix.mul_kronecker_mul, hleft, Matrix.one_kronecker_one]
  · rw [← Matrix.mul_kronecker_mul, hright, Matrix.one_kronecker_one]

lemma inverse_pair_sqsum {α : Type*} [Fintype α] [DecidableEq α] :
    (∑ i : α, ∑ j : α, (inversePair i j)^2) = inverseBound α := by
  have he (i j : α) : (inversePair i j)^2 =
      (if i=j then 16*(Fintype.card α : ℝ)^2-24*(Fintype.card α : ℝ) else 0) + 9 := by
    by_cases h : i=j <;> simp [inversePair,h] <;> ring
  simp_rw [he, Finset.sum_add_distrib]
  simp [inverseBound, Finset.sum_ite_eq', Finset.sum_const, nsmul_eq_mul] <;> ring

theorem inverse_witness_norm {α : Type*} [Fintype α] [Nonempty α] [DecidableEq α] :
    ‖(inversePair ⊗ₖ inversePair : Matrix (Pair α) (Pair α) ℝ)‖ = inverseBound α := by
  have hsum : (∑ i : Pair α, ∑ j : Pair α,
      ((inversePair ⊗ₖ inversePair : Matrix (Pair α) (Pair α) ℝ) i j)^2) =
      (inverseBound α)^2 := by
    simp only [Fintype.sum_prod_type, Matrix.kronecker_apply, mul_pow]
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    let row : α → ℝ := fun i => ∑ j, (inversePair i j)^2
    change (∑ x, ∑ y, row x * row y) = _
    rw [← Finset.sum_mul_sum]
    dsimp [row]
    rw [inverse_pair_sqsum]
    ring
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
  simp only [Real.rpow_two, Real.norm_eq_abs, sq_abs]
  rw [hsum, Real.sqrt_sq_eq_abs, abs_of_pos (bound_pos α)]

/-- A rational Frobenius lower bound, using a supplied inverse certificate. -/
theorem deficient_rank_gap {X : Type*} [Fintype X] [DecidableEq X]
    (A V B : Matrix X X ℝ) (hVA : V*A=1) (hAV : A*V=1)
    (L : ℝ) (hL : 0<L) (hV : ‖V‖ ≤ L) (hB : B.rank < Fintype.card X) :
    1/L ≤ ‖A-B‖ := by
  letI : CompleteSpace (Matrix X X ℝ) :=
    FiniteDimensional.completeSpace ℝ (Matrix X X ℝ)
  by_contra hn
  have hsmall : ‖A-B‖ < 1/L := lt_of_not_ge hn
  have hprod : ‖V*(A-B)‖ < 1 := by
    calc
      ‖V*(A-B)‖ ≤ ‖V‖*‖A-B‖ := norm_mul_le _ _
      _ ≤ L*‖A-B‖ := mul_le_mul_of_nonneg_right hV (norm_nonneg _)
      _ < 1 := by simpa [mul_comm] using (lt_div_iff₀ hL).mp hsmall
  have hunit : IsUnit (V*B) := by
    have h := isUnit_one_sub_of_norm_lt_one hprod
    have he : 1-V*(A-B) = V*B := by rw [mul_sub,hVA]; noncomm_ring
    rwa [he] at h
  let u : (Matrix X X ℝ)ˣ := ⟨A,V,hAV,hVA⟩
  have hA : IsUnit A := ⟨u,rfl⟩
  have hBu : IsUnit B := by
    have hh := hA.mul hunit
    simpa only [← mul_assoc,hAV,one_mul] using hh
  have hr := Matrix.rank_of_isUnit B hBu
  omega

theorem base_score_gap {α : Type*} [Fintype α] [Nonempty α] [DecidableEq α]
    (r : ℕ) (hr : r < (Fintype.card α)^2) :
    1 / inverseBound α ≤ rankScore r
      (basePair ⊗ₖ basePair : Matrix (Pair α) (Pair α) ℝ) := by
  unfold rankScore
  apply (Metric.le_infDist (by exact ⟨0, by simp⟩)).2
  intro B hB
  rw [dist_eq_norm]
  obtain ⟨hVA,hAV⟩ := (inverse_witness_mul (α := α))
  apply deficient_rank_gap _ (inversePair ⊗ₖ inversePair) B hVA hAV
    (inverseBound α) (bound_pos α) (le_of_eq inverse_witness_norm)
  have hc : Fintype.card (Pair α) = (Fintype.card α)^2 := by simp [Pair,pow_two]
  rw [hc]
  exact lt_of_le_of_lt hB hr

theorem witness_flattenings {α : Type*} [Fintype α] [DecidableEq α] :
    flat (pairing0 α) (baseWitness : Law α) = basePair ⊗ₖ basePair ∧
    flat (pairing1 α) (baseWitness : Law α) =
      Matrix.vecMulVec (fun ij => basePair ij.1 ij.2) (fun ij => basePair ij.1 ij.2) ∧
    flat (pairing2 α) (baseWitness : Law α) = basePair ⊗ₖ basePair := by
  refine ⟨rfl,rfl,?_⟩
  ext i j
  change basePair i.1 j.1 * basePair j.2 i.2 = basePair i.1 j.1 * basePair i.2 j.2
  congr 1
  simp only [basePair, eq_comm]

theorem strict_score_comparison {α : Type*} [Fintype α] [Nonempty α] [DecidableEq α]
    (q : Law α) (r : ℕ) (hr1 : 1 ≤ r) (hr2 : r < (Fintype.card α)^2)
    (hclose : l1dist q baseWitness < 1/(2*inverseBound α)) :
    rankScore r (flat (pairing1 α) q) < rankScore r (flat (pairing0 α) q) ∧
    rankScore r (flat (pairing1 α) q) < rankScore r (flat (pairing2 α) q) := by
  have hw := witness_flattenings (α := α)
  have hgood : (flat (pairing1 α) (baseWitness : Law α)).rank ≤ r := by
    rw [hw.2.1]
    exact le_trans (Matrix.rank_vecMulVec_le _ _) hr1
  have hu : rankScore r (flat (pairing1 α) q) ≤ l1dist q baseWitness := by
    calc
      _ ≤ dist (flat (pairing1 α) q) (flat (pairing1 α) baseWitness) :=
        Metric.infDist_le_dist_of_mem hgood
      _ ≤ _ := by rw [dist_eq_norm]; exact flat_norm_le_l1 _ _ _
  have hg := base_score_gap (α := α) r hr2
  have hc : 2*l1dist q baseWitness < 1/inverseBound α := by
    have hpos := bound_pos α
    have ht := (lt_div_iff₀ (mul_pos (by norm_num : (0:ℝ)<2) hpos)).mp hclose
    apply (lt_div_iff₀ hpos).2
    nlinarith
  have hl (e : (Pair α × Pair α) ≃ Pattern α)
      (he : flat e (baseWitness : Law α) = basePair ⊗ₖ basePair) :
      1/inverseBound α ≤ rankScore r (flat e q) + l1dist q baseWitness := by
    calc
      _ ≤ rankScore r (flat e baseWitness) := by rwa [he]
      _ ≤ rankScore r (flat e q) + dist (flat e baseWitness) (flat e q) :=
        Metric.infDist_le_infDist_add_dist
      _ ≤ _ := by
        rw [dist_comm,dist_eq_norm]
        exact add_le_add_right (flat_norm_le_l1 e q baseWitness) _
  have h0 := hl (pairing0 α) hw.1
  have h2 := hl (pairing2 α) hw.2.2
  constructor <;> linarith

end Ambiguity
