module

public import TripletHardness.Score

@[expose] public section

namespace TripletHardness
open Taxon

lemma rankMask_mem {n : ℕ} (r : Fin n → ℕ) : rankMask r ∈ orderMasks n := by
  classical
  simp only [orderMasks,Finset.mem_filter,Finset.mem_univ,true_and]
  exact ⟨r,rfl⟩

lemma maskScore_rank {n : ℕ} (W : Weights n) (r : Fin n → ℕ) :
    maskScore W (rankMask r) = orderScore W r := by
  simp [maskScore,rankMask,orderScore]

lemma orderScore_le_opt {n : ℕ} (W : Weights n) (r : Fin n → ℕ) :
    orderScore W r ≤ orderOpt W := by
  have h := Finset.le_sup' (maskScore W) (rankMask_mem r)
  simpa only [orderOpt,maskScore_rank] using h

lemma orderOpt_attained {n : ℕ} (W : Weights n) :
    ∃ r : Fin n → ℕ, orderScore W r = orderOpt W := by
  classical
  rcases Finset.exists_mem_eq_sup' (orderMasks_nonempty n) (maskScore W) with ⟨P,hP,hmax⟩
  rcases (Finset.mem_filter.mp hP).2 with ⟨r,hr⟩
  subst P
  refine ⟨r, ?_⟩
  simpa [orderOpt,maskScore_rank] using hmax.symm

/-- Break rank ties by the original vertex index. -/
def refineRank {n : ℕ} (r : Fin n → ℕ) (v : Fin n) : ℕ :=
  (n + 1) * r v + v.val

lemma refineRank_strict {n : ℕ} {r : Fin n → ℕ} {u v : Fin n}
    (h : r u < r v) : refineRank r u < refineRank r v := by
  have hm := Nat.mul_le_mul_left (n + 1) (Nat.succ_le_of_lt h)
  have hu := u.isLt
  dsimp [refineRank]
  nlinarith

lemma refineRank_injective {n : ℕ} (r : Fin n → ℕ) :
    Function.Injective (refineRank r) := by
  intro u v heq
  rcases lt_trichotomy (r u) (r v) with h | h | h
  · have hs := refineRank_strict h
    omega
  · apply Fin.ext
    have heq' : (n + 1) * r v + u.val = (n + 1) * r v + v.val := by
      simpa only [refineRank,h] using heq
    exact Nat.add_left_cancel heq'
  · have hs := refineRank_strict h
    omega

lemma orderScore_refine {n : ℕ} {W : Weights n} (hW : Nonnegative W)
    (r : Fin n → ℕ) : orderScore W r ≤ orderScore W (refineRank r) := by
  apply Finset.sum_le_sum
  intro u _
  apply Finset.sum_le_sum
  intro v _
  exact mul_le_mul_of_nonneg_left (bit_mono (fun h => refineRank_strict h)) (hW u v)

/-- The rank optimum equals the ordinary strict-order/MAS optimum. -/
theorem orderOpt_attained_injective {n : ℕ} {W : Weights n} (hW : Nonnegative W) :
    ∃ r : Fin n → ℕ, Function.Injective r ∧ orderScore W r = orderOpt W := by
  rcases orderOpt_attained W with ⟨r,hr⟩
  refine ⟨refineRank r,refineRank_injective r,le_antisymm (orderScore_le_opt W _) ?_⟩
  rw [← hr]
  exact orderScore_refine hW r

theorem repair_injective {n : ℕ} {W : Weights n} (hW : Nonnegative W)
    (N : GallCode (Taxon (Fin n))) :
    ∃ r : Fin n → ℕ, Function.Injective r ∧
      networkScore W N ≤ 8 * total W + orderScore W r := by
  rcases repair hW N with ⟨r,hr⟩
  exact ⟨refineRank r,refineRank_injective r,
    hr.trans (add_le_add_right (orderScore_refine hW r) _)⟩

lemma orderScore_zero {n : ℕ} (W : Weights n) : orderScore W (fun _ => 0) = 0 := by
  simp [orderScore,bit]

lemma orderOpt_nonnegative {n : ℕ} (W : Weights n) : 0 ≤ orderOpt W := by
  simpa [orderScore_zero] using orderScore_le_opt W (fun _ => 0)

/-- Reversing an injective ordering partitions every nonloop arc. -/
lemma reversal_sum {n : ℕ} {W : Weights n} (hdiag : Loopless W) :
    orderScore W (fun v => v.val) + orderScore W (fun v => n - 1 - v.val) = total W := by
  classical
  unfold orderScore total
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro u _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro v _
  by_cases huv : u = v
  · subst v
    simp [hdiag u]
  · have hval : u.val ≠ v.val := fun h => huv (Fin.ext h)
    have hu := u.isLt
    have hv := v.isLt
    rcases lt_trichotomy u.val v.val with h | h | h
    · have hr : ¬n - 1 - u.val < n - 1 - v.val := by omega
      simp [bit,h,hr]
    · exact False.elim (hval h)
    · have hr : n - 1 - u.val < n - 1 - v.val := by omega
      have hn : ¬u.val < v.val := by omega
      simp [bit,hn,hr]

/-- The elementary half-of-total guarantee used in the L-reduction constant. -/
theorem mass_le_twice_opt {n : ℕ} {W : Weights n} (hdiag : Loopless W) :
    total W ≤ 2 * orderOpt W := by
  have hf := orderScore_le_opt W (fun v => v.val)
  have hr := orderScore_le_opt W (fun v => n - 1 - v.val)
  have hs := reversal_sum hdiag
  linarith

lemma orderScore_le_mass {n : ℕ} {W : Weights n} (hW : Nonnegative W)
    (r : Fin n → ℕ) : orderScore W r ≤ total W := by
  apply Finset.sum_le_sum
  intro u _
  apply Finset.sum_le_sum
  intro v _
  simpa using mul_le_mul_of_nonneg_left (bit_le_one (r u < r v)) (hW u v)

lemma orderOpt_le_mass {n : ℕ} {W : Weights n} (hW : Nonnegative W) :
    orderOpt W ≤ total W := by
  rcases orderOpt_attained W with ⟨r,hr⟩
  rw [← hr]
  exact orderScore_le_mass hW r

/-- On the reduction family the 17/18 approximation is achieved by one of two orders. -/
theorem reduction_family_approximation {n : ℕ} {W : Weights n}
    (hW : Nonnegative W) (hdiag : Loopless W) :
    ∃ r : Fin n → ℕ, (17 / 18 : ℚ) * (8 * total W + orderOpt W) ≤
      networkScore W (canonical r) := by
  have hm := total_nonnegative hW
  have ho := orderOpt_le_mass hW
  have hs := reversal_sum hdiag
  by_cases h : orderScore W (fun v => v.val) ≤ orderScore W (fun v => n - 1 - v.val)
  · refine ⟨fun v => n - 1 - v.val, ?_⟩
    rw [canonical_score]
    nlinarith
  · refine ⟨fun v => v.val, ?_⟩
    have h' := le_of_lt (lt_of_not_ge h)
    rw [canonical_score]
    nlinarith

/-- Exact unrestricted optimum on the concrete tree-of-galls representation. -/
theorem exact_optimum {n : ℕ} {W : Weights n} (hW : Nonnegative W) :
    IsGreatest {q : ℚ | ∃ N : GallCode (Taxon (Fin n)), networkScore W N = q}
      (8 * total W + orderOpt W) := by
  constructor
  · rcases orderOpt_attained W with ⟨r,hr⟩
    refine ⟨canonical r, ?_⟩
    rw [canonical_score,hr]
  · rintro q ⟨N,rfl⟩
    rcases repair hW N with ⟨r,hr⟩
    exact hr.trans (add_le_add_right (orderScore_le_opt W r) _)

/-- Both constants of the L-reduction, with an actual decoded rank. -/
theorem reduction_bounds {n : ℕ} {W : Weights n} (hW : Nonnegative W) (hdiag : Loopless W)
    (N : GallCode (Taxon (Fin n))) :
    8 * total W + orderOpt W ≤ 17 * orderOpt W ∧
    ∃ r : Fin n → ℕ, orderOpt W - orderScore W r ≤
      (8 * total W + orderOpt W) - networkScore W N := by
  have hm := mass_le_twice_opt hdiag
  constructor
  · linarith
  · rcases repair hW N with ⟨r,hr⟩
    exact ⟨r, by linarith⟩

/-- A (1-epsilon) network approximation gives a (1-17 epsilon) source approximation. -/
theorem approximation_transfer {n : ℕ} {W : Weights n} (hW : Nonnegative W)
    (hdiag : Loopless W) (N : GallCode (Taxon (Fin n))) (ε : ℚ) (hε : 0 ≤ ε)
    (hN : (1 - ε) * (8 * total W + orderOpt W) ≤ networkScore W N) :
    ∃ r : Fin n → ℕ, (1 - 17 * ε) * orderOpt W ≤ orderScore W r := by
  rcases reduction_bounds hW hdiag N with ⟨hsize,r,hr⟩
  have hm := mul_le_mul_of_nonneg_left hsize hε
  refine ⟨r, ?_⟩
  nlinarith

end TripletHardness
