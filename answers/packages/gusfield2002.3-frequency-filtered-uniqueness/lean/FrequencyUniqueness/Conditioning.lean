module

public import FrequencyUniqueness.Epoch
public import FrequencyUniqueness.Allocation

public section
noncomputable section
namespace FrequencyUniqueness
open Finset
attribute [local instance] Classical.propDecidable

variable {n m : ℕ} {θ : ℝ}

private theorem late_card (hn : 2 ≤ n) : n ≤ (late n).card := by
  let f : Fin n → ↥(late n) := fun i =>
    ⟨⟨i.val+n-2,by omega⟩,mem_filter.mpr ⟨mem_univ _,by dsimp; omega⟩⟩
  have hi : Function.Injective f := by
    intro i j eq
    have er := congrArg (fun v : ↥(late n) => v.val.val) eq
    simp only [f] at er
    apply Fin.ext
    omega
  simpa using Fintype.card_le_of_injective f hi

private def spare (n m : ℕ) (z : Counts (2*n-2)) : Prop :=
  loadSites z + 1 < m ∧ ∀ i ∈ late n, z i = 0

private def spareSet (n m : ℕ) := (box (2*n-2) m).filter (spare n m)
private def repair (p : Fin (2*n-2) × Counts (2*n-2)) := bump p.1 p.2

private theorem spare_bound (hn : 2 ≤ n) (hθ : 0 < θ) (m : ℕ) :
    (∑ z ∈ spareSet n m, score θ z) ≤ 2 * activeMass n m θ := by
  let S := (late n) ×ˢ spareSet n m
  let A := (box (2*n-2) m).filter (eligible n m)
  have sub : S.image (repair (n := n)) ⊆ A := by
    intro w hw
    obtain ⟨⟨i,z⟩,mem,rfl⟩ := mem_image.mp hw
    obtain ⟨hi,hz⟩ := mem_product.mp mem
    obtain ⟨_,small,_⟩ := mem_filter.mp hz
    have len : loadSites (bump i z) < m := by rw [bump_load]; exact small
    exact mem_filter.mpr ⟨in_box.mpr len.le,len,i,hi,by simp [repair,bump]⟩
  have inj : Set.InjOn (repair (n := n)) S := by
    rintro ⟨i,z⟩ h ⟨j,w⟩ g same
    obtain ⟨hi,_⟩ := mem_product.mp h
    obtain ⟨_,hw⟩ := mem_product.mp g
    have z0 : w i = 0 := (mem_filter.mp hw).2.2 i hi
    have eq : i = j := by
      by_contra ne
      have eq := congrFun same i
      simp [repair,bump,ne,z0] at eq
    subst j
    exact Prod.ext rfl (bump_inj i same)
  have cheap (i : Fin (2*n-2)) : 1 ≤ 2*(n:ℝ) * ratio θ i := by
    have hn' : 2 ≤ (n : ℝ) := by exact_mod_cast hn
    have hi : (i.val:ℝ)+2 ≤ 2*n := by exact_mod_cast (show i.val+2 ≤ 2*n by omega)
    unfold ratio
    rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
    nlinarith
  have total : ((late n).card : ℝ) * (∑ z ∈ spareSet n m, score θ z)
      ≤ (2*n) * activeMass n m θ := by
    calc
      _ = ∑ p ∈ S, score θ p.2 := by simp [S,sum_product]
      _ ≤ ∑ p ∈ S, 2*n * score θ (repair (n := n) p) := by
        apply sum_le_sum
        rintro ⟨i,z⟩ _
        simp only [repair,bump_score,← mul_assoc]
        exact le_mul_of_one_le_left (score_pos hθ _).le (cheap i)
      _ = 2*n * ∑ z ∈ S.image (repair (n := n)), score θ z := by
        rw [sum_image inj,mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (sum_le_sum_of_subset_of_nonneg sub (fun z _ _ => (score_pos hθ z).le)) (by positivity)
  have np : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  apply le_of_mul_le_mul_left _ np
  exact ((mul_le_mul_of_nonneg_right (by exact_mod_cast late_card hn :
    (n:ℝ) ≤ (late n).card) (sum_nonneg (fun z _ => (score_pos hθ z).le))).trans total).trans_eq
    (by ring)

theorem active_bound (hn : 2 ≤ n) (hm : 2 ≤ m) (hθ : 0 < θ) :
    (1 - 2*(θ+1)*(harmonic (2*n-2) : ℝ)/m) * partitionSum (2*n-2) m θ ≤
      3 * activeMass n m θ := by
  let N := 2*n-2
  have mp : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  let F := box N m
  have row (z : Counts N) :
      score θ z ≤ (if eligible n m z then score θ z else 0) +
        (if spare n m z then score θ z else 0) + 2 / m * ((loadSites z : ℝ)*score θ z) := by
    have pos := (score_pos hθ z).le
    have tail : 0 ≤ 2 / (m:ℝ) * ((loadSites z : ℝ)*score θ z) := by positivity
    by_cases high : m ≤ 2 * loadSites z
    · have up : (m : ℝ) ≤ 2 * (loadSites z : ℝ) := by exact_mod_cast high
      have h1 : 1 ≤ (2 / (m:ℝ)) * loadSites z := by
        rw [div_mul_eq_mul_div,one_le_div mp]
        exact up
      apply le_trans _ (le_add_of_nonneg_left (by split_ifs <;> positivity))
      rw [← mul_assoc]
      exact le_mul_of_one_le_left pos h1
    · have cheap : loadSites z + 1 < m := by omega
      by_cases e : eligible n m z
      · rw [ite_eq_left e]
        split <;> linarith
      · have sp : spare n m z := by
          refine ⟨cheap,?_⟩
          intro i hi
          exact Nat.eq_zero_of_not_pos (fun p => e ⟨by omega,i,hi,p⟩)
        rw [ite_eq_right e,ite_eq_left sp]
        linarith
  have total := sum_le_sum (s := F) (fun z _ => row z)
  rw [sum_add_distrib,sum_add_distrib,← sum_filter,← sum_filter,← mul_sum] at total
  change partitionSum N m θ ≤ activeMass n m θ + (∑ z ∈ spareSet n m, score θ z) +
    2 / m * (∑ z ∈ box N m, (loadSites z : ℝ)*score θ z) at total
  have lim := total.trans (add_le_add
    (add_le_add_right (spare_bound hn hθ m) _) (mul_le_mul_of_nonneg_left
      (allocation_mean hθ N m) (by positivity)))
  change (1 - 2*(θ+1)*(harmonic N : ℝ)/m) * partitionSum N m θ ≤ _
  simp only [div_eq_mul_inv] at lim ⊢
  linarith only [lim]

theorem conditioned_bound (hn : 2 ≤ n) (hm : 2 ≤ m) (hθ : 0 < θ)
    (P : Counts (2*n-2) → Matrix n m → ℝ)
    (h : ∀ z ∈ box (2*n-2) m, MatrixLaw (P z))
    (e : ∀ z ∈ box (2*n-2) m, eligible n m z →
      ∃ k, n < k ∧ k ≤ 2*n ∧ EpochMarginal k (P z)) :
    (1 - 2*(θ+1)*(harmonic (2*n-2) : ℝ)/m) / 36 ≤ conditionedFailure θ P := by
  have aux : activeMass n m θ ≤
      12 * ∑ z ∈ box (2*n-2) m, score θ z * ambiguity (P z) := by
    unfold activeMass
    rw [sum_filter,mul_sum]
    apply sum_le_sum
    intro z hz
    have ps := (score_pos hθ z).le
    split
    next ok =>
      obtain ⟨k,lo,hi,pk⟩ := e z hz ok
      obtain ⟨one,two⟩ := epoch_bound hn k lo hi (h z hz) pk
      have b := mul_le_mul_of_nonneg_left (one.trans two) ps
      linarith
    · exact mul_nonneg (by norm_num) (mul_nonneg ps (ambiguity_nonneg (h z hz)))
  unfold conditionedFailure
  rw [le_div_iff₀ (partition_pos hθ _ _)]
  have main := active_bound hn hm hθ
  linarith


end FrequencyUniqueness
