module

public import FrequencyUniqueness.EpochDefs

public section
noncomputable section
namespace FrequencyUniqueness
open Finset
attribute [local instance] Classical.propDecidable

variable {N m : ℕ} {θ : ℝ}

theorem in_box {z : Counts N} : z ∈ box N m ↔ loadSites z ≤ m := by
  refine ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨?_,h⟩⟩
  apply Fintype.mem_piFinset.mpr
  intro i
  exact mem_range.mpr (Nat.lt_succ_of_le
    ((single_le_sum (f := z) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans h))

@[expose] def bump (i : Fin N) (z : Counts N) : Counts N := fun j => z j + if j=i then 1 else 0

theorem bump_load (i : Fin N) (z : Counts N) : loadSites (bump i z) = loadSites z + 1 := by
  simp [bump,loadSites,sum_add_distrib]

theorem bump_score (i : Fin N) (z : Counts N) :
    score θ (bump i z) = ratio θ i * score θ z := by
  have point (j : Fin N) :
      ratio θ j ^ bump i z j = (if j=i then ratio θ i else 1) * ratio θ j ^ z j := by
    by_cases e : j=i
    · subst j
      simp [bump,pow_succ,mul_comm]
    · simp [bump,e]
  unfold score
  simp_rw [point]
  rw [prod_mul_distrib]
  simp

theorem bump_inj (i : Fin N) : Function.Injective (bump i) := by
  intro x y heq
  ext j
  exact Nat.add_right_cancel (congrFun heq j)

theorem ratio_pos (hθ : 0 < θ) (i : Fin N) : 0 < ratio θ i := by
  unfold ratio
  positivity

theorem score_pos (hθ : 0 < θ) (z : Counts N) : 0 < score θ z :=
  prod_pos fun _ _ => pow_pos (ratio_pos hθ _) _

theorem partition_pos (hθ : 0 < θ) (N m : ℕ) : 0 < partitionSum N m θ := by
  apply sum_pos (fun z _ => score_pos hθ z)
  exact ⟨fun _ => 0,in_box.mpr (by simp [loadSites])⟩

private theorem decrease (z : Counts N) (i : Fin N) (p : 0 < z i) :
    ∃ w, z = bump i w := by
  refine ⟨Function.update z i (z i - 1), ?_⟩
  funext j
  by_cases e : j = i
  · subst j
    simp [bump,Nat.sub_add_cancel p]
  · simp [bump,e]

private theorem coord_bound (hθ : 0 < θ) (m : ℕ) (i : Fin N) :
    (∑ z ∈ box N m, (z i : ℝ) * score θ z) ≤
      (θ+1) * ((i.val:ℝ)+1)⁻¹ * partitionSum N m θ := by
  let F := (box N m).filter (fun z => 0 < z i)
  let f := fun z : Counts N => (z i : ℝ) * score θ z
  have cut : (∑ z ∈ box N m, f z) = ∑ z ∈ F, f z := by
    symm
    apply sum_subset (filter_subset _ _)
    intro z hz miss
    have zero : z i = 0 := Nat.eq_zero_of_not_pos (fun p => miss (mem_filter.mpr ⟨hz,p⟩))
    simp [f,zero]
  have sub : F ⊆ (box N m).image (bump i) := by
    intro z hz
    obtain ⟨mem,pos⟩ := mem_filter.mp hz
    obtain ⟨w,rfl⟩ := decrease z i pos
    have le := in_box.mp mem
    rw [bump_load] at le
    exact mem_image.mpr ⟨w,in_box.mpr (by omega),rfl⟩
  have recurrence : (∑ z ∈ box N m, f z) ≤
      ratio θ i * ((∑ z ∈ box N m, f z) + partitionSum N m θ) := by
    calc
      _ = ∑ z ∈ F, f z := cut
      _ ≤ ∑ z ∈ (box N m).image (bump i), f z :=
        sum_le_sum_of_subset_of_nonneg sub (fun z _ _ =>
          mul_nonneg (Nat.cast_nonneg _) (score_pos hθ _).le)
      _ = _ := by
        unfold partitionSum
        rw [sum_image (bump_inj i).injOn,← sum_add_distrib,mul_sum]
        apply sum_congr rfl
        intro z _
        simp only [f,bump_score]
        rw [show bump i z i = z i + 1 by simp [bump],Nat.cast_add_one]
        ring
  unfold ratio at recurrence
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)] at recurrence
  change (∑ z ∈ box N m, f z) ≤ _
  rw [← div_eq_mul_inv,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  nlinarith

theorem allocation_mean (hθ : 0 < θ) (N m : ℕ) :
    (∑ z ∈ box N m, (loadSites z : ℝ) * score θ z) ≤
      (θ+1) * (harmonic N : ℝ) * partitionSum N m θ := by
  have all := sum_le_sum (s := univ) fun i _ => coord_bound (N := N) hθ m i
  have harm : (harmonic N : ℝ) = ∑ i : Fin N, ((i.val:ℝ)+1)⁻¹ := by
    rw [Fin.sum_univ_eq_sum_range (fun i => ((i:ℝ)+1)⁻¹)]
    simp [harmonic]
  rw [harm, mul_sum, sum_mul]
  unfold loadSites
  simp_rw [Nat.cast_sum, sum_mul]
  rw [sum_comm]
  exact all

end FrequencyUniqueness
