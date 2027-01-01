module

public import CriticalCensus.Monotonicity

@[expose] public noncomputable section

namespace CriticalCensus

open scoped Classical

private theorem law_on_counts {d b n : ℕ} {M : Channel (d+1)} {i : Fin (d+1)}
    {P : FinLaw (Level (d+1))} {S : Finset (Counts (d+1))}
    (hP : describes P (forest b M) n [i]) (hs : P.support.image counts ⊆ S)
    (f : Counts (d+1) → ℝ) :
    law b M n i f = ∑ c ∈ S, law b M n i (fun x => if x = c then 1 else 0) * f c := by
  unfold describes at hP
  simp only [law, hP, FinLaw.avg, Finset.sum_mul]
  rw [Finset.sum_comm (s := S)]
  refine Finset.sum_congr rfl fun xs hxs => ?_
  have hc : counts xs ∈ S := hs (Finset.mem_image_of_mem counts hxs)
  simp [mul_ite, ite_mul, hc]

/-- **Equation 1** (`eq:tv`). Equality of test distance and half the sum of absolute mass differences. -/
theorem half_l1 {d : ℕ} {M : Channel (d+1)} (hM : Stochastic M)
    (b n : ℕ) (i j : Fin (d+1)) :
    distance b M n i j = (∑' c : Counts (d+1),
      |law b M n i (fun x => if x = c then 1 else 0) -
        law b M n j (fun x => if x = c then 1 else 0)|) / 2 := by
  obtain ⟨P, hP⟩ := finite_representation (product_law (b := b) hM 0) (Nat.zero_le n) [i]
  obtain ⟨Q, hQ⟩ := finite_representation (product_law (b := b) hM 0) (Nat.zero_le n) [j]
  let S := P.support.image counts ∪ Q.support.image counts
  let Δ := fun c : Counts (d+1) =>
    law b M n i (fun x => if x = c then 1 else 0) -
    law b M n j (fun x => if x = c then 1 else 0)
  have hdiff (f : Counts (d+1) → ℝ) :
      law b M n i f - law b M n j f = ∑ c ∈ S, Δ c * f c := by
    rw [law_on_counts (S := S) hP Finset.subset_union_left f,
      law_on_counts (S := S) hQ Finset.subset_union_right f]
    simp only [Δ, sub_mul, Finset.sum_sub_distrib]
  have hmass : ∑ c ∈ S, Δ c = 0 := by
    simpa only [law, forest_const hM, sub_self, mul_one] using (hdiff (fun _ => 1)).symm
  have hout (c) (hc : c ∉ S) : |Δ c| = 0 := by
    have h := hdiff (fun x => if x = c then 1 else 0)
    change Δ c = _ at h
    simpa [mul_ite, hc] using congrArg abs h
  change distance b M n i j = (∑' c, |Δ c|) / 2
  rw [tsum_eq_sum hout]
  let g := fun c => if 0 < Δ c then (1 : ℝ) else 0
  have hpos : (∑ c ∈ S, Δ c * g c) = (∑ c ∈ S, |Δ c|) / 2 := by
    calc
      _ = ∑ c ∈ S, (|Δ c| + Δ c) / 2 := by
        refine Finset.sum_congr rfl fun c _ => ?_
        unfold g
        split <;> rename_i h
        · rw [abs_of_pos h]
          ring
        · rw [abs_of_nonpos (le_of_not_gt h)]
          ring
      _ = _ := by rw [← Finset.sum_div, Finset.sum_add_distrib, hmass, add_zero]
  rw [← hpos]
  apply le_antisymm
  · refine distance_le fun f hf => ?_
    rw [hdiff]
    have hmax (u) (hu : box u) : (∑ c ∈ S, Δ c * u c) ≤ ∑ c ∈ S, Δ c * g c := by
      refine Finset.sum_le_sum fun c _ => ?_
      unfold g
      split <;> rename_i h
      · exact mul_le_mul_of_nonneg_left (hu c).2 h.le
      · exact mul_le_mul_of_nonpos_left (hu c).1 (le_of_not_gt h)
    refine abs_le'.mpr ⟨hmax f hf, ?_⟩
    have hcomp := hmax (fun c => 1 - f c)
      (fun c => ⟨sub_nonneg.mpr (hf c).2, sub_le_self _ (hf c).1⟩)
    simpa only [mul_sub, mul_one, Finset.sum_sub_distrib, hmass, zero_sub] using hcomp
  · have hg : box g := by
      intro c
      unfold g
      split <;> simp
    rw [← hdiff]
    exact (le_abs_self _).trans (le_distance hM b n i j hg)

end CriticalCensus
