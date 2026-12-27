module
public import HomologyChoice.Defs
import Mathlib.Tactic
@[expose] public noncomputable section
namespace HomologyChoice
open Finset
open scoped Classical

variable {I : Type} [Fintype I]

theorem attainable (c h : I → ℝ) (b v : ℝ) (hp : pair c h b v) :
    ∃ w, law w ∧ mean w c ≤ b ∧ mean w h = v := by
  obtain ⟨i,j,t,ht,cost,gain⟩ := hp
  let w := fun x => (if x = i then 1-t else 0) + (if x = j then t else 0)
  have eq (f : I → ℝ) : mean w f = (1-t)*f i + t*f j := by
    simp [mean,w,add_mul,sum_add_distrib,ite_mul]
  refine ⟨w,⟨?_,?_⟩,(eq c).le.trans cost,(eq h).trans gain⟩
  · intro x
    exact add_nonneg (ite_nonneg (sub_nonneg.mpr ht.2) le_rfl) (ite_nonneg ht.1 le_rfl)
  · simp [w,sum_add_distrib]

theorem candidates (c h : I → ℝ) (b : ℝ) (feasible : ∃ i, c i ≤ b) :
    ∃ v, pair c h b v ∧ rival c h b v := by
  obtain ⟨a,ha⟩ := feasible
  let value := fun z : I × I =>
    if c z.1 < b ∧ b < c z.2 then
      ((c z.2-b)*h z.1 + (b-c z.1)*h z.2) / (c z.2-c z.1)
    else if c z.1 ≤ b then h z.1 else h a
  have single (i : I) (hi : c i ≤ b) : pair c h b (h i) := by
    exact ⟨i,i,0,⟨le_rfl,zero_le_one⟩,by simpa using hi,by simp⟩
  have valid (z : I × I) : pair c h b (value z) := by
    obtain ⟨i,j⟩ := z
    by_cases cross : c i < b ∧ b < c j
    · have pos := sub_pos.mpr (cross.1.trans cross.2)
      have ht : (b-c i)/(c j-c i) ∈ Set.Icc (0:ℝ) 1 :=
        ⟨div_nonneg (sub_nonneg.mpr cross.1.le) pos.le,
          (div_le_one pos).mpr (sub_le_sub cross.2.le le_rfl)⟩
      refine ⟨i,j,_,ht,le_of_eq ?_,?_⟩
      · field_simp
        ring
      · simp only [value,ite_eq_left cross]
        field_simp
        ring
    by_cases hi : c i ≤ b
    · simpa [value,cross,hi] using single i hi
    · simpa [value,cross,hi] using single a ha
  obtain ⟨z,_,high⟩ := exists_max_image univ value ⟨(a,a),mem_univ _⟩
  refine ⟨value z,valid z,?_,?_⟩
  · intro i hi
    simpa [value,hi,not_lt.mpr hi] using high (i,i) (mem_univ _)
  · intro i j hi hj
    have pos := sub_pos.mpr (hi.trans hj)
    rw [mul_comm (c j-c i)]
    apply (div_le_iff₀ pos).mp
    simpa [value,hi,hj] using high (i,j) (mem_univ _)

end HomologyChoice
