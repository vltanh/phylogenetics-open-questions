module
public import AlignmentMargins.SpineSplit
public import AlignmentMargins.Reference

@[expose] public section

open AlignmentMargins Finset Filter
namespace AlignmentMarginsProof

namespace Spine

variable {n : ℕ} {hn : 4 ≤ n} {π : Equiv.Perm (Fin n)} {t : ℝ} {ht : 0 < t}
  {ht' : t ≤ 1/2}

local notation "T" => tree hn π t ht ht'

open scoped Classical

lemma corr_factor (i j : Fin n) (hi : 0 < (π i).val) (hij : (π i).val < (π j).val)
    (v : Fin (n-2+n)) :
    (if (i ∈ splitSide T v) ≠ (j ∈ splitSide T v) then (T).theta v else 1) =
      (if v = tip π i then (1/2:ℝ) else 1) *
      (if v = tip π j then (1/2:ℝ)^(if (π j).val = n-1 then 2 else 1 : ℕ) else 1) *
      (if (π i).val ≤ v.val ∧ v.val < min (π j).val (n-2) then (1/2:ℝ) else 1) := by
  have hnij : i ≠ j := fun e => by simp [e] at hij
  have htip (k : Fin n) : (tip π k).val = n-2+(π k).val := rfl
  by_cases h : v = tip π i
  · subst v
    have hv : ¬(tip π i).val < n-2 := by rw [htip]; omega
    have hx : ¬(tip π i).val < min (π j).val (n-2) := by omega
    simp [below_spine,hv,hnij,hx]
    rw [htip]
    split_ifs <;> first | omega | norm_num
  by_cases h' : v = tip π j
  · subst v
    have hv : ¬(tip π j).val < n-2 := by rw [htip]; omega
    have hx : ¬(tip π j).val < min (π j).val (n-2) := by omega
    simp [below_spine,hv,hnij.symm,hx]
    rw [htip]
    split_ifs <;> first | omega | norm_num
  simp only [below_spine,h,h',false_or,ite_false,one_mul,ne_eq]
  simp only [lt_min_iff,eq_iff_iff]
  split_ifs <;> first | rfl | omega

lemma spine_count (i j : Fin n) (hij : (π i).val < (π j).val) :
    (univ.filter fun v : Fin (n-2+n) =>
      (π i).val ≤ v.val ∧ v.val < min (π j).val (n-2)).card =
        min (π j).val (n-2) - (π i).val := by
  let a : Fin (n-2+n) := ⟨(π i).val,by omega⟩
  let b : Fin (n-2+n) := ⟨min (π j).val (n-2),by omega⟩
  have eq : (univ.filter fun v : Fin (n-2+n) =>
      (π i).val ≤ v.val ∧ v.val < min (π j).val (n-2)) = Ico a b := by
    ext v
    simp only [mem_filter,mem_univ,true_and,mem_Ico]
    rfl
  rw [eq,Fin.card_Ico]

lemma induced_corr (i j : Fin n) (hi : 0 < (π i).val) (hij : (π i).val < (π j).val) :
    corr T i j = (1/2:ℝ)^(2 + ((π j).val - (π i).val)) := by
  change (∏ v : Fin (n-2+n),
    if (i ∈ splitSide T v) ≠ (j ∈ splitSide T v) then (T).theta v else 1) = _
  simp_rw [corr_factor i j hi hij]
  rw [prod_mul_distrib,prod_mul_distrib,Fintype.prod_ite_eq',Fintype.prod_ite_eq',
      ← prod_filter,prod_const,spine_count i j hij,← pow_succ',← pow_add]
  congr 1
  split <;> omega

lemma same_backbone {i j : Fin n} (hi : i.val ≠ 0) (hj : j.val ≠ 0) (h : i ≠ j) :
    corr (tree hn (Equiv.refl _) t ht ht') i j =
    corr (tree hn (rev n) t ht ht') i j := by
  suffices ∀ a b : Fin n, 0 < a.val → a.val < b.val →
      corr (tree hn (Equiv.refl _) t ht ht') a b =
      corr (tree hn (rev n) t ht ht') a b by
    rcases lt_or_gt_of_ne h with h' | h'
    · exact this i j (by omega) h'
    rw [model_corr_symm _ i j,model_corr_symm _ i j]
    exact this j i (by omega) h'
  intro a b ha hb
  have ea : (rev n a).val = n-a.val := by rw [rev_value,ite_eq_right ha.ne']
  have eb : (rev n b).val = n-b.val := by rw [rev_value,ite_eq_right (by omega)]
  rw [induced_corr (π := Equiv.refl _) a b ha hb,model_corr_symm _ a b,
      induced_corr (π := rev n) b a (by omega) (by omega),ea,eb]
  simp only [Equiv.refl_apply]
  rw [show n-a.val-(n-b.val)=b.val-a.val by omega]

end Spine
end AlignmentMarginsProof
