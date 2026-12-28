module

public import SequenceML.Scale
public import SequenceML.Traverse

set_option autoImplicit false

@[expose] public section

namespace SequenceML
noncomputable section
open Finset
open scoped Classical

variable {n s v : ℕ} {P : Type}


lemma one_mode (x : Alignment n s) (N : Network v) (d : Design v P)
    (atNode : Fin n → Vertex v) (m : Mode n) :
    MvPolynomial.C ((profiles x).coeff m) * response N d atNode (representatives n s m) =
      ∑ r : Alignment n s, if profile r = m then
        MvPolynomial.C (linearWeight x r) * response N d atNode r else 0 := by
  rw [Proof.column_product,map_sum,sum_mul]
  refine sum_congr rfl fun r _ => ?_
  by_cases k : profile r = m
  · have b : profile (representatives n s m) = m := by
      have h : ∃ q : Alignment n s, profile q = m := ⟨r,k⟩
      simp only [representatives,dite_eq_left h]
      exact Classical.choose_spec h
    rw [ite_eq_left k,ite_eq_left k,Proof.mode_response N d atNode _ _ (b.trans k.symm)]
  simp [k]

/-- `thm:compile` Using one response per surviving site profile gives the same polynomial as the full locus transform. -/
theorem Proof.compress {n s v : ℕ} {P : Type} (N : Network v) (d : Design v P)
    (atNode : Fin n → Vertex v) (x : Alignment n s) :
    compressed N d atNode x = polynomial N d atNode x := by
  let S := univ.image (@profile n s)
  have a : (profiles x).support ⊆ S := by
    intro m e
    obtain ⟨r,h,_⟩ := support_witness _ _ e
    exact mem_image.mpr ⟨r,mem_univ _,h⟩
  unfold compressed polynomial
  refine Eq.trans (sum_subset a ?_) ?_
  · intro m _ h
    rw [MvPolynomial.mem_support_iff,not_ne_iff] at h
    simp [h]
  simp_rw [one_mode]
  rw [sum_comm]
  refine sum_congr rfl fun r _ => ?_
  have h : profile r ∈ S := mem_image.mpr ⟨r,mem_univ _,rfl⟩
  simp only [sum_ite_eq,h,ite_true]
  exact (fold_scale rfl N d x (schedule v) (initial atNode)).symm

end
end SequenceML
