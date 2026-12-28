module
public import StarRefinement.GadgetDistances
@[expose] public noncomputable section
namespace StarRefinement
open scoped BigOperators

theorem data_center_margin (lengths dist : Fin m → ℝ) (i : Fin m)
    (triangle : ∀ j, lengths j - lengths i ≤ dist j) :
    (m : ℝ) + (∑ j, lengths j) + lengths i ≤
      lengths i + m * (1 + lengths i) + ∑ j, dist j := by
  have h := Finset.sum_le_sum (s := Finset.univ) (fun j _ => triangle j)
  rw [Finset.sum_sub_distrib] at h
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  nlinarith


theorem index_other (i : Fin (2*m+1)) (other : i ≠ 0) :
    (∃ j : Fin m, i = shortIndex j) ∨ (∃ j : Fin m, i = dataIndex j) := by
  have positive : 0 < i.val := by
    by_contra neg
    apply other
    apply Fin.ext
    simp only [Fin.val_zero]
    omega
  by_cases small : i.val ≤ m
  · refine Or.inl ⟨⟨i.val-1,by omega⟩,?_⟩
    apply Fin.ext
    simp [shortIndex]
    omega
  · refine Or.inr ⟨⟨i.val-(m+1),by omega⟩,?_⟩
    apply Fin.ext
    simp [dataIndex]
    omega

theorem data_sum (w : Fin m → List Bool) (i : Fin m) :
    starSum unitPrice (gadget w) (dataIndex i) =
      ((w i).length:ℝ)+m*(1+((w i).length:ℝ))+
        ∑ j,distance unitPrice (gadget w (dataIndex i)) (gadget w (dataIndex j)) := by
  rw [starSum,index_sum_split,distance_symm unitPrice unit_metric.1,center_data_distance]
  have short (j : Fin m) : distance unitPrice (gadget w (dataIndex i)) (gadget w (shortIndex j)) =
      1+((w i).length:ℝ) := by
    rw [distance_symm unitPrice unit_metric.1,short_data_distance]
  simp only [short,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]

theorem short_center_strict (w : Fin m → List Bool) (i : Fin m) :
    starSum unitPrice (gadget w) 0 < starSum unitPrice (gadget w) (shortIndex i) := by
  rw [center_sum,short_sum]
  linarith

theorem data_center_strict (w : Fin m → List Bool) (live : ∀ i,w i ≠ []) (i : Fin m) :
    starSum unitPrice (gadget w) 0 < starSum unitPrice (gadget w) (dataIndex i) := by
  have triangle (j : Fin m) : ((w j).length:ℝ)-(w i).length ≤
      distance unitPrice (gadget w (dataIndex i)) (gadget w (dataIndex j)) := by
    have tri := distance_triangle unitPrice unit_metric (gadget w 0) (gadget w (dataIndex i)) (gadget w (dataIndex j))
    rw [center_data_distance,center_data_distance] at tri
    linarith
  have margin := data_center_margin (fun j => ((w j).length:ℝ))
    (fun j => distance unitPrice (gadget w (dataIndex i)) (gadget w (dataIndex j))) i triangle
  rw [center_sum,data_sum]
  have positive : (0:ℝ) < (w i).length := by
    have hz : 0 < (w i).length := by simpa only [List.length_pos_iff] using live i
    exact_mod_cast hz
  linarith

/-- Manuscript theorem `hard`, in the original concrete alignment model. -/
theorem gadget_unique_core (w : Fin m → List Bool) (live : ∀ i, w i ≠ []) (i : Fin (2*m+1))
    (other : i ≠ 0) : starSum unitPrice (gadget w) 0 < starSum unitPrice (gadget w) i ∧
    ∃! P : List (PairCol Mark), pairLegal P (gadget w 0) (gadget w i) ∧
      pairCost unitPrice P = distance unitPrice (gadget w 0) (gadget w i) := by
  rcases index_other i other with ⟨j,rfl⟩|⟨j,rfl⟩
  · exact ⟨short_center_strict w j,center_short_unique w j⟩
  · exact ⟨data_center_strict w live j,center_data_unique w j⟩

end StarRefinement
