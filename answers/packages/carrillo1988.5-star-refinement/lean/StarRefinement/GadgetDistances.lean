module
public import StarRefinement.SpokeDistances
@[expose] public noncomputable section
namespace StarRefinement
open scoped BigOperators

def shortIndex (j : Fin m) : Fin (2*m+1) := ⟨j.val+1,by omega⟩
def dataIndex (j : Fin m) : Fin (2*m+1) := ⟨m+1+j.val,by omega⟩

theorem gadget_center (w : Fin m → List Bool) : gadget w 0 = [some false,none] := by simp [gadget]

theorem gadget_short (w : Fin m → List Bool) (j : Fin m) : gadget w (shortIndex j) = [none] := by
  simp [gadget,shortIndex,show ¬j.val+1 = 0 by omega,show j.val+1 ≤ m by omega]

theorem gadget_data (w : Fin m → List Bool) (j : Fin m) :
    gadget w (dataIndex j) = [some false,none]++(w j).map some := by
  have nz : m+1+j.val ≠ 0 := by omega
  have big : ¬m+1+j.val ≤ m := by omega
  simp [gadget,dataIndex,nz,big]

theorem index_sum_split (f : Fin (2*m+1) → ℝ) :
    (∑ i,f i) = f 0+(∑ j : Fin m,f (shortIndex j))+(∑ j : Fin m,f (dataIndex j)) := by
  have eq := Fintype.sum_equiv (finCongr (show 2*m = m+m by omega))
    (fun i : Fin (2*m) => f i.succ) (fun i : Fin (m+m) => f ⟨i.val+1,by omega⟩)
    (fun i => by congr 1)
  rw [Fin.sum_univ_add] at eq
  have short (j : Fin m) : (⟨(Fin.castAdd m j).val+1,by omega⟩ : Fin (2*m+1)) = shortIndex j := by
    apply Fin.ext
    rfl
  have data (j : Fin m) : (⟨(Fin.natAdd m j).val+1,by omega⟩ : Fin (2*m+1)) = dataIndex j := by
    apply Fin.ext
    simp [dataIndex]
    omega
  simp only [short,data] at eq
  rw [Fin.sum_univ_succ,eq]
  ring

theorem center_data_distance (w : Fin m → List Bool) (j : Fin m) :
    distance unitPrice (gadget w 0) (gadget w (dataIndex j)) = ((w j).length:ℝ) := by
  rw [gadget_center,gadget_data]
  simpa using prefix_distance (some false : Mark) none ((w j).map some)

theorem short_data_distance (w : Fin m → List Bool) (i j : Fin m) :
    distance unitPrice (gadget w (shortIndex i)) (gadget w (dataIndex j)) = 1+((w j).length:ℝ) := by
  rw [gadget_short,gadget_data]
  simpa using single_prefix_distance (some false : Mark) none ((w j).map some)

theorem center_short_distance (w : Fin m → List Bool) (j : Fin m) :
    distance unitPrice (gadget w 0) (gadget w (shortIndex j)) = 1 := by
  rw [gadget_center,gadget_short,distance_symm unitPrice unit_metric.1]
  simpa using single_prefix_distance (some false : Mark) none []

theorem center_data_unique (w : Fin m → List Bool) (j : Fin m) :
    ∃! P : List (PairCol Mark), pairLegal P (gadget w 0) (gadget w (dataIndex j)) ∧
      pairCost unitPrice P = distance unitPrice (gadget w 0) (gadget w (dataIndex j)) := by
  rw [gadget_center,gadget_data]
  exact prefix_unique (some false) none ((w j).map some) (by simp) (by simp)

theorem center_short_unique (w : Fin m → List Bool) (j : Fin m) :
    ∃! P : List (PairCol Mark), pairLegal P (gadget w 0) (gadget w (shortIndex j)) ∧
      pairCost unitPrice P = distance unitPrice (gadget w 0) (gadget w (shortIndex j)) := by
  rw [gadget_center,gadget_short]
  exact unique_reverse unitPrice unit_metric.1 [none] [some false,none]
    (single_prefix_unique (some false) none [] (by simp) (by simp))

theorem center_sum (w : Fin m → List Bool) : starSum unitPrice (gadget w) 0 = m+∑ j,((w j).length:ℝ) := by
  rw [starSum,index_sum_split]
  simp only [distance_self unitPrice unit_metric.1,center_short_distance,center_data_distance,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,zero_add]

theorem short_sum (w : Fin m → List Bool) (i : Fin m) :
    starSum unitPrice (gadget w) (shortIndex i) = m+1+∑ j,((w j).length:ℝ) := by
  rw [starSum,index_sum_split]
  rw [distance_symm unitPrice unit_metric.1,center_short_distance]
  have same (j : Fin m) : distance unitPrice (gadget w (shortIndex i)) (gadget w (shortIndex j)) = 0 := by
    rw [gadget_short,gadget_short,distance_self unitPrice unit_metric.1]
  simp only [same,short_data_distance,Finset.sum_const_zero,Finset.sum_add_distrib,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
  ring

end StarRefinement
