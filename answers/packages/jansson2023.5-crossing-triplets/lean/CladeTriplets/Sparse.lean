module
public import CladeTriplets.Telescoping
@[expose] public noncomputable section
namespace CladeTriplets
open scoped Classical
open Finset
variable {n : ℕ} {T S : Tree n} {U V A B H : Clade n} {a b c : Fin n}

@[simp] theorem quantity_zero (w : Fin n → ℚ) : quantity w ∅ = 0 := by simp [quantity]

theorem opp_zero (T S : Tree n) (w : Fin n → ℚ) (j : ¬crosses U V) :
    opposite T S w U V = 0 := by
  by_cases h : (U ∩ V).Nonempty
  · by_cases v : U ⊆ V
    · have e : U ∩ (parent S V \ V) = ∅ := by
        ext x;have := @v x;simp only [mem_inter,mem_sdiff,notMem_empty];tauto
      simp [opposite,e]
    have f : V ⊆ U := by_contra fun k => j ⟨h,v,k⟩
    have e : V ∩ (parent T U \ U) = ∅ := by
      ext x;have := @f x;simp only [mem_inter,mem_sdiff,notMem_empty];tauto
    simp [opposite,e]
  simp [opposite,not_nonempty_iff_eq_empty.mp h]

theorem opposite_sparse (T S : Tree n) (w : Fin n → ℚ) :
    tripleWeight T S w (fun i j => i ≠ 0 ∧ j ≠ 0 ∧ i ≠ j) = sparseOpp T S w := by
  rw [opp_dense,sparseOpp]
  apply sum_congr rfl
  intro U _
  rw [neighbors_eq,sum_filter]
  apply sum_congr rfl
  intro V _
  split
  · rfl
  next h => exact opp_zero T S w h

theorem split_strips (T S : Tree n) (w : Fin n → ℚ) (U V : Clade n) :
    strips T S w U V =
      (if U ⊆ V then strips T S w U V else 0) +
      (if V ⊆ U then strips S T w V U else 0) -
      (if U = V then strips T S w U V else 0) +
      (if crosses U V then strips T S w U V else 0) := by
  rw [strip_symm T S w U V]
  by_cases h : (U ∩ V).Nonempty
  · have e : U = V ↔ U ⊆ V ∧ V ⊆ U :=
      ⟨fun g => ⟨g.subset,g.symm.subset⟩,fun g => Subset.antisymm g.1 g.2⟩
    simp only [crosses,h,true_and,e]
    by_cases j : U ⊆ V <;> by_cases k : V ⊆ U <;> simp [j,k]
  have e : strips T S w U V = 0 := by simp [strips,not_nonempty_iff_eq_empty.mp h,pairWeight]
  simp [e]

theorem same_sparse (T S : Tree n) (w : Fin n → ℚ) :
    tripleWeight T S w (fun i j => i ≠ 0 ∧ i = j) = sparseSame T S w := by
  rw [same_dense,sparseSame,← containing,← containing,← equal_sum]
  rw [sum_comm (s := edges S)]
  simp only [neighbors_eq,sum_filter,← sum_add_distrib,← sum_sub_distrib]
  exact sum_congr rfl fun U _ => sum_congr rfl fun V _ => split_strips T S w U V

theorem distance_split (T S : Tree n) (w : Fin n → ℚ) :
    tripleWeight T S w (fun i j => i ≠ j) =
      tripleWeight T S w (fun i _ => i ≠ 0) + tripleWeight S T w (fun i _ => i ≠ 0)
      - 2 * tripleWeight T S w (fun i j => i ≠ 0 ∧ i = j)
      - tripleWeight T S w (fun i j => i ≠ 0 ∧ j ≠ 0 ∧ i ≠ j) := by
  simp only [tripleWeight,mul_sum,← sum_add_distrib,← sum_sub_distrib]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  apply sum_congr rfl
  intro c _
  generalize shape T a b c = i
  generalize shape S a b c = j
  by_cases e : i = j
  · subst j
    simp only [ne_eq,not_true_eq_false,and_false,ite_false,and_true]
    ring_nf
  by_cases h : i = 0 <;> by_cases g : j = 0
  · exact (e (h.trans g.symm)).elim
  · simp [h,g,Ne.symm g]
  · simp [h,g]
  simp [e,h,g]

theorem sparse_distance (T S : Tree n) (w : Fin n → ℚ) :
    tripleWeight T S w (fun i j => i ≠ j) =
      resolved T w + resolved S w - 2*sparseSame T S w - sparseOpp T S w := by
  rw [distance_split,resolved_mass,resolved_mass,same_sparse,opposite_sparse]

end CladeTriplets
