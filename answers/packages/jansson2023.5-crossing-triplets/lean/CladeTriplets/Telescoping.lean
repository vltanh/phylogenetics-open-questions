module
public import CladeTriplets.Dense
@[expose] public noncomputable section
namespace CladeTriplets
open scoped Classical
open Finset
variable {n : ℕ} {T S : Tree n} {U V A B H : Clade n} {a b c : Fin n}

theorem crosses.flip (h : crosses U V) : crosses V U :=
  ⟨by rw [inter_comm];exact h.1,h.2.2,h.2.1⟩

theorem crosses.big (h : crosses U V) : 1 < U.card := by
  obtain ⟨x,k⟩ := h.1
  obtain ⟨y,g,l⟩ := not_subset.mp h.2.1
  exact one_lt_card.mpr ⟨x,(mem_inter.mp k).1,y,g,fun e => l (e ▸ (mem_inter.mp k).2)⟩

theorem crosses.edge (h : crosses U V) (m : U ∈ T.nodes) : U ∈ edges T :=
  mem_filter.mpr ⟨m,fun e => h.2.2 (by rw [e];exact subset_univ _),h.big⟩

theorem neighbors_eq (S : Tree n) (U : Clade n) :
    neighbors S U = (edges S).filter (crosses U) := by
  ext V
  rw [neighbors,mem_filter,mem_filter]
  exact ⟨fun t => ⟨t.2.flip.edge t.1,t.2⟩,fun t => ⟨(edge_info t.1).1,t.2⟩⟩

theorem strip_symm (T S : Tree n) (w : Fin n → ℚ) (U V : Clade n) :
    strips S T w V U = strips T S w U V := by
  rw [strips,strips,inter_comm V U,inter_comm (parent S V \ V)]

theorem band_sum (T S : Tree n) (w : Fin n → ℚ) (m : U ∈ edges T) :
    ∑ V ∈ (edges S).filter (fun V => U ⊆ V), quantity w (band T U ∩ band S V) =
      quantity w (parent T U \ cover S U) := by
  obtain ⟨j,_,h⟩ := edge_info m
  have q := T.inhabited_nodes U j
  obtain ⟨a,i⟩ := T.inhabited_nodes U j
  simp only [← atoms]
  rw [sum_comm]
  apply sum_congr rfl
  intro c _
  by_cases t : c ∈ parent T U \ cover S U
  · obtain ⟨r,e⟩ := mem_sdiff.mp t
    obtain ⟨V,v,k,d⟩ := stop_exists h (cover_node S q) (sub_cover S q) e
    rw [sum_eq_single_of_mem V (mem_filter.mpr ⟨v,k⟩)]
    · have f := mem_inter.mpr (show c ∈ band T U ∧ c ∈ band S V from
        ⟨mem_sdiff.mpr ⟨r,fun b => e (sub_cover S q b)⟩,d⟩)
      simp [atom,f,t]
    intro W l n
    obtain ⟨p,g⟩ := mem_filter.mp l
    have z : c ∉ band S W := fun y => n (stop_unique p v (g i) (k i) y d)
    simp [atom,z]
  rw [atom,ite_eq_right t]
  apply sum_eq_zero
  intro V l
  obtain ⟨v,k⟩ := mem_filter.mp l
  rw [atom]
  apply ite_eq_right
  intro y
  obtain ⟨f,g⟩ := mem_inter.mp y
  exact t (mem_sdiff.mpr ⟨(mem_sdiff.mp f).1,fun z =>
    (mem_sdiff.mp g).2 ((cover_le q (edge_info v).1).mpr k z)⟩)

theorem containing (T S : Tree n) (w : Fin n → ℚ) :
    ∑ U ∈ edges T, ∑ V ∈ edges S, (if U ⊆ V then strips T S w U V else 0) =
      nested T S w := by
  apply sum_congr rfl
  intro U m
  rw [← sum_filter,← band_sum T S w m,mul_sum]
  apply sum_congr rfl
  intro V v
  rw [strips,inter_eq_left.mpr (mem_filter.mp v).2]
  rfl

theorem equal_sum (T S : Tree n) (w : Fin n → ℚ) :
    ∑ U ∈ edges T, ∑ V ∈ edges S, (if U = V then strips T S w U V else 0) =
      equalCorrection T S w := by
  simp only [sum_ite_eq]
  have e : edges T ∩ edges S = (edges T).filter fun U => U ∈ edges S := by
    ext;simp
  rw [equalCorrection,e,sum_filter]
  apply sum_congr rfl
  intro U _
  have k : (parent T U \ U) ∩ (parent S U \ U) = (parent T U ∩ parent S U) \ U := by
    ext;simp only [mem_sdiff,mem_inter];tauto
  rw [strips,inter_self,k]

end CladeTriplets
