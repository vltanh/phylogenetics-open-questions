module
public import CladeTriplets.Sparse
@[expose] public noncomputable section
namespace CladeTriplets
open scoped Classical
open Finset
variable {n : ℕ} {T S : Tree n} {U V A B H : Clade n} {a b c : Fin n}

theorem child_total (T : Tree n) (w : Fin n → ℚ) (U V : Clade n)
    (hu : U ∈ T.nodes) (k : 1 < U.card) :
    quantity w (U ∩ V) = ∑ H ∈ children T U, quantity w (H ∩ V) := by
  simp only [← atoms]
  rw [sum_comm (s := children T U)]
  apply sum_congr rfl
  intro x _
  by_cases e : x ∈ U
  · obtain ⟨H,h,m⟩ := child_of hu e k
    rw [sum_eq_single_of_mem H h]
    · simp [atom,e,m]
    intro W j n
    have z : x ∉ W := fun y => n (child_unique j h y m)
    simp [atom,z]
  rw [atom,ite_eq_right (fun t => e (mem_inter.mp t).1),eq_comm]
  apply sum_eq_zero
  intro H h
  have z : x ∉ H := fun y => e ((ssubset_def.mp (child_info h).2.1).1 y)
  simp [atom,z]

theorem child_moments (T S : Tree n) (w : Fin n → ℚ)
    (U V : Clade n) (hu : U ∈ T.nodes) (hv : V ∈ S.nodes) (hc : crosses U V) :
    quantity w (U ∩ V) =
      (∑ H ∈ (children T U).filter (fun H => cover S H ⊆ V), quantity w H) +
      ∑ H ∈ (children T U).filter (fun H => crosses H V), quantity w (H ∩ V) := by
  rw [child_total T w U V hu hc.big,sum_filter,sum_filter,← sum_add_distrib]
  apply sum_congr rfl
  intro H h
  obtain ⟨q,l,_⟩ := child_info h
  have m : ¬V ⊆ H := fun a => hc.2.2 (a.trans (ssubset_def.mp l).1)
  simp only [cover_le (T.inhabited_nodes _ q) hv]
  by_cases t : H ⊆ V
  · simp [t,crosses]
  by_cases e : (H ∩ V).Nonempty
  · have g : crosses H V := ⟨e,t,m⟩
    simp [t,g]
  simp [t,not_nonempty_iff_eq_empty.mp e]

theorem carried_or_path (T S : Tree n) (U V : Clade n)
    (hu : U ∈ T.nodes) (hv : V ∈ S.nodes) :
    crosses U V ↔ V ⊂ cover S U ∧ ¬ cover T V ⊆ U ∧
      (V ∈ paths T S U ∨ ∃ H ∈ children T U, crosses H V) := by
  have i := T.inhabited_nodes _ hu
  have j := S.inhabited_nodes _ hv
  rw [cover_le j hu]
  constructor
  · intro e
    obtain ⟨x,h⟩ := e.1
    obtain ⟨a,b⟩ := mem_inter.mp h
    have k : V ⊂ cover S U := by
      have g : ¬cover S U ⊆ V := fun f => e.2.1 ((cover_le i hv).mp f)
      exact ssubset_def.mpr ⟨(S.chain hv (cover_node S i) b (sub_cover S i a)).resolve_right g,g⟩
    refine ⟨k,e.2.2,?_⟩
    obtain ⟨H,m,t⟩ := child_of hu a e.big
    obtain ⟨q,l,_⟩ := child_info m
    by_cases r : H ⊆ V
    · exact Or.inl (mem_filter.mpr ⟨hv,k,H,m,(cover_le (T.inhabited_nodes _ q) hv).mpr r⟩)
    exact Or.inr ⟨H,m,⟨x,mem_inter.mpr ⟨t,b⟩⟩,r,fun s =>
      e.2.2 (s.trans (ssubset_def.mp l).1)⟩
  rintro ⟨k,v,t⟩
  refine ⟨?_,fun e => (ssubset_def.mp k).2 ((cover_le i hv).mpr e),v⟩
  rcases t with t|⟨H,m,g⟩
  · obtain ⟨_,_,H,m,h⟩ := mem_filter.mp t
    obtain ⟨q,l,_⟩ := child_info m
    obtain ⟨x,a⟩ := T.inhabited_nodes _ q
    exact ⟨x,mem_inter.mpr ⟨(ssubset_def.mp l).1 a,h (sub_cover S ⟨x,a⟩ a)⟩⟩
  obtain ⟨x,b⟩ := g.1
  obtain ⟨a,d⟩ := mem_inter.mp b
  exact ⟨x,mem_inter.mpr ⟨(ssubset_def.mp (child_info m).2.1).1 a,d⟩⟩

end CladeTriplets
