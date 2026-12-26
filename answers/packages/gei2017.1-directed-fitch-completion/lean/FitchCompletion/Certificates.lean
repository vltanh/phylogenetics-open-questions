import FitchCompletion.Reduction
import Init.Data.List.Pairwise

namespace FitchCompletion

theorem finRange_nodup (n : Nat) : (List.finRange n).Nodup := by
  apply List.nodup_iff_eq_of_getElem_eq.mpr
  intro i j hi hj h
  have he := congrArg Fin.val h
  simpa using he

theorem vertices_nodup (n M : Nat) : (vertices n M).Nodup := by
  unfold vertices
  apply List.nodup_append.mpr
  refine ⟨?_, ?_, ?_⟩
  · exact (finRange_nodup n).map Sum.inl (fun _ _ h he => h (Sum.inl.inj he))
  · exact (finRange_nodup M).map Sum.inr (fun _ _ h he => h (Sum.inr.inj he))
  · intro x hx y hy
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp hx
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp hy
    simp

theorem vertex_certificate (n M : Nat) :
    (vertices n M).length = n+M ∧ (vertices n M).Nodup ∧
      ∀ x : Fin n ⊕ Fin M, x ∈ vertices n M :=
  ⟨vertex_count n M, vertices_nodup n M, mem_vertices⟩

end FitchCompletion
