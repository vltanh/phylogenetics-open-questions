module

public import FoldingGap.ClusterDefs
public import FoldingGap.Multigraph

@[expose] public section

noncomputable section
namespace FoldingGap
open Finset
open scoped Classical BigOperators

namespace Side

variable {V S : Type} {N : Graph V S} {z x y : V} {F : V → Prop}

theorem selected {x : V} (s : Side N z F) (ok : Multi N) (h : F x) : Reach N z x := by
  by_cases e : x = z
  · rw [e]
  obtain ⟨p,a,f⟩ := s.select x (fun q => s.stem (q ▸ h)) e
  exact (s.selected ok (f.mpr h)).tail a
termination_by N.rank x
decreasing_by exact ok.increases p x a

theorem uniform (s : Side N z F) (ok : Multi N) (e : Arc N x y) (n : ¬ Hybrid N y)
    (ne : y ≠ z) : F x ↔ F y := by
  obtain ⟨p,a,f⟩ := s.select y (fun q => ok.no_parent x (q ▸ e)) ne
  unfold Hybrid at n
  have eq : x = p := mem_eq_of_length_le_one (by omega)
    ((ok.adjacency _ _).mp e) ((ok.adjacency _ _).mp a)
  rwa [eq]

theorem propagate (s : Side N z F) (ok : Multi N) (e : Arc N x y) (n : ¬ Hybrid N y)
    (h : F x) : F y := by
  by_cases eq : y = z
  · exact eq.symm ▸ s.start
  · exact (s.uniform ok e n eq).mp h

end Side

end FoldingGap
