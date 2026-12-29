module

public import QuartetOracle.CubicDefs

@[expose] public section

namespace QuartetOracle

open Finset

variable {V : Type} [DecidableEq V] [Fintype V] (G : Marked V)

private theorem boundary (S : Finset V) :
    (shoreEdges G S).card = arcCount G S Sᶜ := by
  unfold arcCount
  congr 1
  ext ⟨x,y⟩
  simp [shoreEdges]

theorem arc_symmetry (S T : Finset V) :
    arcCount G S T = arcCount G T S := by
  refine card_bij' (fun e _ => e.swap) (fun e _ => e.swap) ?_ ?_ ?_ ?_
  · rintro ⟨x,y⟩
    simp only [mem_filter, mem_univ, true_and, Prod.swap_prod_mk]
    exact fun ⟨a,b,c⟩ => ⟨c, G.reverse _ _ b, a⟩
  · rintro ⟨x,y⟩
    simp only [mem_filter, mem_univ, true_and, Prod.swap_prod_mk]
    exact fun ⟨a,b,c⟩ => ⟨c, G.reverse _ _ b, a⟩
  · exact fun _ _ => rfl
  · exact fun _ _ => rfl

theorem uncross (S T : Finset V) :
    (shoreEdges G S).card + (shoreEdges G T).card =
      (shoreEdges G (S ∩ T)).card + (shoreEdges G (S ∪ T)).card +
        2 * arcCount G (S \ T) (T \ S) := by
  simp_rw [boundary]
  rw [two_mul, arc_symmetry G (S \ T) (T \ S)]
  conv_rhs =>
    rhs
    lhs
    rw [arc_symmetry]
  simp only [arcCount, card_eq_sum_ones, sum_filter, ← sum_add_distrib]
  apply sum_congr rfl
  rintro ⟨x,y⟩ _
  by_cases hx : x ∈ S <;> by_cases hy : y ∈ S <;> by_cases hu : x ∈ T <;>
    by_cases hv : y ∈ T <;> simp [hx, hy, hu, hv]

private theorem nontrivial {S : Finset V}
    (ne : S.Nonempty) (co : Sᶜ.Nonempty) (h : threeConnected G) :
    3 ≤ (shoreEdges G S).card := by
  apply h S ne
  rintro rfl
  simp at co

private theorem corner {S T : Finset V} (c : threeConnected G)
    (s : (shoreEdges G S).card = 3) (t : (shoreEdges G T).card = 3)
    (both : (S ∩ T).Nonempty) (out : (S ∪ T)ᶜ.Nonempty) :
    (shoreEdges G (S ∩ T)).card = 3 := by
  have sub : S ∩ T ⊆ S ∪ T := (inter_subset_left.trans subset_union_left)
  have b := nontrivial G both (out.mono (Finset.compl_subset_compl.mpr sub)) c
  have a := nontrivial G (both.mono sub) out c
  have id := uncross G S T
  omega

theorem laminar (c : threeConnected G) (S T : Finset V)
    (s : (shoreEdges G S).card = 3) (t : (shoreEdges G T).card = 3)
    (out : (S ∪ T)ᶜ.Nonempty) :
    Disjoint S T ∨ S ⊆ T ∨ T ⊆ S := by
  by_contra! ne
  obtain ⟨n, ns, nt⟩ := ne
  obtain ⟨v, vs, vt⟩ := Finset.not_disjoint_iff.mp n
  have a := corner G c s t ⟨v, mem_inter.mpr ⟨vs,vt⟩⟩ out
  have tc : (shoreEdges G Tᶜ).card = 3 := by
    rw [boundary, compl_compl, arc_symmetry, ← boundary, t]
  obtain ⟨u,uh⟩ := sdiff_nonempty.mpr ns
  obtain ⟨w,wh⟩ := sdiff_nonempty.mpr nt
  have b := corner G c s tc ⟨u, by simpa using uh⟩ ⟨w, by simpa [and_comm] using wh⟩
  have eq : (S ∩ T) ∩ (S ∩ Tᶜ) = ∅ := by ext; simp; tauto
  have un : (S ∩ T) ∪ (S ∩ Tᶜ) = S := by ext; simp
  have id := uncross G (S ∩ T) (S ∩ Tᶜ)
  rw [eq, un, s, a, b] at id
  have zero : (shoreEdges G ∅).card = 0 := by simp [shoreEdges]
  omega


theorem opposite_cut (S : Finset V) :
    (shoreEdges G Sᶜ).card = (shoreEdges G S).card := by
  rw [boundary, compl_compl, arc_symmetry, ← boundary]

end QuartetOracle
