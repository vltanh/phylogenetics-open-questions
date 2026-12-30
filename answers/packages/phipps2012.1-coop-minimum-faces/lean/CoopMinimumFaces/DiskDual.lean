module

public import CoopMinimumFaces.CutCoding
public import CoopMinimumFaces.Suppress

set_option autoImplicit false

@[expose] public section

namespace CoopMinimumFaces

open Finset
open scoped BigOperators

noncomputable section

open scoped Classical

open Equiv Equiv.Perm CombinatorialMap

variable {D : Type}  {M N : CombinatorialMap D} {x y z a : D} {p q : List D}
  {w : D → ℚ} {n : ℕ} {t : Fin n → D} {d : MetricTable}

variable {g : PlaneMap}

theorem to_cut_model (h : isCOOP g) (hr : realizes g d) :
    ∃ dual, diskEmbedded dual ∧ dual.terminals.length = g.terminals.length ∧
      cutRealizes dual d ∧ hiddenCount dual = rank g := by
  have hn : 3 ≤ g.terminals.length := h.2.1
  have h0 : 0 < g.terminals.length := by omega
  obtain ⟨M, _, ⟨C⟩⟩ := decode h.1 (by omega) 0
  obtain ⟨t, rec, L⟩ := C.unwrap h.1 rfl h0
  have G := (L.opposite h0).forward L.toLengths ((C.model_iff rec L).mp hr)
  have L' := (L.reverse_layout h0).reflect h0
  obtain ⟨dual, _, A, a⟩ := encode L'
  refine ⟨dual, A.wrap L' h0 a, a.size, (A.cut_iff a L').mpr G.reflect, ?_⟩
  rw [hiddenCount, a.size, A.num_vertices, mirror_vertices, C.rank_eq]
  exact (L.opposite h0).caps.symm

theorem of_cut_model (h : diskEmbedded g) (hd : 3 ≤ g.terminals.length)
    (hr : cutRealizes g d) (ok : wellFormedTable g.terminals.length d) :
    ∃ coop, normalized coop ∧ coop.terminals.length = g.terminals.length ∧
      realizes coop d ∧ rank coop ≤ hiddenCount g := by
  have h0 : 0 < g.terminals.length := by omega
  obtain ⟨M, ⟨a, b, ia, ib, ne, ha, hb⟩, ⟨C⟩⟩ := decode h (by omega) g.terminals.length
  obtain ⟨t, rec, L⟩ := C.unwrap h rfl h0
  have R := (L.reverse_layout h0).shift
  have P := L.inverse_opposite h0
  have h' := P.inverse R.toLengths ((C.cut_iff rec L).mp hr) ok
  have F := R.reflect h0
  obtain ⟨N, v, s, H, he⟩ := add_tips a b ia ib ne univ F h'.reflect
    (fun i _ => ha i) (fun i _ => hb i) (by simp)
  obtain ⟨Q, u, U, hh⟩ := H.minimize
  obtain ⟨coop, hc, hd', ht, hk, _⟩ := U.compile hd
  refine ⟨coop, hc, ht, hd', ?_⟩
  rw [hk, hiddenCount, C.num_vertices, ← P.caps]
  exact hh.trans (he.trans (show genusRank (mirror L.splitMap) = genusRank L.splitMap
    from by simp [genusRank])).le

end
end CoopMinimumFaces
