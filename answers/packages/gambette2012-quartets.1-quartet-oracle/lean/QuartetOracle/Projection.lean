module

public import QuartetOracle.ProjectionDefs
public import QuartetOracle.Saturation

@[expose] public section

namespace QuartetOracle

variable {V A : Type} [DecidableEq V] [Fintype V] {G : Marked V}

theorem minimal_cut (P : Projection G A) (minimal : irreducible P) :
    protectedCuts G := by
  intro S hs large size
  obtain ⟨U, hU, conn, side⟩ := P.cut S hs large size
  by_contra noMark
  apply minimal U hU conn
  intro i
  obtain ⟨x, y, e, h⟩ := G.visible i
  have t := P.incident x y i e h
  by_cases hx : x ∈ S
  · have hy : y ∉ S := fun hy => noMark ⟨x, hx, y, hy, e, i, h⟩
    exact ⟨P.host y, side y hy, t.2⟩
  exact ⟨P.host x, side x hx, t.1⟩

theorem fan_atom (P : Projection G A) (v : V) (h : commonVertex G v) :
    ∀ i, P.trace i (P.host v) := by
  intro i
  obtain ⟨x, y, e, hstep⟩ := G.visible i
  have t := P.incident x y i e hstep
  rcases h x y i e hstep with rfl | rfl
  · exact t.1
  · exact t.2

theorem minimal_pockets (P : Projection G A) (minimal : irreducible P)
    (conn : threeConnected G) (none : ¬∃ a ∈ P.body, ∀ i, P.trace i a) :
    thinPockets G := by
  apply small_pockets G conn
  apply no_fan_guard G (minimal_cut P minimal)
  rintro ⟨v, hv⟩
  exact none ⟨P.host v, P.belongs v, fan_atom P v hv⟩

theorem atom_pockets (conn : threeConnected G)
    (atom : ∀ S : Finset V, 2 ≤ S.card → 2 ≤ (Finset.univ \ S).card →
      (shoreEdges G S).card ≠ 3) (noFan : ¬∃ v, commonVertex G v) :
    thinPockets G := by
  apply small_pockets G conn
  exact no_fan_guard G (fun S h k e => False.elim (atom S h k e)) noFan

omit [Fintype V] in
theorem small_filler (thin : thinPockets G) (E : Graph (Sum V (Fin 4)))
    (ext : extension G E) (S : Finset V) (T : Finset (Sum V (Fin 4)))
    (bag : exposed E S T) (size : T.card ≤ 3) : S.card ≤ 1 := by
  apply thin
  refine le_trans (Finset.card_le_card ?_) size
  intro z hz
  obtain ⟨hn, ho⟩ := Finset.mem_sdiff.mp hz
  obtain ⟨x, hx, step⟩ := Finset.mem_biUnion.mp hn
  obtain ⟨y, e, rfl⟩ := Finset.mem_image.mp step
  rcases bag x hx _ (ext x y e) with h | ⟨u, hu, he⟩
  · exact h
  · exact (ho (Finset.mem_image.mpr ⟨u, hu, he.symm⟩)).elim

end QuartetOracle
