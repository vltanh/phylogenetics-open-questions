import TwoCard.Validity

namespace TwoCard

/-- Explicit second-card factorization. Every field is geometric data or
a literal graph equation; `second_factorization` constructs all of it. -/
structure SecondFactor (C K : Graph) (c d a b x y : ℕ) where
  left : ℕ
  right : ℕ
  parent : ℕ
  base : EdgeInsertion C left right parent x
  outerLeft : ℕ
  outerRight : ℕ
  outerParent : ℕ
  outer : EdgeInsertion (insertEdge C left right parent x)
    outerLeft outerRight outerParent y
  equation : K = insertEdge (insertEdge C left right parent x)
    outerLeft outerRight outerParent y
  mark_cases :
    (({left, right} : Finset ℕ) = {a, b} ∧ ({a, b} : Finset ℕ) ≠ {c, d}) ∨
      ({left, right} : Finset ℕ) = {c, d}

theorem nested_base_chart {C : Graph} {c d q y a b p x : ℕ}
    (g : EdgeInsertion C c d q y)
    (h : EdgeInsertion (insertEdge C c d q y) a b p x) :
    EdgeInsertion C c d p x := by
  have hf := fresh_pair_of_nested g h
  exact ⟨g.a_mem, g.b_mem, g.edge_present, g.ends_ne, hf.1, hf.2.1, h.px_ne⟩

theorem nested_outer_fresh {C : Graph} {c d q y a b p x e f : ℕ}
    (g : EdgeInsertion C c d q y)
    (h : EdgeInsertion (insertEdge C c d q y) a b p x) :
    q ∉ (insertEdge C e f p x).vertices ∧ y ∉ (insertEdge C e f p x).vertices := by
  rcases fresh_pair_of_nested g h with ⟨hp, hx, hpq, hpy, hxq, hxy⟩
  simp [insertEdge, g.p_fresh, g.x_fresh, hpq.symm, hpy.symm, hxq.symm, hxy.symm]

/-- Every possible first insertion is classified, and its other card is
constructed by an explicit alternate insertion equation. -/
theorem second_factorization {C : Graph} {c d q y a b p x : ℕ}
    (hc : Simple C) (g : EdgeInsertion C c d q y)
    (h : EdgeInsertion (insertEdge C c d q y) a b p x) :
    Nonempty (SecondFactor C (insertEdge (insertEdge C c d q y) a b p x)
      c d a b x y) := by
  rcases fresh_pair_of_nested g h with ⟨hpC, hxC, hpq, hpy, hxq, hxy⟩
  have gb := nested_base_chart g h
  have hcp : c ≠ p := fun he => hpC (he ▸ g.a_mem)
  have hdp : d ≠ p := fun he => hpC (he ▸ g.b_mem)
  have hcx : c ≠ x := fun he => hxC (he ▸ g.a_mem)
  have hdx : d ≠ x := fun he => hxC (he ▸ g.b_mem)
  have hcq : c ≠ q := fun he => g.p_fresh (he ▸ g.a_mem)
  have hdq : d ≠ q := fun he => g.p_fresh (he ▸ g.b_mem)
  rcases insertion_edge_cases hc g h with hold | hleft | hright | hpend
  · rcases hold with ⟨haC, hbC, heC, hne⟩
    let ga := insertion_core_edge g h haC hbC heC
    have hacq : a ≠ q := fun he => g.p_fresh (he ▸ haC)
    have hbcq : b ≠ q := fun he => g.p_fresh (he ▸ hbC)
    have hacy : a ≠ y := fun he => g.x_fresh (he ▸ haC)
    have hbcy : b ≠ y := fun he => g.x_fresh (he ▸ hbC)
    have heB : (insertEdge C a b p x).arc c d = 1 := by
      have ho := edge_off_pair g.ends_ne h.ends_ne (Ne.symm hne)
      simp only [insertEdge, g.edge_present, ho]
      simp [edge, delta, hcp, hdp]
    have go : EdgeInsertion (insertEdge C a b p x) c d q y :=
      ⟨Finset.mem_union_left _ g.a_mem, Finset.mem_union_left _ g.b_mem,
        heB, g.ends_ne, (nested_outer_fresh g h).1, (nested_outer_fresh g h).2,
        g.px_ne⟩
    exact ⟨⟨a, b, p, ga, c, d, q, go,
      independent_insertions_commute C a b c d p q x y, Or.inl ⟨rfl, hne⟩⟩⟩
  · have heB : (insertEdge C c d p x).arc p d = 1 := by
      rw [(inserted_neighbourhoods hc.1 gb).2.2.2]
      simp [delta, hdx, g.ends_ne, eq_comm]
    have go : EdgeInsertion (insertEdge C c d p x) p d q y :=
      ⟨by simp [insertEdge], Finset.mem_union_left _ g.b_mem, heB, Ne.symm hdp,
        (nested_outer_fresh g h).1, (nested_outer_fresh g h).2, g.px_ne⟩
    refine ⟨⟨c, d, p, gb, p, d, q, go, ?_, Or.inr rfl⟩⟩
    rw [insertEdge_of_pair_eq (insertEdge C c d q y) h.ends_ne (Ne.symm hcq) hleft]
    exact half_left_switch C c d p q x y
  · have heB : (insertEdge C c d p x).arc c p = 1 := by
      rw [insertion_symmetric hc.2.1 c d p x c p,
        (inserted_neighbourhoods hc.1 gb).2.2.2]
      simp [delta, hcx, g.ends_ne]
    have go : EdgeInsertion (insertEdge C c d p x) c p q y :=
      ⟨Finset.mem_union_left _ g.a_mem, by simp [insertEdge], heB, hcp,
        (nested_outer_fresh g h).1, (nested_outer_fresh g h).2, g.px_ne⟩
    refine ⟨⟨c, d, p, gb, c, p, q, go, ?_, Or.inr rfl⟩⟩
    rw [insertEdge_of_pair_eq (insertEdge C c d q y) h.ends_ne (Ne.symm hdq) hright]
    exact half_right_switch C c d p q x y
  · have gq : EdgeInsertion C c d q x :=
      ⟨g.a_mem, g.b_mem, g.edge_present, g.ends_ne, g.p_fresh, hxC, Ne.symm hxq⟩
    have heB : (insertEdge C c d q x).arc q x = 1 := by
      rw [insertion_symmetric hc.2.1 c d q x q x,
        (inserted_neighbourhoods hc.1 gq).1.2.2.2]
      simp [delta]
    have hpf : p ∉ (insertEdge C c d q x).vertices := by
      simp [insertEdge, hpC, hpq, h.px_ne]
    have hyf : y ∉ (insertEdge C c d q x).vertices := by
      simp [insertEdge, g.x_fresh, g.px_ne.symm, hxy.symm]
    have go : EdgeInsertion (insertEdge C c d q x) q x p y :=
      ⟨by simp [insertEdge], by simp [insertEdge], heB, Ne.symm hxq, hpf, hyf, hpy⟩
    refine ⟨⟨c, d, q, gq, q, x, p, go, ?_, Or.inr rfl⟩⟩
    rw [insertEdge_of_pair_eq (insertEdge C c d q y) h.ends_ne g.px_ne hpend]
    exact pendant_switch C c d p q x y

end TwoCard
