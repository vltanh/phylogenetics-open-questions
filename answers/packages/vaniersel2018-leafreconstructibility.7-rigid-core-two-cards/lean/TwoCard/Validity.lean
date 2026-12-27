import TwoCard.Classification

namespace TwoCard

theorem insertion_supported {C : Graph} {a b p x : ℕ}
    (hc : Supported C) (g : EdgeInsertion C a b p x) :
    Supported (insertEdge C a b p x) := by
  intro u v hv
  rcases hv with hu | hv
  · have huC : u ∉ C.vertices := fun h => hu (Finset.mem_union_left _ h)
    have hup : u ≠ p := fun h => hu (by simp [insertEdge, h])
    have hux : u ≠ x := fun h => hu (by simp [insertEdge, h])
    have hua : u ≠ a := fun h => huC (h.symm ▸ g.a_mem)
    have hub : u ≠ b := fun h => huC (h.symm ▸ g.b_mem)
    simp [insertEdge, hc u v (Or.inl huC), edge, delta, hup, hux, hua, hub]
  · have hvC : v ∉ C.vertices := fun h => hv (Finset.mem_union_left _ h)
    have hvp : v ≠ p := fun h => hv (by simp [insertEdge, h])
    have hvx : v ≠ x := fun h => hv (by simp [insertEdge, h])
    have hva : v ≠ a := fun h => hvC (h.symm ▸ g.a_mem)
    have hvb : v ≠ b := fun h => hvC (h.symm ▸ g.b_mem)
    simp [insertEdge, hc u v (Or.inr hvC), edge, delta, hvp, hvx, hva, hvb]

theorem insertion_simple {C : Graph} {a b p x : ℕ}
    (hc : Simple C) (g : EdgeInsertion C a b p x) :
    Simple (insertEdge C a b p x) := by
  have hpa : p ≠ a := fun h => g.p_fresh (h.symm ▸ g.a_mem)
  have hpb : p ≠ b := fun h => g.p_fresh (h.symm ▸ g.b_mem)
  have hxa : x ≠ a := fun h => g.x_fresh (h.symm ▸ g.a_mem)
  have hxb : x ≠ b := fun h => g.x_fresh (h.symm ▸ g.b_mem)
  have hn := inserted_neighbourhoods hc.1 g
  have hs := insertion_symmetric hc.2.1 a b p x
  refine ⟨insertion_supported hc.1 g, hs, ?_, ?_⟩
  · intro u v
    by_cases hux : u = x
    · subst u
      rw [hn.1.2.2.2]
      by_cases h : v = p <;> simp [delta, h]
    · by_cases hup : u = p
      · subst u
        rw [hn.2.2.2]
        by_cases hvx : v = x <;> by_cases hva : v = a <;> by_cases hvb : v = b <;>
          simp_all [delta, g.ends_ne]; exact g.ends_ne rfl
      · by_cases hvx : v = x
        · subst v
          rw [hs, hn.1.2.2.2]
          simp [delta, hup]
        · by_cases hvp : v = p
          · subst v
            rw [hs, hn.2.2.2]
            by_cases hua : u = a <;> by_cases hub : u = b <;>
              simp_all [delta, g.ends_ne]; exact g.ends_ne rfl
          · have hz : (insertEdge C a b p x).arc u v = C.arc u v - edge a b u v := by
              simp [insertEdge, edge, delta, hup, hvp]
            rw [hz]
            by_cases hua : u = a <;> by_cases hub : u = b <;>
              by_cases hva : v = a <;> by_cases hvb : v = b
            all_goals
              simp_all [edge, delta, g.ends_ne, hc.2.1 b a, g.edge_present,
                hc.2.2.1, hc.2.2.2] <;> exact g.ends_ne rfl
  · intro u
    by_cases hua : u = a <;> by_cases hub : u = b <;>
      by_cases hup : u = p <;> by_cases hux : u = x <;>
      simp_all [insertEdge, edge, delta, hc.2.2.2, g.ends_ne, g.px_ne] <;>
        first | exact g.ends_ne rfl | exact g.px_ne rfl

theorem insertion_core_edge {C : Graph} {c d q y a b p x : ℕ}
    (_g : EdgeInsertion C c d q y)
    (h : EdgeInsertion (insertEdge C c d q y) a b p x)
    (ha : a ∈ C.vertices) (hb : b ∈ C.vertices) (he : C.arc a b = 1) :
    EdgeInsertion C a b p x where
  a_mem := ha
  b_mem := hb
  edge_present := he
  ends_ne := h.ends_ne
  p_fresh := fun hp => h.p_fresh (Finset.mem_union_left _ hp)
  x_fresh := fun hx => h.x_fresh (Finset.mem_union_left _ hx)
  px_ne := h.px_ne

theorem fresh_pair_of_nested {C : Graph} {c d q y a b p x : ℕ}
    (_g : EdgeInsertion C c d q y)
    (h : EdgeInsertion (insertEdge C c d q y) a b p x) :
    p ∉ C.vertices ∧ x ∉ C.vertices ∧
      p ≠ q ∧ p ≠ y ∧ x ≠ q ∧ x ≠ y := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun hp => h.p_fresh (Finset.mem_union_left _ hp)
  · exact fun hx => h.x_fresh (Finset.mem_union_left _ hx)
  · intro he; exact h.p_fresh (by simp [insertEdge, he])
  · intro he; exact h.p_fresh (by simp [insertEdge, he])
  · intro he; exact h.x_fresh (by simp [insertEdge, he])
  · intro he; exact h.x_fresh (by simp [insertEdge, he])

end TwoCard
