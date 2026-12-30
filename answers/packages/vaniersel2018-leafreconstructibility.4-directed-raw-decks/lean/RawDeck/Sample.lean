module

public import RawDeck.Main

@[expose] public section

namespace RawDeck

private theorem spare (D : Finset ℕ) (x : ℕ) :
    D.card ≤ (D.erase x).card + 1 := by
  by_cases hx : x ∈ D
  · rw [Finset.card_erase_of_mem hx]
    omega
  · rw [Finset.erase_eq_of_notMem hx]
    omega

theorem sampled_witnesses (G : Diagram) (hG : Valid G) (D : Finset ℕ)
    (sub : D ⊆ G.labels) (size : 4 ≤ D.card) :
    (∃ x ∈ G.labels, ∃ v ∈ (card G x).vertices, outdegree (card G x) v = 0 ∧
      Determines G {x}) ∨
    ∃ x ∈ G.labels, ∃ y ∈ G.labels, ∃ z ∈ D, ∃ w ∈ D,
      x ≠ y ∧ x ≠ z ∧ x ≠ w ∧ y ≠ z ∧ y ≠ w ∧ z ≠ w ∧
      Siblings (card G z) x y ∧ Siblings (card G w) x y ∧ Determines G {x,z,w} := by
  have hn := Finset.card_le_card sub
  rcases terminal_alternative G hG (Finset.card_pos.mp (by omega)) with
    ⟨x,hx,ho⟩ | ⟨x,hx,y,hy,hxy,hgs⟩
  · have hs : ¬ suppresses G x := by
      intro h
      exact (by omega : outdegree G (G.leafParent x) ≠ 2) h.2
    have hm := hG.parent_mem x hx
    refine Or.inl ⟨x,hx,G.leafParent x,by simp [card,hs,hm],?_,
      one_card_determines G hG hx ho⟩
    have h := outdegree_nonsuppress G hx hs (G.leafParent x)
    simp [ho] at h
    exact h
  · have h1 := spare D x
    have h2 := spare (D.erase x) y
    let E := (D.erase x).erase y
    have he : 2 ≤ E.card := by dsimp [E]; omega
    obtain ⟨z,hz⟩ := Finset.card_pos.mp (show 0 < E.card by omega)
    have h3 := spare E z
    obtain ⟨w,hw⟩ := Finset.card_pos.mp (show 0 < (E.erase z).card by omega)
    simp only [E,Finset.mem_erase] at hz hw
    obtain ⟨hzy,hzx,hz⟩ := hz
    obtain ⟨hwz,hwy,hwx,hw⟩ := hw
    exact Or.inr ⟨x,hx,y,hy,z,hz,w,hw,hxy,hzx.symm,hwx.symm,hzy.symm,hwy.symm,hwz.symm,
      siblings_survive G hx hy (sub hz) hxy hzx.symm hzy.symm hgs,
      siblings_survive G hx hy (sub hw) hxy hwx.symm hwy.symm hgs,
      sibling_three_cards G hG hx hy (sub hz) (sub hw)
        hxy hzx.symm hwx.symm hzy.symm hwy.symm hwz.symm hgs⟩

end RawDeck
