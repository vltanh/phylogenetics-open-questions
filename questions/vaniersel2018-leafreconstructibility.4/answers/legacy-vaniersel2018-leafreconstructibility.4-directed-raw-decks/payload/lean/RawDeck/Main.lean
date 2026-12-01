import RawDeck.Inverse

namespace RawDeck

theorem witness_transport {G H : Diagram} (hG : Valid G) (hH : Valid H)
    {e : Equiv.Perm ℕ} {x y z : ℕ} (hl : G.labels = H.labels)
    (hx : x ∈ G.labels) (hy : y ∈ G.labels) (hz : z ∈ G.labels)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hgs : Siblings G x y) (hhs : Siblings H x y)
    (he : IsIso e (card G z) (card H z)) :
    indegree (card G z) (G.leafParent x) =
      indegree (card H z) (H.leafParent x) ∧
    outdegree (card G z) (G.leafParent x) =
      outdegree (card H z) (H.leafParent x) := by
  have hg := sibling_parent_unchanged G hx hy hz hxy hxz hyz hgs
  have hh := sibling_parent_unchanged H (hl ▸ hx) (hl ▸ hy) (hl ▸ hz) hxy hxz hyz hhs
  have hxc : x ∈ (card G z).labels := by simp [card,hx,hxz]
  have hmap : e (G.leafParent x) = H.leafParent x := by
    rw [← hg.1,← hh.1]
    exact he.leafParent x hxc
  have hpc : G.leafParent x ∈ (card G z).vertices := by
    have hp := hG.parent_mem x hx
    by_cases hs : suppresses G z
    · simp [card,hs,hp,Ne.symm (hg.2.2 hs)]
    · simp [card,hs,hp]
  exact ⟨by simpa [hmap] using he.indegree hpc,
    by simpa [hmap] using he.outdegree (G.leafParent x)⟩

theorem sibling_three_cards (G : Diagram) (hG : Valid G) {x y z w : ℕ}
    (hx : x ∈ G.labels) (hy : y ∈ G.labels)
    (hz : z ∈ G.labels) (hw : w ∈ G.labels)
    (hxy : x ≠ y) (hxz : x ≠ z) (hxw : x ≠ w)
    (hyz : y ≠ z) (hyw : y ≠ w) (hzw : z ≠ w)
    (hgs : Siblings G x y) : Determines G {x,z,w} := by
  intro H hH hcards
  have hl := hcards.1
  obtain ⟨ex,hex⟩ := hcards.2 x (by simp)
  obtain ⟨ez,hez⟩ := hcards.2 z (by simp)
  obtain ⟨ew,hew⟩ := hcards.2 w (by simp)
  have hcG := siblings_survive G hx hy hz hxy hxz hyz hgs
  have hdG := siblings_survive G hx hy hw hxy hxw hyw hgs
  have hcH : Siblings (card H z) x y :=
    (hez.siblings (by simp [card,hx,hxz]) (by simp [card,hy,hyz])).mp hcG
  have hdH : Siblings (card H w) x y :=
    (hew.siblings (by simp [card,hx,hxw]) (by simp [card,hy,hyw])).mp hdG
  have hhs : Siblings H x y := two_cards_recognize H hH
    (hl ▸ hx) (hl ▸ hy) (hl ▸ hz) (hl ▸ hw) hxz hxw hyz hyw hzw hcH hdH
  have hdz := witness_transport hG hH hl hx hy hz hxy hxz hyz hgs hhs hez
  have hdw := witness_transport hG hH hl hx hy hw hxy hxw hyw hgs hhs hew
  have hsup : suppresses G x ↔ suppresses H x := by
    rw [detect_suppression G hG hx hy hz hw hxy hxz hxw hyz hyw hzw hgs,
      detect_suppression H hH (hl ▸ hx) (hl ▸ hy) (hl ▸ hz) (hl ▸ hw)
        hxy hxz hxw hyz hyw hzw hhs]
    rw [hdz.1,hdz.2,hdw.2]
  by_cases hsg : suppresses G x
  · exact lift_suppressed hG hH hl hx hy hxy hgs hhs hsg (hsup.mp hsg) hex
  · have hsh : ¬ suppresses H x := fun h => hsg (hsup.mpr h)
    have hyc : y ∈ (card G x).labels := by simp [card,hy,Ne.symm hxy]
    have hmap : ex (G.leafParent x) = H.leafParent x := by
      simpa [card,hsg,hsh,hgs.symm,hhs.symm] using hex.leafParent y hyc
    exact ⟨ex,lift_retained hG hH hl hsg hsh hex hmap⟩

theorem two_outsiders (L : Finset ℕ) {x y : ℕ} (hn : 4 ≤ L.card)
    (hx : x ∈ L) (hy : y ∈ L) (hxy : x ≠ y) :
    ∃ z ∈ L, ∃ w ∈ L,
      x ≠ z ∧ x ≠ w ∧ y ≠ z ∧ y ≠ w ∧ z ≠ w := by
  let D := (L.erase x).erase y
  have hye : y ∈ L.erase x := by simp [hy,Ne.symm hxy]
  have hc : 2 ≤ D.card := by
    dsimp [D]
    rw [Finset.card_erase_of_mem hye,Finset.card_erase_of_mem hx]
    omega
  obtain ⟨z,hz⟩ := Finset.card_pos.mp (show 0 < D.card by omega)
  have hwpos : 0 < (D.erase z).card := by
    rw [Finset.card_erase_of_mem hz]
    omega
  obtain ⟨w,hw⟩ := Finset.card_pos.mp hwpos
  have hzw : z ≠ w := Ne.symm (Finset.mem_erase.mp hw).1
  have hwD := (Finset.mem_erase.mp hw).2
  have hzD : z ≠ y ∧ z ≠ x ∧ z ∈ L := by simpa [D] using hz
  have hwD' : w ≠ y ∧ w ≠ x ∧ w ∈ L := by simpa [D] using hwD
  exact ⟨z,hzD.2.2,w,hwD'.2.2,Ne.symm hzD.2.1,Ne.symm hwD'.2.1,
    Ne.symm hzD.1,Ne.symm hwD'.1,hzw⟩

/-- Main theorem, directly from finite graph validity and actual raw cards. -/
theorem three_card_reconstruction (G : Diagram) (hG : Valid G) (hn : 4 ≤ G.labels.card) :
    ∃ D : Finset ℕ, D ⊆ G.labels ∧ D.card ≤ 3 ∧ Determines G D := by
  have hnon : G.labels.Nonempty := Finset.card_pos.mp (by omega)
  rcases terminal_alternative G hG hnon with ⟨x,hx,ho⟩ | ⟨x,hx,y,hy,hxy,hgs⟩
  · refine ⟨{x},?_,by simp,one_card_determines G hG hx ho⟩
    intro z hz
    have he : z = x := Finset.mem_singleton.mp hz
    simpa [he] using hx
  · obtain ⟨z,hz,w,hw,hxz,hxw,hyz,hyw,hzw⟩ :=
      two_outsiders G.labels hn hx hy hxy
    refine ⟨{x,z,w},?_,by simp [hxz,hxw,hzw],
      sibling_three_cards G hG hx hy hz hw hxy hxz hxw hyz hyw hzw hgs⟩
    intro a ha
    simp only [Finset.mem_insert,Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl <;> assumption

theorem full_deck_reconstruction (G H : Diagram) (hG : Valid G) (hH : Valid H)
    (hn : 4 ≤ G.labels.card) (hdeck : SameCards G H G.labels) : Equivalent G H := by
  obtain ⟨D,hD,_,hrec⟩ := three_card_reconstruction G hG hn
  apply hrec H hH
  exact ⟨hdeck.1,fun x hx => hdeck.2 x (hD hx)⟩

end RawDeck

