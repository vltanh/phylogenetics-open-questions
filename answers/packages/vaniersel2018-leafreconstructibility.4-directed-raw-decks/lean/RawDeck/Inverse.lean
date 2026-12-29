module

public import RawDeck.Isomorphism

@[expose] public section

namespace RawDeck

theorem lift_suppressed {G H : Diagram} {e : Equiv.Perm ℕ} {x y : ℕ}
    (hG : Valid G) (hH : Valid H) (hl : G.labels = H.labels)
    (hx : x ∈ G.labels) (hy : y ∈ G.labels) (hxy : x ≠ y)
    (hgs : Siblings G x y) (hhs : Siblings H x y)
    (hsg : suppresses G x) (hsh : suppresses H x)
    (he : IsIso e (card G x) (card H x)) : Equivalent G H := by
  have hxH : x ∈ H.labels := hl ▸ hx
  have hyH : y ∈ H.labels := hl ▸ hy
  let p := G.leafParent x
  let r := H.leafParent x
  have hp : p ∈ G.vertices := hG.parent_mem x hx
  have hr : r ∈ H.vertices := hH.parent_mem x hxH
  have hpc : p ∉ (card G x).vertices := by simp [card,hsg,p]
  have hrc : r ∉ (card H x).vertices := by simp [card,hsh,r]
  obtain ⟨f,hfp,hagree,hverts⟩ :=
    extend_permutation e (card G x).vertices (card H x).vertices p r
      he.vertices hpc hrc
  have hverts' : ∀ v, v ∈ G.vertices ↔ f v ∈ H.vertices := by
    intro v
    simpa [card,hsg,hsh,p,r,Finset.insert_erase hp,Finset.insert_erase hr] using hverts v
  have hqC : predecessor G p ∈ (card G x).vertices := by
    have hm := predecessor_mem G hG hp hsg.1
    have hn := predecessor_ne G hG hp hsg.1
    simp [card,hsg,hm,hn,p]
  have hqy : e (predecessor G p) = predecessor H r := by
    have hyc : y ∈ (card G x).labels := by simp [card,hy,Ne.symm hxy]
    simpa [card,hsg,hsh,redirect,p,r,hgs.symm,hhs.symm] using he.leafParent y hyc
  have hfq : f (predecessor G p) = predecessor H r :=
    (hagree _ hqC).trans hqy
  have hshapeG := two_children_shape G hx hy hxy hgs hsg.2
  have hshapeH := two_children_shape H hxH hyH hxy hhs hsh.2
  refine ⟨f,⟨hverts',hl,?_,?_⟩⟩
  · intro v hv
    by_cases hvp : v = p
    · subst v
      rw [predecessor_parents G hsg.1,hfp,predecessor_parents H hsh.1]
      simpa [p, r] using hfq
    · have hvc : v ∈ (card G x).vertices := by simp [card,hsg,hv,hvp,p]
      have hfv : f v = e v := hagree v hvc
      have hevc : e v ∈ (card H x).vertices := (he.vertices v).mp hvc
      have heverase : e v ∈ H.vertices.erase r := by
        simpa [card,hsh,r] using hevc
      have hevH : e v ∈ H.vertices := (Finset.mem_erase.mp heverase).2
      have hevr : e v ≠ r := (Finset.mem_erase.mp heverase).1
      have hmaps : (G.parents v).map f = (G.parents v).map e := by
        apply map_congr_on
        intro u hu
        have hum := hG.internal_mem v hv u hu
        have hun : u ≠ p := by
          intro h
          subst u
          exact hshapeG.1 v hv hu
        apply hagree
        simp [card,hsg,hum,hun,p]
      rw [hmaps,hfv]
      have hc := he.parents v hvc
      rw [sibling_card_parents G hG hx hy hxy hgs hsg hv hvp,
        sibling_card_parents H hH hxH hyH hxy hhs hsh hevH hevr] at hc
      exact hc
  · intro z hz
    by_cases hzx : z = x
    · subst z; exact hfp
    · by_cases hzy : z = y
      · subst z
        simpa only [hgs.symm,hhs.symm] using hfp
      · have hzH : z ∈ H.labels := hl ▸ hz
        have hgp : G.leafParent z ≠ p := by
          intro hh
          exact ((hshapeG.2 z hz).mp hh).elim hzx hzy
        have hhr : H.leafParent z ≠ r := by
          intro hh
          exact ((hshapeH.2 z hzH).mp hh).elim hzx hzy
        have hgpc : G.leafParent z ∈ (card G x).vertices := by
          have hm := hG.parent_mem z hz
          simp [card,hsg,hm,hgp,p]
        rw [hagree _ hgpc]
        have hzc : z ∈ (card G x).labels := by simp [card,hz,hzx]
        simpa [card,hsg,hsh,redirect,hgp,hhr,p,r] using he.leafParent z hzc

theorem card_sink_only (G : Diagram) (hG : Valid G) {x v : ℕ}
    (hx : x ∈ G.labels) (hv : v ∈ (card G x).vertices)
    (hz : outdegree (card G x) v = 0) :
    ¬ suppresses G x ∧ v = G.leafParent x ∧ outdegree G (G.leafParent x) = 1 := by
  by_cases hs : suppresses G x
  · have hev : v ∈ G.vertices.erase (G.leafParent x) := by simpa [card,hs] using hv
    obtain ⟨hne,hmem⟩ := Finset.mem_erase.mp hev
    have hd := outdegree_suppress G hG hx hs hne
    have hp := hG.no_sink v hmem
    omega
  · have hmem : v ∈ G.vertices := by simpa [card,hs] using hv
    have hd := outdegree_nonsuppress G hx hs v
    have hp := hG.no_sink v hmem
    by_cases heq : G.leafParent x = v
    · simp only [ite_eq_left heq] at hd
      refine ⟨hs,heq.symm,?_⟩
      rw [heq]
      omega
    · simp only [ite_eq_right heq] at hd
      omega

theorem one_card_determines (G : Diagram) (hG : Valid G) {x : ℕ}
    (hx : x ∈ G.labels) (ho : outdegree G (G.leafParent x) = 1) :
    Determines G {x} := by
  intro H hH hcards
  have hl := hcards.1
  have hxH : x ∈ H.labels := hl ▸ hx
  obtain ⟨e,he⟩ := hcards.2 x (by simp)
  have hsg : ¬ suppresses G x := by
    intro hs
    have hh := hs.2
    omega
  have hpc : G.leafParent x ∈ (card G x).vertices := by
    simpa [card,hsg] using hG.parent_mem x hx
  have hzc : outdegree (card G x) (G.leafParent x) = 0 := by
    have hh : outdegree (card G x) (G.leafParent x) + 1 =
        outdegree G (G.leafParent x) := by
      simpa using outdegree_nonsuppress G hx hsg (G.leafParent x)
    omega
  have hzH : outdegree (card H x) (e (G.leafParent x)) = 0 :=
    (he.outdegree _).symm.trans hzc
  obtain ⟨hsh,hmap,_⟩ := card_sink_only H hH hxH ((he.vertices _).mp hpc) hzH
  exact ⟨e,lift_retained hG hH hl hsg hsh he hmap⟩

end RawDeck
