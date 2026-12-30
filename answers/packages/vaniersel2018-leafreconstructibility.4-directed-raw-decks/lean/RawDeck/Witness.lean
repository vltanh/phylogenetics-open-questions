module

public import RawDeck.Counts

@[expose] public section

namespace RawDeck

theorem sibling_parent_unchanged (G : Diagram) {x y z : ℕ}
    (hx : x ∈ G.labels) (hy : y ∈ G.labels) (hz : z ∈ G.labels)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (hsib : Siblings G x y) :
    (card G z).leafParent x = G.leafParent x ∧
      (card G z).leafParent y = G.leafParent y ∧
      (suppresses G z → G.leafParent z ≠ G.leafParent x) := by
  have hn : suppresses G z → G.leafParent z ≠ G.leafParent x := by
    intro hs he
    have hb := three_children G hx hy hz hxy hxz hyz rfl hsib.symm he
    have ho := hs.2
    rw [he] at ho
    omega
  refine ⟨?_, ?_, hn⟩
  · by_cases hs : suppresses G z
    · simp [card, hs, redirect, Ne.symm (hn hs)]
    · simp [card, hs]
  · by_cases hs : suppresses G z
    · have hn' : G.leafParent y ≠ G.leafParent z := by
        intro he
        exact hn hs (he.symm.trans hsib.symm)
      simp [card, hs, redirect, hn']
    · simp [card, hs]

theorem siblings_survive (G : Diagram) {x y z : ℕ}
    (hx : x ∈ G.labels) (hy : y ∈ G.labels) (hz : z ∈ G.labels)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (hsib : Siblings G x y) :
    Siblings (card G z) x y := by
  obtain ⟨h1,h2,_⟩ := sibling_parent_unchanged G hx hy hz hxy hxz hyz hsib
  exact h1.trans (hsib.trans h2.symm)

theorem false_sibling_shape (G : Diagram) {x y z : ℕ}
    (hfalse : ¬ Siblings G x y) (hcard : Siblings (card G z) x y) :
    (suppresses G z ∧ G.leafParent z = G.leafParent x ∧
      predecessor G (G.leafParent z) = G.leafParent y) ∨
    (suppresses G z ∧ G.leafParent z = G.leafParent y ∧
      predecessor G (G.leafParent z) = G.leafParent x) := by
  by_cases hs : suppresses G z
  · by_cases hxp : G.leafParent x = G.leafParent z
    · by_cases hyp : G.leafParent y = G.leafParent z
      · exact False.elim (hfalse (hxp.trans hyp.symm))
      · left
        refine ⟨hs,hxp.symm,?_⟩
        simpa [Siblings, card, hs, redirect, hxp, hyp] using hcard
    · by_cases hyp : G.leafParent y = G.leafParent z
      · right
        refine ⟨hs,hyp.symm,?_⟩
        symm
        simpa [Siblings, card, hs, redirect, hxp, hyp] using hcard
      · exact False.elim (hfalse (by
          simpa [Siblings, card, hs, redirect, hxp, hyp] using hcard))
  · exact False.elim (hfalse (by simpa [Siblings, card, hs] using hcard))

theorem false_sibling_unique (G : Diagram) (hG : Valid G) {x y z w : ℕ}
    (hx : x ∈ G.labels) (hy : y ∈ G.labels)
    (hz : z ∈ G.labels) (hw : w ∈ G.labels)
    (hxz : x ≠ z) (hxw : x ≠ w) (hyz : y ≠ z) (hyw : y ≠ w)
    (hfalse : ¬ Siblings G x y)
    (hc : Siblings (card G z) x y) (hd : Siblings (card G w) x y) : z = w := by
  by_contra hzw
  obtain ⟨height, ht⟩ := hG.acyclic
  have lower : ∀ t ∈ G.labels, suppresses G t →
      height (predecessor G (G.leafParent t)) < height (G.leafParent t) := by
    intro t htl hs
    apply ht _ (hG.parent_mem t htl)
    simp [predecessor_parents G hs.1]
  rcases false_sibling_shape G hfalse hc with ⟨hsz,hpz,hqz⟩ | ⟨hsz,hpz,hqz⟩ <;>
    rcases false_sibling_shape G hfalse hd with ⟨hsw,hpw,hqw⟩ | ⟨hsw,hpw,hqw⟩
  · have hb := three_children G hx hz hw hxz hxw hzw rfl hpz hpw
    have ho := hsz.2
    rw [hpz] at ho
    omega
  · have hzlt := lower z hz hsz
    have hwlt := lower w hw hsw
    rw [hqz,hpz] at hzlt
    rw [hqw,hpw] at hwlt
    omega
  · have hzlt := lower z hz hsz
    have hwlt := lower w hw hsw
    rw [hqz,hpz] at hzlt
    rw [hqw,hpw] at hwlt
    omega
  · have hb := three_children G hy hz hw hyz hyw hzw rfl hpz hpw
    have ho := hsz.2
    rw [hpz] at ho
    omega

theorem two_cards_recognize (G : Diagram) (hG : Valid G) {x y z w : ℕ}
    (hx : x ∈ G.labels) (hy : y ∈ G.labels)
    (hz : z ∈ G.labels) (hw : w ∈ G.labels)
    (hxz : x ≠ z) (hxw : x ≠ w) (hyz : y ≠ z) (hyw : y ≠ w) (hzw : z ≠ w)
    (hc : Siblings (card G z) x y) (hd : Siblings (card G w) x y) :
    Siblings G x y := by
  by_contra hn
  exact hzw (false_sibling_unique G hG hx hy hz hw hxz hxw hyz hyw hn hc hd)

theorem witness_degrees (G : Diagram) (hG : Valid G) {x y z : ℕ}
    (hx : x ∈ G.labels) (hy : y ∈ G.labels) (hz : z ∈ G.labels)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (hsib : Siblings G x y) :
    indegree (card G z) (G.leafParent x) = indegree G (G.leafParent x) ∧
    outdegree (card G z) (G.leafParent x) +
      (if G.leafParent z = G.leafParent x then 1 else 0) =
        outdegree G (G.leafParent x) := by
  have hp := hG.parent_mem x hx
  have hn := (sibling_parent_unchanged G hx hy hz hxy hxz hyz hsib).2.2
  have hpc : G.leafParent x ∈ (card G z).vertices := by
    by_cases hs : suppresses G z
    · simp [card, hs, hp, Ne.symm (hn hs)]
    · simp [card, hs, hp]
  refine ⟨indegree_card G hpc,?_⟩
  by_cases hs : suppresses G z
  · simpa [hn hs] using outdegree_suppress G hG hz hs (Ne.symm (hn hs))
  · exact outdegree_nonsuppress G hz hs _

theorem detect_suppression (G : Diagram) (hG : Valid G) {x y z w : ℕ}
    (hx : x ∈ G.labels) (hy : y ∈ G.labels)
    (hz : z ∈ G.labels) (hw : w ∈ G.labels)
    (hxy : x ≠ y) (hxz : x ≠ z) (hxw : x ≠ w)
    (hyz : y ≠ z) (hyw : y ≠ w) (hzw : z ≠ w) (hsib : Siblings G x y) :
    suppresses G x ↔
      indegree (card G z) (G.leafParent x) = 1 ∧
      outdegree (card G z) (G.leafParent x) = 2 ∧
      outdegree (card G w) (G.leafParent x) = 2 := by
  obtain ⟨hi,hzout⟩ := witness_degrees G hG hx hy hz hxy hxz hyz hsib
  obtain ⟨_,hwout⟩ := witness_degrees G hG hx hy hw hxy hxw hyw hsib
  constructor
  · intro hs
    have hzp : G.leafParent z ≠ G.leafParent x := by
      intro he
      have hb := three_children G hx hy hz hxy hxz hyz rfl hsib.symm he
      have ho := hs.2
      omega
    have hwp : G.leafParent w ≠ G.leafParent x := by
      intro he
      have hb := three_children G hx hy hw hxy hxw hyw rfl hsib.symm he
      have ho := hs.2
      omega
    simp only [ite_eq_right hzp, Nat.add_zero] at hzout
    simp only [ite_eq_right hwp, Nat.add_zero] at hwout
    exact ⟨hi.trans hs.1,hzout.trans hs.2,hwout.trans hs.2⟩
  · rintro ⟨hin,hzo,hwo⟩
    refine ⟨hi.symm.trans hin,?_⟩
    by_cases hzp : G.leafParent z = G.leafParent x
    · by_cases hwp : G.leafParent w = G.leafParent x
      · have hb := four_children G hx hy hz hw hxy hxz hxw hyz hyw hzw
          rfl hsib.symm hzp hwp
        simp only [ite_eq_left hzp] at hzout
        omega
      · simp only [ite_eq_right hwp, Nat.add_zero] at hwout
        exact hwout.symm.trans hwo
    · simp only [ite_eq_right hzp, Nat.add_zero] at hzout
      exact hzout.symm.trans hzo

theorem finite_maximum (s : Finset ℕ) (f : ℕ → ℕ) (hn : s.Nonempty) :
    ∃ p ∈ s, ∀ v ∈ s, f v ≤ f p := by
  induction s using Finset.induction_on with
  | empty => simp at hn
  | @insert a s ha ih =>
    by_cases hs : s.Nonempty
    · obtain ⟨p,hp,hmax⟩ := ih hs
      by_cases hc : f a ≤ f p
      · refine ⟨p,Finset.mem_insert_of_mem hp,?_⟩
        intro v hv
        rcases Finset.mem_insert.mp hv with rfl | hv
        · exact hc
        · exact hmax v hv
      · refine ⟨a,Finset.mem_insert_self _ _,?_⟩
        intro v hv
        rcases Finset.mem_insert.mp hv with rfl | hv
        · exact le_rfl
        · exact le_trans (hmax v hv) (by omega)
    · have he : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
      subst s
      exact ⟨a,by simp,by simp⟩

theorem terminal_alternative (G : Diagram) (hG : Valid G) (hn : G.labels.Nonempty) :
    (∃ x ∈ G.labels, outdegree G (G.leafParent x) = 1) ∨
      ∃ x ∈ G.labels, ∃ y ∈ G.labels, x ≠ y ∧ Siblings G x y := by
  obtain ⟨a,ha⟩ := hn
  obtain ⟨height,ht⟩ := hG.acyclic
  obtain ⟨p,hp,hmax⟩ := finite_maximum G.vertices height
    ⟨G.leafParent a,hG.parent_mem a ha⟩
  have hnone : ∀ v ∈ G.vertices, p ∉ G.parents v := by
    intro v hv hpin
    have hl := ht v hv p hpin
    have hr := hmax v hv
    omega
  have hz : (coreParents G).count p = 0 := by
    rw [coreParents,count_sum]
    apply Finset.sum_eq_zero
    intro v hv
    exact Multiset.count_eq_zero.mpr (hnone v hv)
  have he : outdegree G p = (children G p).card := by
    simp [outdegree,allParents,hz,leaf_count]
  have hc : 0 < (children G p).card := by
    have hpos := hG.no_sink p hp
    omega
  obtain ⟨x,hxc⟩ := Finset.card_pos.mp hc
  obtain ⟨hx,hpx⟩ := (child_mem G).mp hxc
  by_cases h1 : (children G p).card = 1
  · exact Or.inl ⟨x,hx,by rw [hpx,he,h1]⟩
  · have hpos : 0 < ((children G p).erase x).card := by
      rw [Finset.card_erase_of_mem hxc]
      omega
    obtain ⟨y,hyc⟩ := Finset.card_pos.mp hpos
    obtain ⟨hyx,hyc⟩ := Finset.mem_erase.mp hyc
    obtain ⟨hy,hpy⟩ := (child_mem G).mp hyc
    exact Or.inr ⟨x,hx,y,hy,Ne.symm hyx,hpx.trans hpy.symm⟩

end RawDeck
