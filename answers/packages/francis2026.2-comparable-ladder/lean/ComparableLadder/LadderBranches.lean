module

public import ComparableLadder.LadderRise

@[expose] public section

namespace ComparableLadder

namespace Net

variable {N : Net} {a b c d x y z p q r t u v w : ℕ} {S T : Set ℕ}


lemma tree.first (h : N.tree a b) (hne : a ≠ b) :
    ∃ v, N.edge a v ∧ N.tree v b := by
  induction h with
  | refl => exact False.elim (hne rfl)
  | @step u v prev e hv ih =>
    by_cases he : a = u
    · subst u
      exact ⟨v,e,.refl⟩
    obtain ⟨r,er,hr⟩ := ih he
    exact ⟨r,er,hr.step e hv⟩

lemma last_retic (hr : N.retic r) (h : N.reaches r t) :
    ∃ v, N.retic v ∧ N.reaches r v ∧ N.tree v t := by
  unfold reaches at h
  induction h with
  | refl => exact ⟨r,hr,reaches.refl _ _,.refl⟩
  | @step u v prev e _ ih =>
    by_cases he : N.retic v
    · exact ⟨v,he,prev.reach.thenEdge e,.refl⟩
    obtain ⟨w,hw,hw',tw⟩ := ih
    exact ⟨w,hw,hw',tw.step e he⟩

lemma retic.forced_leaf (hr : N.retic r) (hn : N.normal)
    (hne' : r ≠ t) (ha : a ∈ N.X) (hrt : N.tree r t) (hta : N.tree t a) (et : N.edge t u) :
    ∃ x ∈ N.X, x ≠ a ∧ N.tree r x := by
  have h := hrt.trans hta
  obtain ⟨w,e,k⟩ := h.first (by intro he; exact hn.noLeafRetic a ha (he ▸ hr))
  have hne : w ≠ a := by
    intro he
    obtain ⟨s,es,ks⟩ := hrt.first hne'
    have hw : s = w := hn.single hr es e
    subst s
    have hwleaf : w ∈ N.X := he.symm ▸ ha
    have ht := ks.reach.leaf hn hwleaf
    exact hn.terminal (ht ▸ hwleaf) et
  obtain ⟨c,ec,kc⟩ := k.first hne
  obtain ⟨d,ed⟩ := hn.binary ec (hn.unstack e hr)
  obtain ⟨x,hx,hx'⟩ := hn.visible ((hn.rooted ed.right).thenEdge ed.right)
  refine ⟨x,hx,?_,(tree.edge e (hn.unstack e hr)).trans
    ((tree.edge ed.right (fun hd => hn.separated e ed.right hd hr)).trans hx')⟩
  intro he
  rw [he] at hx'
  exact ed.left_excluded hn hx' kc.reach

lemma forced_branch (hp : N.tree p b) (e : N.edge q p) (h : ¬ N.retic p)
    (hw : N.path Sᶜ w b) (hq : q ∈ S) : N.tree p w := by
  rcases hp.split hw with hw'|hw'
  · by_cases he : w = p
    · rw [he]; exact .refl
    obtain ⟨v,k,ev⟩ := hw'.back he
    rw [parent_eq h ev e] at k
    exact False.elim (k.last hq)
  · exact hw'

lemma under_branch (hn : N.normal) (hp : N.tree p b) (e : N.edge q p)
    (h : ¬ N.retic p) (hz : N.tree q z) (hd : N.displays b a z) : N.reaches p a := by
  obtain ⟨w,S,hs,hb,ha⟩ := hd
  exact (forced_branch hp e h hb (hz.force hn hs).1.last).reach.trans ha.reach

lemma ladder.no_single (hl : N.ladder b p r) (hn : N.normal) (ha : a ∈ N.X)
    (hall : ∀ x ∈ N.X, x ≠ a → x ≠ b → N.displays a b x)
    (hra : N.reaches r a)
    (et : N.edge t u) (hnt : ¬ N.retic t) : ¬ N.tree t a := by
  intro ht
  have hrt : N.reaches r t := by
    rcases ht.split (S:=Set.univ) hra with k|k
    · exact k
    · cases k with
      | refl => exact reaches.refl _ _
      | step _ _ hs => exact False.elim (hs hl.retic)
  obtain ⟨v,hv,hrv,hvt⟩ := last_retic hl.retic hrt
  have hne : v ≠ t := fun e => hnt (e ▸ hv)
  obtain ⟨x,hx,hxa,tx⟩ := hv.forced_leaf hn hne ha hvt ht et
  have hxb : x ≠ b := by
    intro e
    rw [e] at tx
    exact hl.outside hn (hrv.trans tx.reach)
  exact hl.outside hn (hrv.trans (split_excludes hn (hvt.trans ht) tx (hall x hx hxa hxb)))

end Net

end ComparableLadder
