module

public import ComparableLadder.LadderPath

@[expose] public section

namespace ComparableLadder

namespace Net

variable {N : Net} {a b c d x y z p q r t u v w : ℕ} {S T : Set ℕ}


lemma retic.other (h : N.retic r) (p : ℕ) : ∃ q, N.edge q r ∧ p ≠ q := by
  obtain ⟨u,v,e,f,ne⟩ := h
  by_cases hu : p = u
  · exact ⟨v,f,hu ▸ ne⟩
  · exact ⟨u,e,hu⟩

lemma normal.fresh (hn : N.normal) (e : N.edge p r)
    (f : N.edge p q) (ne : q ≠ r) : ¬ N.reaches q r := by
  intro h
  obtain ⟨v,hr,hv⟩ := path.back h ne
  have hp : p ≠ v := fun he => no_back hn f (he ▸ hr.reach)
  exact hn.incomparable e hv hp ((edge_path f).trans hr.reach)

lemma normal.no_root (hn : N.normal) (e : N.edge p r) (hr : N.retic r) : N.root ≠ p := by
  obtain ⟨q,eq,ne⟩ := hr.other p
  exact fun h => hn.incomparable e eq ne (h ▸ hn.rooted eq)

lemma pair.symm (h : N.pair p q r) : N.pair p r q :=
  ⟨h.right,h.left,Ne.symm h.ne,fun i hi => (h.only i hi).symm⟩

lemma pair.left_excluded (e : N.pair p q r) (hn : N.normal)
    (k : N.tree r x) : ¬ N.reaches q x := by
  intro h
  rcases k.split (S := Set.univ) h with hi|hi
  · exact hn.fresh e.right e.left e.ne hi
  · exact hn.fresh e.left e.right (Ne.symm e.ne) hi.reach

lemma pair.left_leaf (e : N.pair p q r) (hn : N.normal) (hq : ¬ N.retic q) :
    ∃ l ∈ N.X, N.tree p l ∧ ¬ N.reaches r l := by
  obtain ⟨l,hl,tl⟩ := hn.visible ((hn.rooted e.left).thenEdge e.left)
  exact ⟨l,hl,(tree.edge e.left hq).trans tl,e.symm.left_excluded hn tl⟩

lemma retic.side (hr : N.retic r) (hn : N.normal) (e : N.edge p r) :
    ∃ q, N.edge p q ∧ ¬ N.retic q ∧ N.pair p q r := by
  obtain ⟨q,hq⟩ := hn.binary e (fun hp => hn.unstack e hp hr)
  exact ⟨q,hq.right,hn.child hq.symm hr,hq.symm⟩

lemma ladder.retic (h : N.ladder b p r) : N.retic r := by
  cases h with
  | bottom _ hr => exact hr
  | extend _ hr _ _ => exact hr

lemma ladder.arc (h : N.ladder b p r) : N.edge p r := by
  cases h with
  | bottom e _ => exact e.right
  | extend e _ _ _ => exact e.right

lemma ladder.child (h : N.ladder b p r) (hn : N.normal) :
    ∃ q, N.pair p q r ∧ N.tree q b := by
  induction h with
  | bottom e _ => exact ⟨b,e,.refl⟩
  | extend e _ low _ ih =>
    obtain ⟨w,ew,hw⟩ := ih
    exact ⟨_,e,(tree.edge ew.left (hn.child ew low.retic)).trans hw⟩

lemma ladder.tree (h : N.ladder b p r) (hn : N.normal) : N.tree p b := by
  obtain ⟨q,e,k⟩ := h.child hn
  exact (Net.tree.edge e.left (hn.child e h.retic)).trans k

lemma ladder.outside (h : N.ladder b p r) (hn : N.normal) : ¬ N.reaches r b := by
  obtain ⟨q,e,k⟩ := h.child hn
  exact e.symm.left_excluded hn k

lemma ladder.contained (h : N.ladder b p r) (hn : N.normal)
    (hB : b ∈ N.X) (ha : a ∈ N.X) (hpa : N.reaches p a) (hne : a ≠ b) : N.reaches r a := by
  induction h with
  | bottom e _ =>
    obtain ⟨i,f,k⟩ := path.first hpa (by rintro rfl; exact hn.terminal ha e.left)
    rcases e.only _ f with hi|hi
    · subst i
      exact False.elim (hne ((k.reach.leaf hn hB).symm))
    · subst i
      exact k
  | extend e _ _ hs ih =>
    obtain ⟨i,f,k⟩ := path.first hpa (by rintro rfl; exact hn.terminal ha e.left)
    rcases e.only _ f with hi|hi
    · subst i
      exact hs.trans (ih k.reach)
    · subst i
      exact k

lemma ladder.ascend {p r : ℕ} (hn : N.normal) (h : N.ladder b p r) :
    ∃ g u v d, N.ladder b u v ∧ N.pair g u d ∧ ¬ N.retic d := by
  obtain ⟨g,_,e⟩ := path.back (hn.rooted h.arc) (hn.no_root h.arc h.retic)
  obtain ⟨d,ed⟩ := hn.binary e (hn.separated e h.arc h.retic)
  by_cases hd : N.retic d
  · have hor := (hn.comparable ed h.arc hd h.retic).resolve_right fun he =>
      hn.fresh ed.right ed.left ed.ne ((edge_path h.arc).trans he)
    have hlt := hn.growth e
    exact ladder.ascend hn (.extend ed hd h hor)
  · exact ⟨g,p,r,d,h,ed,hd⟩
termination_by N.rank p

end Net

end ComparableLadder
