module

public import ComparableLadder.LadderReroute

@[expose] public section

namespace ComparableLadder

namespace Net

variable {N : Net} {a b c d x y z p q r t u v w : ℕ} {S T : Set ℕ}


variable {g : ℕ}

lemma first_entry (hn : N.normal) (e : N.edge g d) (nd : ¬ N.retic d)
    (h : N.path S N.root y) (hg : g ∉ S) :
    ∃ t, N.path S N.root t ∧ ¬ N.reaches d t ∧
      N.path {v | v = t ∨ (v ∈ S ∧ N.reaches d v)} t y ∧
      (t = y ∨ ∃ u, N.edge t u ∧ N.retic u) := by
  have hd : ¬ N.reaches d N.root := no_back hn e ∘ fun k => k.trans (hn.rooted e)
  induction h with
  | refl h => exact ⟨_,.refl h,hd,.refl (Or.inl rfl),Or.inl rfl⟩
  | @step u v prev f hv ih =>
    by_cases hx : N.reaches d v
    · obtain ⟨t,ht,htd,hpath,he⟩ := ih
      refine ⟨t,ht,htd,hpath.step f (Or.inr ⟨hv,hx⟩),Or.inr ?_⟩
      rcases he with he|he
      · subst t
        have hne : d ≠ v := by
          rintro rfl
          exact hg (prev.step f hv |>.forced hn e nd |>.last)
        obtain ⟨w,hw,ew⟩ := path.back hx hne
        exact ⟨v,f,u,w,f,ew,fun huw => htd (huw ▸ hw.reach)⟩
      · exact he
    · exact ⟨v,prev.step f hv,hx,.refl (Or.inl rfl),Or.inl rfl⟩

lemma join_exit (hn : N.normal) (e : N.edge g d) (hz : N.tree g z)
    (hda : ¬ N.reaches d a) (hg : g ∉ S)
    (hy : N.path {v | v = t ∨ (v ∈ S ∧ N.reaches d v)} t y)
    (h : ∃ v : ℕ, ∃ T : Set ℕ, N.path T N.root t ∧ N.path Tᶜ v a ∧ N.path Tᶜ v g) :
    N.displays a z y := by
  obtain ⟨w,T,ht,ha,hg'⟩ := h
  let U := T ∪ {v | v = t ∨ (v ∈ S ∧ N.reaches d v)}
  let F := {v | N.path U N.root v}
  have hfg : g ∉ F := by
    intro h
    rcases (show N.path U N.root g from h).last with h' | he | ⟨hs,_⟩
    · exact hg'.last h'
    · exact hg'.last (he.symm ▸ ht.last)
    · exact hg hs
  have hroot : N.path U N.root y :=
    (ht.mono Set.subset_union_left).trans (hy.mono Set.subset_union_right)
  have hf : N.path F N.root y := hroot.bound (fun _ e' _ => e')
  have ht' : ∀ v ∈ F, N.path F N.root v :=
    fun v hv => (show N.path U N.root v from hv).bound (fun _ e' _ => e')
  have hw (x : ℕ) (h : N.path Tᶜ w x) (he : ¬ N.reaches d x) : N.path Fᶜ w x := by
    apply h.bound
    intro u hu hx hf'
    rcases (show N.path U N.root u from hf').last with h' | he' | ⟨_,hdu⟩
    · exact hu.last h'
    · exact hu.last (he'.symm ▸ ht.last)
    · exact he (hdu.trans hx.reach)
  exact ⟨w,F,hf,hw _ ha hda,(hw _ hg' (no_back hn e)).trans (hz.avoid hn ht' hfg)⟩

lemma ladder.separate (hl : N.ladder b p r) (hn : N.normal)
    (e : N.pair g p d) (nd : ¬ N.retic d) (eq : N.edge q r) (hgq : ¬ N.reaches g q)
    (hra : N.reaches r a) (hda : ¬ N.reaches d a) (hdz : N.tree d z)
    (ha : a ∈ N.X) (hall : ∀ x ∈ N.X, x ≠ a → x ≠ b → N.displays a b x)
    (hYx : y ∈ N.X) (hya : y ≠ a) (hy : N.displays b z y) :
    N.displays a z y := by
  have np : ¬ N.retic p := fun h => hn.unstack hl.arc h hl.retic
  have gb := (Net.tree.edge e.left np).trans (hl.tree hn)
  have hz := (Net.tree.edge e.right nd).trans hdz
  obtain ⟨w,Y,hY,hw,hz'⟩ := hy
  have hG : g ∉ Y := by
    intro h
    have k := forced_branch (hl.tree hn) e.left np hw h
    have j := forced_branch hdz e.right nd hz' h
    exact e.left_excluded hn j k.reach
  obtain ⟨t,ht,hdt,hty,hte⟩ := first_entry hn e.right nd hY hG
  refine join_exit hn e.right hz hda hG hty ?_
  have hgt : ¬ N.tree g t := fun h => hG (h.force hn ht).1.last
  by_cases hp : N.reaches p t
  · have hbt : ¬ N.tree t b := by
      intro h
      rcases gb.split (S:=Set.univ) h.reach with h'|h'
      · exact no_back hn e.left (hp.trans h'.reach)
      · exact hgt h'
    obtain ⟨l,hx,k⟩ := hn.visible ht.reach
    have hlb : l ≠ b := fun he => hbt (he ▸ k)
    have hla : l ≠ a := by
      intro he
      subst l
      rcases hte with he'|⟨u,et,hu⟩
      · subst t
        exact hya (k.reach.leaf hn hYx)
      · exact hl.no_single hn ha hall hra et (fun h => hn.unstack et h hu) k
    obtain ⟨v,S,hs,hs₁,hs₂⟩ := hall l hx hla hlb
    exact hl.reroute hn e eq hgq hdt hgt ⟨v,S,(k.force hn hs).1,hs₁,hs₂⟩
  · have gnt : ¬ N.reaches g t := by
      intro h
      have hne : g ≠ t := fun he => hgt (he ▸ Net.tree.refl)
      obtain ⟨u,f,k⟩ := path.first h hne
      rcases e.only _ f with hu|hu
      · exact hp (hu ▸ k.reach)
      · exact hdt (hu ▸ k.reach)
    have hga := ((edge_path e.left).thenEdge hl.arc).trans hra
    refine ⟨g,{v | N.reaches v t},ht.reach.bound fun _ _ k => k,?_,.refl gnt⟩
    exact hga.bound fun _ h _ k => gnt (h.trans k)

end Net

end ComparableLadder
