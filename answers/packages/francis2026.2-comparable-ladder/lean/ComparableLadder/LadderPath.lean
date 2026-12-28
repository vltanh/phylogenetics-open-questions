module

public import ComparableLadder.LadderDefs

@[expose] public section

namespace ComparableLadder

namespace Net

variable {N : Net} {a b c d x y z p q r t u v w : ℕ} {S T : Set ℕ}

lemma path.start (h : N.path S a b) : a ∈ S := by
  induction h with
  | refl h => exact h
  | step _ _ _ ih => exact ih

lemma path.last (h : N.path S a b) : b ∈ S := by
  cases h with
  | refl h => exact h
  | step _ _ h => exact h

lemma path.trans (h : N.path S a b) (k : N.path S b c) : N.path S a c := by
  induction k with
  | refl => exact h
  | step _ e he ih => exact ih.step e he

lemma path.mono (h : N.path S a b) (s : S ⊆ T) : N.path T a b := by
  induction h with
  | refl h => exact .refl (s h)
  | step _ e h ih => exact ih.step e (s h)

lemma path.reach (h : N.path S a b) : N.reaches a b :=
  h.mono (Set.subset_univ _)

lemma reaches.refl (N : Net) (a : ℕ) : N.reaches a a := path.refl trivial

lemma edge_path (h : N.edge a b) : N.reaches a b := path.step (.refl trivial) h trivial

lemma reaches.trans (h : N.reaches a b) (k : N.reaches b c) : N.reaches a c :=
  path.trans h k

lemma reaches.thenEdge (h : N.reaches a b) (k : N.edge b c) : N.reaches a c :=
  path.step h k trivial

lemma path.first (h : N.path S a b) (hne : a ≠ b) :
    ∃ v, N.edge a v ∧ N.path S v b := by
  induction h with
  | refl => exact False.elim (hne rfl)
  | @step u v prev e hv ih =>
    by_cases he : a = u
    · subst u
      exact ⟨v,e,.refl hv⟩
    obtain ⟨r,er,hr⟩ := ih he
    exact ⟨r,er,hr.step e hv⟩

lemma path.back (h : N.path S a b) (hne : a ≠ b) :
    ∃ v, N.path S a v ∧ N.edge v b := by
  cases h with
  | refl => exact False.elim (hne rfl)
  | step ht e _ => exact ⟨_,ht,e⟩

lemma path.bound (h : N.path S a b)
    (f : ∀ v, N.path S a v → N.path S v b → v ∈ T) : N.path T a b := by
  induction h with
  | refl h => exact .refl (f _ (.refl h) (.refl h))
  | @step u v prev e hv ih =>
    exact (ih fun i h1 h2 => f i h1 (h2.step e hv)).step e
      (f v (prev.step e hv) (.refl hv))

lemma reaches.bound (h : N.reaches a b)
    (f : ∀ v, N.reaches a v → N.reaches v b → v ∈ T) : N.path T a b :=
  path.bound h f

lemma path.inc (h : N.path S a b) (hn : N.normal) : N.rank a ≤ N.rank b := by
  induction h with
  | refl => rfl
  | step _ e _ ih => exact le_trans ih (hn.growth e).le

lemma reaches.inc (h : N.reaches a b) (hn : N.normal) : N.rank a ≤ N.rank b :=
  path.inc h hn

lemma no_back (hn : N.normal) (e : N.edge a b) : ¬ N.reaches b a :=
  fun h => (hn.growth e).not_ge (h.inc hn)

lemma reaches.antisymm (h : N.reaches a b) (hn : N.normal) (k : N.reaches b a) : a = b := by
  by_contra he
  obtain ⟨v,e,hv⟩ := path.first h he
  exact no_back hn e (hv.reach.trans k)

lemma reaches.leaf (h : N.reaches a b) (hn : N.normal) (ha : a ∈ N.X) : a = b := by
  by_contra he
  obtain ⟨v,e,_⟩ := path.first h he
  exact hn.terminal ha e

lemma parent_eq (hn : ¬ N.retic v) (e : N.edge u v) (f : N.edge w v) : u = w := by
  exact by_contra fun he => hn ⟨u,w,e,f,he⟩

lemma path.forced (h : N.path S N.root v) (hn : N.normal)
    (e : N.edge u v) (hv : ¬ N.retic v) : N.path S N.root u := by
  obtain ⟨w,hp,f⟩ := h.back (by intro h; rw [← h] at e; exact hn.first _ e)
  rwa [parent_eq hv e f]

lemma tree.edge (h : N.edge a b) (hb : ¬ N.retic b) : N.tree a b :=
  .step .refl h hb

lemma tree.trans (h : N.tree a b) (k : N.tree b c) : N.tree a c := by
  induction k with
  | refl => exact h
  | step _ e n ih => exact ih.step e n

lemma tree.reach (h : N.tree a b) : N.reaches a b := by
  induction h with
  | refl => exact reaches.refl _ _
  | step _ e _ ih => exact ih.thenEdge e

lemma tree.force (h : N.tree a b) (hn : N.normal)
    (k : N.path S N.root b) : N.path S N.root a ∧ N.path S a b := by
  induction h with
  | refl => exact ⟨k,.refl k.last⟩
  | step _ e n ih =>
    obtain ⟨h1,h2⟩ := ih (k.forced hn e n)
    exact ⟨h1,h2.step e k.last⟩

lemma tree.split (h : N.tree a b) (k : N.path S x b) :
    N.path S x a ∨ N.tree a x := by
  induction h with
  | refl => exact Or.inl k
  | @step u v prev e n ih =>
    by_cases he : x = v
    · subst x
      exact Or.inr (prev.step e n)
    obtain ⟨w,hw,f⟩ := k.back he
    rw [parent_eq n f e] at hw
    exact ih hw

lemma tree.avoid (h : N.tree a b) (hn : N.normal)
    (closed : ∀ v ∈ S, N.path S N.root v) (ha : a ∉ S) : N.path Sᶜ a b := by
  induction h with
  | refl => exact .refl ha
  | @step u v prev e n ih =>
    exact ih.step e (fun hv => ih.last ((closed v hv).forced hn e n).last)

lemma displays.rev (h : N.displays a b c) : N.displays b a c := by
  obtain ⟨w,U,h1,h2,h3⟩ := h
  exact ⟨w,U,h1,h3,h2⟩

lemma joint (hn : N.normal) (hc : c ∈ N.X)
    (ha : N.reaches w a) (hb : N.reaches w b) (hout : ¬ N.reaches w c) :
    N.displays a b c := by
  refine ⟨w,{v | N.reaches v c},(hn.leaves _ hc).bound fun _ _ k => k,?_,?_⟩
  · exact ha.bound fun _ hv _ e => hout (hv.trans e)
  · exact hb.bound fun _ hv _ e => hout (hv.trans e)

lemma split_excludes (hn : N.normal) (ha : N.tree w a) (hc : N.tree w c)
    (h : N.displays a b c) : N.reaches w b := by
  obtain ⟨v,Y,hy,hva,hvb⟩ := h
  rcases ha.split hva with hw|hw
  · exact False.elim (hw.last (hc.force hn hy).1.last)
  · exact hw.reach.trans hvb.reach

lemma displays.paths (h : N.displays a b c) :
    ∃ w : ℕ, ∃ S : Set ℕ, N.path S N.root c ∧ N.path Sᶜ w a ∧ N.path Sᶜ w b ∧
      ∀ v ∈ S, N.path S N.root v ∧ N.path S v c := by
  obtain ⟨u,Y,hy,h1,h2⟩ := h
  let T := {v | N.path Y N.root v ∧ N.path Y v c}
  have hsub : Yᶜ ⊆ Tᶜ := by
    intro v hv h
    exact hv h.1.last
  refine ⟨u,T,hy.bound fun _ e f => ⟨e,f⟩,h1.mono hsub,h2.mono hsub,?_⟩
  rintro v ⟨h3,h4⟩
  exact ⟨h3.bound fun _ e f => ⟨e,f.trans h4⟩,
    h4.bound fun _ e f => ⟨h3.trans e,f⟩⟩

end Net

end ComparableLadder
