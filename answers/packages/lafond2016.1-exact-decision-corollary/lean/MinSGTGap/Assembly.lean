import MinSGTGap.Dummy

namespace MinSGTGap
variable {A B C : Type*} [DecidableEq A] [DecidableEq B] [DecidableEq C]

theorem leaves_map (f : A → B) (t : Tree A) :
    leaves (mapLeaves f t) = (leaves t).image f := by
  induction t with
  | leaf a => simp [mapLeaves,leaves]
  | fork l r ihl ihr => simp [mapLeaves,leaves,ihl,ihr,Finset.image_union]

theorem leaves_map_iff (f : A → B) (t : Tree A) (b : B) :
    b ∈ leaves (mapLeaves f t) ↔ ∃ a ∈ leaves t, f a = b := by
  rw [leaves_map]
  exact Finset.mem_image

theorem valid_map (f : A → B) (hf : Function.Injective f) (t : Tree A) (ht : Valid t) :
    Valid (mapLeaves f t) := by
  induction t with
  | leaf a => trivial
  | fork l r ihl ihr =>
    refine ⟨ihl ht.1,ihr ht.2.1,?_⟩
    apply Finset.disjoint_left.mpr
    intro b hl hr
    rcases (leaves_map_iff f l b).mp hl with ⟨a,ha,hab⟩
    rcases (leaves_map_iff f r b).mp hr with ⟨a',ha',ha'b⟩
    have heq : a = a' := hf (hab.trans ha'b.symm)
    subst a'
    exact (Finset.disjoint_left.mp ht.2.2) ha ha'

theorem exists_tree_on (s : Finset A) : s.Nonempty → ∃ t : Tree A, Valid t ∧ leaves t = s := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s hnot ih =>
    intro _
    by_cases hs : s.Nonempty
    · rcases ih hs with ⟨t,ht,hleaves⟩
      refine ⟨.fork (.leaf a) t,⟨trivial,ht,?_⟩,?_⟩
      · simpa [leaves,hleaves] using hnot
      · simp [leaves,hleaves]
    · have he : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
      exact ⟨.leaf a,trivial,by simp [leaves,he]⟩

theorem leaves_bind_iff (s : Tree C) (f : C → Tree A) (a : A) :
    a ∈ leaves (bindTrees s f) ↔ ∃ c ∈ leaves s, a ∈ leaves (f c) := by
  induction s with
  | leaf c => simp [bindTrees,leaves]
  | fork l r ihl ihr =>
    simp only [bindTrees,leaves,Finset.mem_union,ihl,ihr]
    aesop

theorem bind_subtree (s : Tree C) (f : C → Tree A) {c : C}
    (hc : c ∈ leaves s) : Subtree (f c) (bindTrees s f) := by
  induction s with
  | leaf d =>
    have heq : c = d := by simpa [leaves] using hc
    subst c
    exact subtree_refl (f d)
  | fork l r ihl ihr =>
    rcases Finset.mem_union.mp hc with hl | hr
    · exact Or.inr (Or.inl (ihl hl))
    · exact Or.inr (Or.inr (ihr hr))

theorem valid_bind (s : Tree C) (f : C → Tree A) (hs : Valid s)
    (hf : ∀ c ∈ leaves s, Valid (f c))
    (hdis : ∀ c ∈ leaves s, ∀ d ∈ leaves s, c ≠ d → Disjoint (leaves (f c)) (leaves (f d))) :
    Valid (bindTrees s f) := by
  induction s with
  | leaf c => exact hf c (by simp [leaves])
  | fork l r ihl ihr =>
    have hl : ∀ c ∈ leaves l, c ∈ leaves (.fork l r) := fun c hc => Finset.mem_union.mpr (Or.inl hc)
    have hr : ∀ c ∈ leaves r, c ∈ leaves (.fork l r) := fun c hc => Finset.mem_union.mpr (Or.inr hc)
    refine ⟨ihl hs.1 (fun c hc => hf c (hl c hc))
      (fun c hc d hd hcd => hdis c (hl c hc) d (hl d hd) hcd),
      ihr hs.2.1 (fun c hc => hf c (hr c hc))
      (fun c hc d hd hcd => hdis c (hr c hc) d (hr d hd) hcd),?_⟩
    apply Finset.disjoint_left.mpr
    intro a ham hbm
    rcases (leaves_bind_iff l f a).mp ham with ⟨c,hc,hac⟩
    rcases (leaves_bind_iff r f a).mp hbm with ⟨d,hd,had⟩
    have hcd : c ≠ d := by
      intro heq; subst d; exact (Finset.disjoint_left.mp hs.2.2) hc hd
    exact (Finset.disjoint_left.mp (hdis c (hl c hc) d (hr d hd) hcd)) hac had

theorem lca_bind_root (address : A → Path) (s : Tree C) (f : C → Tree A)
    (hf : ∀ c ∈ leaves s, lca address (f c) = []) : lca address (bindTrees s f) = [] := by
  induction s with
  | leaf c => exact hf c (by simp [leaves])
  | fork l r ihl ihr =>
    have hl := ihl (fun c hc => hf c (Finset.mem_union.mpr (Or.inl hc)))
    have hr := ihr (fun c hc => hf c (Finset.mem_union.mpr (Or.inr hc)))
    simp [bindTrees,lca,hl,hr,lcp]

theorem frontier_bind_length (address : A → Path) (s : Tree C) (f : C → Tree A) (q : ℕ)
    (hroot : ∀ c ∈ leaves s, lca address (f c) = [])
    (hf : ∀ c ∈ leaves s, (frontier address (f c)).length = q) :
    (frontier address (bindTrees s f)).length = (internalCount s + 1) * q := by
  induction s with
  | leaf c => simpa [bindTrees,internalCount] using hf c (by simp [leaves])
  | fork l r ihl ihr =>
    have hl : ∀ c ∈ leaves l, c ∈ leaves (.fork l r) := fun c hc => Finset.mem_union.mpr (Or.inl hc)
    have hr : ∀ c ∈ leaves r, c ∈ leaves (.fork l r) := fun c hc => Finset.mem_union.mpr (Or.inr hc)
    have il := ihl (fun c hc => hroot c (hl c hc)) (fun c hc => hf c (hl c hc))
    have ir := ihr (fun c hc => hroot c (hr c hc)) (fun c hc => hf c (hr c hc))
    have hn : lca address (.fork (bindTrees l f) (bindTrees r f)) = [] :=
      lca_bind_root address (.fork l r) f hroot
    change (frontier address (.fork (bindTrees l f) (bindTrees r f))).length = _
    rw [frontier,if_pos hn,List.length_append,il,ir]
    simp only [internalCount]
    ring

theorem lcp_head {p q : Path} {b : Bool} (hp : p.head? = some b) (hq : q.head? = some b) :
    (lcp p q).head? = some b := by
  cases p with
  | nil => cases hp
  | cons a p =>
    cases q with
    | nil => cases hq
    | cons c q =>
      have ha : a = b := by simpa using hp
      have hc : c = b := by simpa using hq
      simp [lcp,ha,hc]

theorem lca_constant_head (address : A → Path) (t : Tree A) (b : Bool)
    (h : ∀ a ∈ leaves t, (address a).head? = some b) : (lca address t).head? = some b := by
  induction t with
  | leaf a => exact h a (by simp [leaves])
  | fork l r ihl ihr =>
    exact lcp_head (ihl (fun a ha => h a (Finset.mem_union.mpr (Or.inl ha))))
      (ihr (fun a ha => h a (Finset.mem_union.mpr (Or.inr ha))))

theorem frontier_singleton (address : A → Path) (t : Tree A)
    (h : lca address t ≠ []) : frontier address t = [t] := by
  cases t with
  | leaf a => rfl
  | fork l r => simp [frontier,h]

theorem lcp_different_heads {p q : Path} (hp : p.head? = some false) (hq : q.head? = some true) :
    lcp p q = [] := by
  cases p with
  | nil => cases hp
  | cons a p =>
    cases q with
    | nil => cases hq
    | cons b q =>
      have ha : a = false := by simpa using hp
      have hb : b = true := by simpa using hq
      simp [lcp,ha,hb]

end MinSGTGap
