module
public import FragmentRefinement.Restriction

@[expose] public noncomputable section
namespace FragmentRefinement

variable {X : Type*} [DecidableEq X] {C : Finset X} {lower h r : ℝ}
  {tip : X → ℝ} {obs : Observations X} {s t l u a b : DepthTree X}

private lemma matching_leaves (e : Matches s t) : s.leaves = t.leaves := by
  induction s generalizing t with
  | leaf i h =>
    cases t with
    | leaf j r => simp only [Matches] at e; simp [DepthTree.leaves, e]
    | fork => simp [Matches] at e
  | fork h l u il iu =>
    cases t with
    | leaf => simp [Matches] at e
    | fork r a b =>
      rw [Matches] at e
      rcases e with ⟨hl,hu⟩ | ⟨hl,hu⟩
      · rw [DepthTree.leaves, DepthTree.leaves, il hl, iu hu]
      · rw [DepthTree.leaves, DepthTree.leaves, il hl, iu hu, Finset.union_comm]

omit [DecidableEq X] in
private lemma erase_height (s t : DepthTree X) : Matches s t ↔ Matches s t.erase := by
  induction s generalizing t with
  | leaf => cases t <;> simp [Matches, DepthTree.erase]
  | fork h l u il iu =>
    cases t with
    | leaf => simp [Matches, DepthTree.erase]
    | fork r a b =>
      rw [Matches, DepthTree.erase, Matches, il a, il b, iu a, iu b]

private lemma split_from_fork (z : Realizes C lower tip obs (.fork h l u)) :
    RootSplit C l.leaves lower tip obs := by
  have hd : Disjoint l.leaves u.leaves := z.2.1.2.1
  have union : l.leaves ∪ u.leaves = C := z.1
  have comp : C \ l.leaves = u.leaves := by
    rw [← union, Finset.union_sdiff_cancel_left hd]
  exact ⟨⟨union ▸ Finset.subset_union_left, l.nonempty, comp.symm ▸ u.nonempty⟩,
    h,l,u,rfl,comp.symm,z⟩

private lemma singleton_excludes_fork {i : X} (z : Realizes C lower tip obs (.fork h l u))
    (eq : C = {i}) : False := by
  obtain ⟨x, hx⟩ := l.nonempty
  obtain ⟨y, hy⟩ := u.nonempty
  have union : l.leaves ∪ u.leaves = {i} := z.1.trans eq
  have xeq : x = i := Finset.mem_singleton.mp
    (union ▸ (Finset.mem_union_left u.leaves hx))
  have yeq : y = i := Finset.mem_singleton.mp
    (union ▸ (Finset.mem_union_right l.leaves hy))
  exact Finset.disjoint_iff_ne.mp z.2.1.2.1 x hx y hy (xeq.trans yeq.symm)

private lemma identified_split (z : Realizes C lower tip obs (.fork h l u))
    (id : Identified lower tip obs (.fork h l u)) : UniqueSplit C lower tip obs := by
  have hd : Disjoint l.leaves u.leaves := z.2.1.2.1
  have union : l.leaves ∪ u.leaves = C := z.1
  have form : ∀ A, RootSplit C A lower tip obs → A = l.leaves ∨ A = u.leaves := by
    rintro A ⟨_,r,a,b,ha,_,q⟩
    have m := id (.fork r a b) (by rw [z.1]; exact q)
    rw [Matches] at m
    rcases m with ⟨m,_⟩ | ⟨_,m⟩
    · exact .inl ((matching_leaves m).trans ha).symm
    · exact .inr ((matching_leaves m).trans ha).symm
  intro A B ha hb
  rcases form A ha with rfl | rfl <;> rcases form B hb with rfl | rfl
  · exact .inl rfl
  · exact .inr (by rw [← union, Finset.union_sdiff_cancel_right hd])
  · exact .inr (by rw [← union, Finset.union_sdiff_cancel_left hd])
  · exact .inl rfl

private lemma identified_children (z : Realizes C lower tip obs (.fork h l u))
    (id : Identified lower tip obs (.fork h l u)) :
    Identified h tip obs l ∧ Identified h tip obs u := by
  have hd : Disjoint l.leaves u.leaves := z.2.1.2.1
  have paste : ∀ {a b}, Realizes l.leaves h tip obs a → Realizes u.leaves h tip obs b →
      Matches l a ∧ Matches u b := by
    intro a b ha hb
    have m := id (.fork h a b) (ha.paste hb z.2.1.1 hd rfl (by
      intro i hi j hj v hv
      exact hv.elim (z.cross i hi j hj v) (z.cross_rev i hi j hj v)))
    rw [Matches] at m
    apply m.resolve_right
    rintro ⟨ml,_⟩
    have eq := (matching_leaves ml).trans hb.1
    obtain ⟨x,hx⟩ := l.nonempty
    exact Finset.disjoint_left.mp hd hx (eq ▸ hx)
  exact ⟨fun _ ha => (paste ha z.children.2).1, fun _ hb => (paste z.children.1 hb).2⟩

private lemma match_at_height (z : Realizes l.leaves h tip obs l)
    (id : Identified h tip obs l) (q : Realizes a.leaves r tip obs a) (eq : a.leaves = l.leaves) :
    Matches l a := by
  rw [eq] at q
  obtain ⟨s,hs,e⟩ := q.retime z.clear
  rw [erase_height, ← e, ← erase_height]
  exact id s hs

private lemma fork_comparison (z : Realizes C lower tip obs (.fork h l u))
    (unique : UniqueSplit C lower tip obs)
    (il : Identified h tip obs l) (iu : Identified h tip obs u)
    (q : Realizes C lower tip obs (.fork r a b)) :
    Matches (.fork h l u) (.fork r a b) := by
  have hd : Disjoint l.leaves u.leaves := z.2.1.2.1
  have union : l.leaves ∪ u.leaves = C := z.1
  have comp : b.leaves = C \ a.leaves := by
    rw [← q.1, DepthTree.leaves, Finset.union_sdiff_cancel_left q.2.1.2.1]
  rw [Matches]
  rcases unique _ _ (split_from_fork q) (split_from_fork z) with eq | eq
  · rw [eq, ← union, Finset.union_sdiff_cancel_left hd] at comp
    exact .inl ⟨match_at_height z.children.1 il q.children.1 eq,
      match_at_height z.children.2 iu q.children.2 comp⟩
  · rw [← union, Finset.union_sdiff_cancel_left hd] at eq
    rw [eq, ← union, Finset.union_sdiff_cancel_right hd] at comp
    exact .inr ⟨match_at_height z.children.1 il q.children.2 comp,
      match_at_height z.children.2 iu q.children.1 eq⟩

theorem recursive_uniqueness {X : Type*} [DecidableEq X] (lower : ℝ) (tip : X → ℝ)
    (obs : Observations X) (t : DepthTree X) (z : Realizes t.leaves lower tip obs t) :
    Identified lower tip obs t ↔ Forced tip obs t lower := by
  induction t generalizing lower with
  | leaf i h =>
    rw [Forced, iff_true]
    intro t q
    cases t with
    | leaf j r => exact (Finset.singleton_inj.mp q.1).symm
    | fork => exact (singleton_excludes_fork q rfl).elim
  | fork h l u il iu =>
    rw [Forced, ← il h z.children.1, ← iu h z.children.2]
    constructor
    · intro id
      exact ⟨identified_split z id, identified_children z id⟩
    · rintro ⟨unique,hl,hu⟩ t q
      cases t with
      | leaf => exact (singleton_excludes_fork z q.1.symm).elim
      | fork => exact fork_comparison z unique hl hu q

end FragmentRefinement
