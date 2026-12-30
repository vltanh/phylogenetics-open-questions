module

public import ComparableLadder.Lift

@[expose] public section

namespace ComparableLadder

namespace Net

variable {N M : Net} {f : ℕ ≃ ℕ} {x y z a b p q r d u v : ℕ}

theorem reaches_root (H : N.normal) (e : N.edge x y) : ∃ u, N.edge N.root u := by
  by_cases he : N.root = x
  · exact ⟨y,he.symm ▸ e⟩
  obtain ⟨u,hu,_⟩ := path.first (H.rooted e) he
  exact ⟨u,hu⟩

theorem deep_branch (H : N.normal) {u v : ℕ} (e : N.edge u v) (hu : ¬ N.retic u) :
    ∃ p x y, N.pair p x y ∧
      ∀ w, N.reaches p w → p ≠ w → ¬ N.retic w → w ∈ N.X := by
  by_cases he : ∀ w, N.reaches u w → u ≠ w → ¬ N.retic w → w ∈ N.X
  · obtain ⟨y,hy⟩ := H.binary e hu
    exact ⟨u,v,y,hy,he⟩
  push Not at he
  obtain ⟨w,hw,hn,ht,hx⟩ := he
  obtain ⟨z,hz,h₁⟩ := H.visible ((H.rooted e).trans hw)
  obtain ⟨t,f,_⟩ := h₁.first (fun e => hx (e.symm ▸ hz))
  exact deep_branch H f ht
termination_by N.X.sup N.rank - N.rank u
decreasing_by
  have hk : N.rank z ≤ N.X.sup N.rank := Finset.le_sup (f := N.rank) hz
  have hh := h₁.reach.inc H
  obtain ⟨s,g,k⟩ := path.first hw hn
  have hlt := H.growth g
  have hle := k.inc H
  omega

theorem as_twig (H : N.normal) (e : N.Ordinary a b) : ∃ p, N.Twig a b p := by
  obtain ⟨a₁,b₁,ne,p,e,f⟩ := e
  exact ⟨p,a₁,b₁,make_pair H e f ne⟩

theorem as_tip (H : N.normal) {W : Finset ℕ} (e : N.Oriented a b W) :
    ∃ p q r d, N.Tip a b p q r d ∧ W = N.zone q := by
  obtain ⟨ha,r,p,q,F,e,hz⟩ := e
  obtain ⟨d,_,_,D⟩ := F.isRetic.side H F.right
  have he : a ≠ r := fun he => H.noLeafRetic a ha (he.symm ▸ F.isRetic)
  exact ⟨p,q,r,d,⟨ha,F,make_pair H e F.left he,D⟩,hz⟩

theorem at_bottom (H : N.normal) (e : N.pair p a r)
    (ht : ∀ w, N.reaches p w → p ≠ w → ¬ N.retic w → w ∈ N.X)
    (hr : N.retic r) : ∃ b W, N.Oriented a b W := by
  obtain ⟨q,eq,ne⟩ := hr.other p
  have ha := ht a (edge_path e.left) (Proof.parent_ne H e.left) (H.child e hr)
  obtain ⟨l,hl,f⟩ := H.visible ((H.rooted e.right).thenEdge e.right)
  obtain ⟨b,eb,_⟩ := f.first fun he => H.noLeafRetic l hl (he ▸ hr)
  have hb := ht b ((edge_path e.right).thenEdge eb)
    (fun he => no_back H e.right (he.symm ▸ edge_path eb)) (H.unstack eb hr)
  exact ⟨b,N.zone q,ha,r,p,q,⟨hb,eb,e.right,eq,ne⟩,e.left,rfl⟩

theorem reduces (N : Net) (H : N.normal) (x y : ℕ) (e : N.edge x y) :
    (∃ a b, N.Ordinary a b) ∨ (∃ a b W, N.Oriented a b W) := by
  obtain ⟨u,h⟩ := reaches_root H e
  have nr : ¬ N.retic N.root := by
    rintro ⟨p,_,e,_⟩
    exact H.first p e
  obtain ⟨p,a,b,e,ht⟩ := deep_branch H h nr
  by_cases hb : N.retic b
  · exact .inr ⟨a,at_bottom H e ht hb⟩
  by_cases ha : N.retic a
  · exact .inr ⟨b,at_bottom H e.symm ht ha⟩
  exact .inl ⟨a,b,ht a (edge_path e.left) (Proof.parent_ne H e.left) ha,
    ht b (edge_path e.right) (Proof.parent_ne H e.right) hb,e.ne,p,e.left,e.right⟩

theorem branch_else (H : N.normal) (e : N.pair u p q) (a b : ℕ)
    (ha : N.reaches p a) (hb : N.reaches p b) :
    ∃ x ∈ N.X, x ≠ a ∧ x ≠ b := by
  obtain ⟨x,hx,tx⟩ := H.visible ((H.rooted e.right).thenEdge e.right)
  have hn := e.left_excluded H tx
  exact ⟨x,hx,fun h => hn (h.symm ▸ ha),fun h => hn (h.symm ▸ hb)⟩

theorem Twig.at_root (H : N.normal) (T : N.Twig a b p) :
    N.root = p ↔ ∀ x ∈ N.X, x = a ∨ x = b := by
  constructor
  · intro he x hx
    have hp : N.reaches p x := he ▸ H.leaves _ hx
    obtain ⟨u,e,ht⟩ := path.first hp (fun h => outside H T.fork.left (h.symm ▸ hx))
    rcases T.fork.only u e with h|h
    · exact .inl ((h ▸ ht.reach : N.reaches a x).leaf H T.left).symm
    exact .inr ((h ▸ ht.reach : N.reaches b x).leaf H T.right).symm
  intro hall
  by_contra h
  have no : ¬ (∃ x ∈ N.X, x ≠ a ∧ x ≠ b) := by
    rintro ⟨x,hx,ha,hb⟩
    exact (hall x hx).elim ha hb
  obtain ⟨w,e⟩ := Proof.rooted_parent (H.rooted T.fork.left) h
  by_cases hr : N.retic w
  · obtain ⟨z,e',_⟩ := hr.other w
    obtain ⟨v,hv⟩ := H.binary e' (Proof.not_parent H hr e')
    exact no (branch_else H hv a b ((edge_path e).thenEdge T.fork.left)
      ((edge_path e).thenEdge T.fork.right))
  obtain ⟨v,hv⟩ := H.binary e hr
  exact no (branch_else H hv a b (edge_path T.fork.left) (edge_path T.fork.right))

theorem Twig.small (H : N.normal) (T : N.Twig a b p) (h : N.root = p)
    (x y : ℕ) : N.edge x y ↔ x = p ∧ (y = a ∨ y = b) := by
  constructor
  · intro e
    have he : x = p := by
      by_contra ne
      have hk : N.reaches p x := h ▸ H.rooted e
      obtain ⟨z,f,g⟩ := path.first hk (Ne.symm ne)
      have hz : z ∈ N.X := (T.fork.only z f).elim (fun he => he.symm ▸ T.left)
        (fun he => he.symm ▸ T.right)
      exact outside H e (g.reach.leaf H hz ▸ hz)
    exact ⟨he,T.fork.only y (he ▸ e)⟩
  rintro ⟨rfl,rfl|rfl⟩
  · exact T.fork.left
  exact T.fork.right

theorem root_twig (H : N.normal) (G : M.normal) (T : N.Twig a b p) (U : M.Twig a b q)
    (hn : N.root = p) (hm : M.root = q) (hs : N.X = M.X) : N.LabelIso M := by
  let f := Equiv.swap p q
  have hf (i : ℕ) (hi : i ∈ N.X) : f i = i := by
    apply Equiv.swap_apply_of_ne_of_ne
    · exact fun e => outside H T.fork.left (e ▸ hi)
    exact fun e => outside G U.fork.left (e ▸ (hs ▸ hi : i ∈ M.X))
  have hp : f p = q := Equiv.swap_apply_left _ _
  have ha := hf _ T.left
  have hb := hf _ T.right
  refine ⟨f,hs,hf,by rw [hn,hm,hp],?_⟩
  intro x y
  rw [T.small H hn,U.small G hm]
  exact and_congr (by rw [← hp,f.injective.eq_iff])
    (by rw [show (f y = a) = (y = a) by conv_lhs => rw [← ha,f.injective.eq_iff],
      show (f y = b) = (y = b) by conv_lhs => rw [← hb,f.injective.eq_iff]])

end Net
end ComparableLadder
