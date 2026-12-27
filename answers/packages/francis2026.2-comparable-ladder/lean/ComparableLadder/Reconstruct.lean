module

public import ComparableLadder.Bottom

@[expose] public section

namespace ComparableLadder

namespace Net

variable {N M : Net} {f : ℕ ≃ ℕ} {x y z a b p q r d u v : ℕ}

namespace Same
variable {W : Finset ℕ} (s : N.Same M)
include s

theorem clean (h : CleanPair N.X N.displays a b) : CleanPair M.X M.displays a b := by
  rw [CleanPair,← s.1]
  obtain ⟨ha,hb,hn,ht⟩ := h
  refine ⟨ha,hb,hn,?_⟩
  intro x hx na nb
  rw [← s.2 a ha x hx b hb na.symm hn nb,← s.2 b hb x hx a ha nb.symm hn.symm na]
  exact ht x hx na nb

theorem transfer (h : Candidate N.X N.displays a b W) : Candidate M.X M.displays a b W := by
  rw [← s.1]
  refine ⟨h.left,h.right,h.ne,h.nonempty,h.sub,h.not_left,h.not_right,?_,?_,?_,?_,?_,?_⟩
  · intro x hx na nb
    exact (s.2 a h.left b h.right x hx h.ne na.symm nb.symm).mp (h.all x hx na nb)
  · intro c hc x hx hw nb
    have nc : c ≠ x := fun he => hw (he ▸ hc)
    rw [← s.2 b h.right c (h.sub hc) x hx (h.ne_right hc).symm nb.symm nc,
      ← s.2 a h.left c (h.sub hc) b h.right (h.ne_left hc).symm h.ne (h.ne_right hc)]
    exact h.W1 c hc x hx hw nb
  · intro c hc d hd n
    rw [← s.2 b h.right c (h.sub hc) d (h.sub hd) (h.ne_right hc).symm
      (h.ne_right hd).symm n]
    exact h.W2 c hc d hd n
  · intro c hc x hx hw na nb
    have nc : c ≠ x := fun he => hw (he ▸ hc)
    rw [← s.2 c (h.sub hc) x hx a h.left nc (h.ne_left hc) na,
      ← s.2 b h.right x hx a h.left nb.symm h.ne.symm na]
    exact h.W3 c hc x hx hw na nb
  · intro x hx y hy xw yw xa xb ya yb xy e n c hc
    have nc : c ≠ x := fun he => xw (he ▸ hc)
    have nd : c ≠ y := fun he => yw (he ▸ hc)
    rw [← s.2 b h.right x hx y hy xb.symm yb.symm xy] at e
    rw [← s.2 a h.left x hx y hy xa.symm ya.symm xy] at n
    rw [← s.2 c (h.sub hc) x hx y hy nc nd xy]
    exact h.W4 x hx y hy xw yw xa xb ya yb xy e n c hc
  intro c hc hall x hx hw xa xb
  have nc : c ≠ x := fun he => hw (he ▸ hc)
  rw [← s.2 a h.left x hx c (h.sub hc) xa.symm (h.ne_left hc).symm nc.symm,
      ← s.2 a h.left x hx b h.right xa.symm h.ne xb]
  apply h.W5 c hc _ x hx hw xa xb
  intro y hy yw ya yb
  have nd : c ≠ y := fun he => yw (he ▸ hc)
  rw [s.2 a h.left c (h.sub hc) y hy (h.ne_left hc).symm ya.symm nd]
  exact hall y hy yw ya yb

theorem reduce {D E : Set ℕ} (H : N.normal) (G : M.normal)
    (h : N.Peel D b) (g : M.Peel E b) : (N.erase D b).Same (M.erase E b) := by
  have hs : (N.erase D b).X = (M.erase E b).X := congrArg (fun X : Finset ℕ => X.erase b) s.1
  refine ⟨hs,?_⟩
  intro i hi j hj k hk ij ik jk
  rw [h.display_iff H (h.kept hi) (h.kept hj) (h.kept hk),
    g.display_iff G (g.kept (hs ▸ hi)) (g.kept (hs ▸ hj)) (g.kept (hs ▸ hk))]
  exact s.2 _ (Finset.mem_erase.mp hi).2 _ (Finset.mem_erase.mp hj).2 _
    (Finset.mem_erase.mp hk).2 ij ik jk

end Same

theorem reconstruction (N M : Net) (H : N.normal) (G : M.normal) (s : N.Same M) :
    N.LabelIso M := by
  by_cases has : ∃ x y, N.edge x y
  · obtain ⟨x,y,e⟩ := has
    rcases reduces N H x y e with ⟨a,b,ho⟩|⟨a,b,W,ho⟩
    · have ho' := (ordinary_iff M G _ _).mpr (s.clean ((ordinary_iff N H _ _).mp ho))
      obtain ⟨p,T⟩ := as_twig H ho
      obtain ⟨q,U⟩ := as_twig G ho'
      have iff : N.root = p ↔ M.root = q := by rw [T.at_root H,U.at_root G,s.1]
      by_cases h : N.root = p
      · exact root_twig H G T U h (iff.mp h) s.1
      have h' := mt iff.mpr h
      have h₁ := T.peel H h
      have h₂ := U.peel G h'
      have ih := reconstruction _ _ (h₁.normal H) (h₂.normal G) (s.reduce H G h₁ h₂)
      exact lift_twig H G T U h h' s.1 ih
    have ho' := (oriented_iff M G _ _ _).mpr (s.transfer ((oriented_iff N H _ _ _).mp ho))
    obtain ⟨p,q,r,d,T,hz⟩ := as_tip H ho
    obtain ⟨p',q',r',d',U,hw⟩ := as_tip G ho'
    have h₁ := T.peel H
    have h₂ := U.peel G
    have ih := reconstruction _ _ (h₁.normal H) (h₂.normal G) (s.reduce H G h₁ h₂)
    exact lift_tip H G T U s.1 (hz.symm.trans hw) ih
  obtain ⟨u,hu,ht⟩ := H.visible (reaches.refl _ _)
  have he : N.root = u := by
    by_contra hn
    obtain ⟨v,e,_⟩ := ht.first hn
    exact has ⟨_,_,e⟩
  have hm : N.root ∈ M.X := s.1 ▸ (he.symm ▸ hu : N.root ∈ N.X)
  have hy : M.root = N.root := by
    by_contra hn
    obtain ⟨v,e,_⟩ := path.first (G.leaves _ hm) hn
    obtain ⟨w,F⟩ := G.binary e (by rintro ⟨i,j,h,_⟩; exact G.first i h)
    obtain ⟨l,hl,tl,hnl⟩ := F.left_leaf G (fun h => G.no_root e h rfl)
    have one (i : ℕ) (hi : i ∈ M.X) : i = N.root := by
      by_contra hi'
      obtain ⟨j,f,_⟩ := path.first (H.leaves _ (s.1.symm ▸ hi)) (Ne.symm hi')
      exact has ⟨_,_,f⟩
    obtain ⟨k,hk,t⟩ := G.visible ((G.rooted F.right).thenEdge F.right)
    exact hnl (((one k hk).trans (one l hl).symm) ▸ t.reach)
  refine ⟨Equiv.refl _,s.1,fun _ _ => rfl,hy.symm,?_⟩
  intro x y
  refine ⟨fun e => (has ⟨x,y,e⟩).elim,fun h => ?_⟩
  obtain ⟨_,e⟩ := reaches_root G h
  exact (G.terminal (hy.symm ▸ hm : M.root ∈ M.X) e).elim
termination_by N.X.card
decreasing_by
  · exact Finset.card_erase_lt_of_mem T.right
  · exact Finset.card_erase_lt_of_mem T.ret.leaf

end Net
end ComparableLadder
