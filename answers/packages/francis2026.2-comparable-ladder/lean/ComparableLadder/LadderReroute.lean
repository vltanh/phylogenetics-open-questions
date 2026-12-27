module

public import ComparableLadder.LadderBranches

@[expose] public section

namespace ComparableLadder

namespace Net

variable {N : Net} {a b c d x y z p q r t u v w : ℕ} {S T : Set ℕ}


variable {g l : ℕ}

lemma ladder.exit_arc (hl : N.ladder b p r) (hn : N.normal)
    (ht : N.path S p t) (hb : N.path Sᶜ w b) (hft : ¬ N.tree p t) :
    ∃ l, N.reaches r l ∧ ¬ N.reaches w l ∧ N.path S l t := by
  induction hl with
  | @bottom p r e _ =>
    obtain ⟨u,f,k⟩ := ht.first (fun he => hft (he ▸ Net.tree.refl))
    rcases e.only _ f with hu|hu
    · subst u
      exact False.elim (hb.last k.start)
    · subst u
      have hw : N.tree b w := forced_branch Net.tree.refl e.left (hn.child e ‹N.retic r›) hb ht.start
      exact ⟨r,reaches.refl _ _,fun he => hn.fresh e.right e.left e.ne (hw.reach.trans he),k⟩
  | @extend p q r s e hr low order ih =>
    obtain ⟨u,f,k⟩ := ht.first (fun he => hft (he ▸ Net.tree.refl))
    rcases e.only _ f with hu|hu
    · subst u
      have hqt : ¬ N.tree q t := fun h => hft ((Net.tree.edge e.left (hn.child e hr)).trans h)
      obtain ⟨l,hs,hw,hy⟩ := ih k hqt
      exact ⟨l,order.trans hs,hw,hy⟩
    · subst u
      have hw := forced_branch (low.tree hn) e.left (hn.child e hr) hb ht.start
      exact ⟨r,reaches.refl _ _,fun he => hn.fresh e.right e.left e.ne (hw.reach.trans he),k⟩

lemma ladder.reroute (hl : N.ladder b p r) (hn : N.normal)
    (e : N.pair g p d) (eq : N.edge q r) (hgq : ¬ N.reaches g q)
    (hdt : ¬ N.reaches d t) (hgt : ¬ N.tree g t)
    (h : N.displays a b t) :
    ∃ v : ℕ, ∃ T : Set ℕ, N.path T N.root t ∧
      N.path Tᶜ v a ∧ N.path Tᶜ v g := by
  obtain ⟨w,Y,hY,ha,hb,closed⟩ := h.paths
  have np : ¬ N.retic p := fun hp => hn.unstack hl.arc hp hl.retic
  have gp := Net.tree.edge e.left np
  have gb := gp.trans (hl.tree hn)
  by_cases hG : g ∈ Y
  · obtain ⟨u,f,k⟩ := (closed g hG).2.first (fun he => hgt (he ▸ Net.tree.refl))
    have hu := (e.only _ f).resolve_right (fun he => hdt (he ▸ k.reach))
    subst u
    have hpt : ¬ N.tree p t := fun ht => hgt (gp.trans ht)
    obtain ⟨l,hrl,hw,hy⟩ := hl.exit_arc hn k hb hpt
    have gpw := forced_branch (hl.tree hn) e.left np hb hG
    have gw := gp.reach.trans gpw.reach
    let T := {v | N.reaches v q ∨ (N.reaches r v ∧ N.reaches v l) ∨
      (v ∈ Y ∧ N.reaches l v)}
    have hu' : N.path T N.root q :=
      (hn.rooted eq).bound fun _ _ he => Or.inl he
    have hr : N.path T N.root r :=
      hu'.step eq (Or.inr (Or.inl ⟨reaches.refl _ _,hrl⟩))
    have hL : N.path T N.root l :=
      hr.trans (hrl.bound fun _ h1 h2 => Or.inr (Or.inl ⟨h1,h2⟩))
    have ht : N.path T N.root t :=
      hL.trans (hy.bound fun _ h1 _ => Or.inr (Or.inr ⟨h1.last,h1.reach⟩))
    have hw' : N.path Tᶜ g w := by
      apply gw.bound
      rintro v hv hv' (hvq | ⟨hrv,_⟩ | ⟨_,hlv⟩)
      · exact hgq (hv.trans hvq)
      · exact hl.outside hn (hrv.trans (hv'.trans hb.reach))
      · exact hl.outside hn (hrl.trans (hlv.trans (hv'.trans hb.reach)))
    refine ⟨g,T,ht,hw'.trans ?_,.refl hw'.start⟩
    apply ha.bound
    rintro v hv _ (hvq | ⟨_,hvl⟩ | ⟨hvY,_⟩)
    · exact hgq (gw.trans (hv.reach.trans hvq))
    · exact hw (hv.reach.trans hvl)
    · exact hv.last hvY
  · rcases gb.split hb with hw|hw
    · exact ⟨w,Y,hY,ha,hw⟩
    · have hw' := hw.avoid hn (fun v hv => (closed v hv).1) hG
      exact ⟨g,Y,hY,hw'.trans ha,.refl hG⟩

end Net

end ComparableLadder
