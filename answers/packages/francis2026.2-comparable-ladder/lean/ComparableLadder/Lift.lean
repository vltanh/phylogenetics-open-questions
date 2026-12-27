module

public import ComparableLadder.Read

@[expose] public section

namespace ComparableLadder

namespace Net

variable {N M : Net} {f : ℕ ≃ ℕ} {x y z a b p q r d u v : ℕ}

theorem pin_four {s t i j : ℕ} (hiso : N.LabelIso M)
    (h₁ : N.blocked p ∧ N.blocked q ∧ N.blocked r ∧ N.blocked b)
    (h₂ : M.blocked s ∧ M.blocked t ∧ M.blocked i ∧ M.blocked j)
    (hp : p ≠ q ∧ p ≠ r ∧ q ≠ r ∧ p ≠ b ∧ q ≠ b ∧ r ≠ b)
    (hs : s ≠ t ∧ s ≠ i ∧ t ≠ i ∧ s ≠ j ∧ t ≠ j ∧ i ≠ j) :
    ∃ g, N.Relabel M g ∧ g p = s ∧ g q = t ∧ g r = i ∧ g b = j := by
  obtain ⟨_,hf⟩ := hiso
  obtain ⟨_,E,he,_⟩ := hf.pin h₁.1 h₂.1
  obtain ⟨_,F,hf',fix⟩ := E.pin h₁.2.1 h₂.2.1
  have he' := (fix p hp.1 (he.symm ▸ hs.1)).trans he
  obtain ⟨_,G,hg,fix'⟩ := F.pin h₁.2.2.1 h₂.2.2.1
  have he'' := (fix' p hp.2.1 (he'.symm ▸ hs.2.1)).trans he'
  have hf'' := (fix' q hp.2.2.1 (hf'.symm ▸ hs.2.2.1)).trans hf'
  obtain ⟨_,I,hi,keep⟩ := G.pin h₁.2.2.2 h₂.2.2.2
  exact ⟨_,I,(keep p hp.2.2.2.1 (he''.symm ▸ hs.2.2.2.1)).trans he'',
    (keep q hp.2.2.2.2.1 (hf''.symm ▸ hs.2.2.2.2.1)).trans hf'',
    (keep r hp.2.2.2.2.2 (hg.symm ▸ hs.2.2.2.2.2)).trans hg,hi⟩

private theorem item (e : f x = y) (z : ℕ) : f z = y ↔ z = x := by
  rw [← e,f.injective.eq_iff]

theorem lift_twig (H : N.normal) (G : M.normal) (T : N.Twig a b p) (U : M.Twig a b q)
    (hn : N.root ≠ p) (hm : M.root ≠ q) (hs : N.X = M.X)
    (h : (N.erase (plain p b) b).LabelIso (M.erase (plain q b) b)) :
    N.LabelIso M := by
  obtain ⟨_,E⟩ := h
  have hn' := T.peel H hn
  have hm' := U.peel G hm
  obtain ⟨_,F,hp,_⟩ := E.pin (hn'.dead (Or.inl rfl)) (hm'.dead (Or.inl rfl))
  obtain ⟨f,I,hb,fix⟩ := F.pin (hn'.dead (Or.inr rfl)) (hm'.dead (Or.inr rfl))
  have hfp := (fix p (Proof.parent_ne H T.fork.right)
    (hp.symm ▸ Proof.parent_ne G U.fork.right)).trans hp
  have hfix (x : ℕ) (hx : x ∈ N.X) : f x = x := by
    by_cases he : x = b
    · exact he.symm ▸ hb
    exact I.fixes x (Finset.mem_erase.mpr ⟨he,hx⟩)
  refine ⟨f,hs,hfix,I.start,?_⟩
  intro x y
  rw [T.read H hn,U.read G hm]
  have ea := hfix a T.left
  simp only [I.graph,item hfp,item ea,item hb,ea]

theorem Tip.distinct (H : N.normal) (T : N.Tip a b p q r d) :
    p ≠ q ∧ p ≠ r ∧ q ≠ r ∧ p ≠ b ∧ q ≠ b ∧ r ≠ b := by
  have ne (x y : ℕ) (e : N.edge x y) : x ≠ b :=
    fun h => outside H e (h.symm ▸ T.ret.leaf)
  exact ⟨T.ret.ne,Proof.parent_ne H T.ret.left,Proof.parent_ne H T.ret.right,
    ne _ _ T.ret.left,ne _ _ T.ret.right,Proof.parent_ne H T.ret.edge⟩

theorem Tip.inactive (H : N.normal) (T : N.Tip a b p q r d) :
    let K := N.erase (forkDrop p q r b) b
    K.blocked p ∧ K.blocked q ∧ K.blocked r ∧ K.blocked b := by
  have hp := T.peel H
  exact ⟨hp.dead (.inl rfl),hp.dead (.inr (.inl rfl)),hp.dead (.inr (.inr (.inl rfl))),
    hp.dead (.inr (.inr (.inr rfl)))⟩

theorem lift_tip {s t i j : ℕ} (H : N.normal) (G : M.normal)
    (T : N.Tip a b p q r d) (U : M.Tip a b s t i j)
    (hs : N.X = M.X) (hz : N.zone q = M.zone t)
    (h : (N.erase (forkDrop p q r b) b).LabelIso (M.erase (forkDrop s t i b) b)) :
    N.LabelIso M := by
  obtain ⟨f,I,hp,hq,hr,hb⟩ := pin_four h (T.inactive H) (U.inactive G)
    (T.distinct H) (U.distinct G)
  have hfix (x : ℕ) (hx : x ∈ N.X) : f x = x := by
    by_cases he : x = b
    · exact he.symm ▸ hb
    exact I.fixes x (Finset.mem_erase.mpr ⟨he,hx⟩)
  have hK := (U.peel G).normal G
  have hd : f d = j := by
    apply unique_head _ hK _ _ (I.clean (T.clear H)) (U.clear G)
    · rw [I.seen,T.zone H]
      obtain ⟨u,l,D⟩ := T.ret.flip.side H
      exact ⟨l,D.chosen H⟩
    rw [I.seen,T.zone H,U.zone G,hz]
  refine ⟨f,hs,hfix,I.start,?_⟩
  intro x y
  rw [T.read H,U.read G]
  have ea := hfix a T.left
  simp only [I.graph,item hp,item hq,item hr,item ea,item hb,item hd,ea,hd]

end Net
end ComparableLadder
