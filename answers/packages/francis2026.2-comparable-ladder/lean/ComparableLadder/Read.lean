module

public import ComparableLadder.Iso

@[expose] public section

namespace ComparableLadder

namespace Net

variable {N M : Net} {f : ℕ ≃ ℕ} {x y z a b p q r d u v : ℕ}

theorem Peel.at_old {D : Set ℕ} (_h : N.Peel D b) (hy : y ∉ D)
    (h : ∀ i, N.edge i y → i ∉ D) :
    N.edge x y ↔ (N.erase D b).edge x y := by
  refine ⟨fun e => skip (h x e) hy e,?_⟩
  rintro ⟨_,_,i,e,rfl|⟨hi,f⟩⟩
  · exact e
  exact (h i f hi).elim

theorem Peel.at_splice {D : Set ℕ} (h : N.Peel D b) (hp : p ∈ D) (ha : a ∉ D)
    (e : N.edge p a) :
    N.edge x p ↔ (N.erase D b).edge x a := by
  have hd := h.frontier hp ha e
  refine ⟨fun f => bypass (hd.2.2.1 x f) hp ha f e,?_⟩
  rintro ⟨hx,_,i,g,rfl|⟨_,f⟩⟩
  · exact (hx ((parent_eq hd.2.1.1 e g) ▸ hp)).elim
  exact (parent_eq hd.2.1.1 f e) ▸ g

theorem to_unique (e : N.edge u y) (h : ¬ N.retic y) : N.edge x y ↔ x = u :=
  ⟨fun f => parent_eq h f e,fun g => g.symm ▸ e⟩

theorem Twig.read (H : N.normal) (T : N.Twig a b p) (hn : N.root ≠ p) (x y : ℕ) :
    N.edge x y ↔
      if y = a then x = p else if y = b then x = p else if y = p then
      (N.erase (plain p b) b).edge x a else (N.erase (plain p b) b).edge x y := by
  split
  next h =>
    subst y
    exact to_unique T.fork.left (H.noLeafRetic _ T.left)
  next ha =>
    split
    next h =>
      subst y
      exact to_unique T.fork.right (H.noLeafRetic _ T.right)
    next hb =>
      split
      next h =>
        subst y
        exact (T.peel H hn).at_splice (Or.inl rfl) (T.a_live H) T.fork.left
      next hp =>
        apply (T.peel H hn).at_old (by simp [plain,hp,hb])
        rintro i e hi
        simp only [plain,Set.mem_insert_iff,Set.mem_singleton_iff] at hi
        rcases hi with rfl|rfl
        · exact (T.fork.only _ e).elim ha hb
        exact H.terminal T.right e

namespace Tip
variable (H : N.normal) (T : N.Tip a b p q r d)
include T H

theorem read (x y : ℕ) :
    N.edge x y ↔ if y = a then x = p else if y = d then x = q else
      if y = b then x = r else if y = r then x = p ∨ x = q else
      if y = p then (N.erase (forkDrop p q r b) b).edge x a else
      if y = q then (N.erase (forkDrop p q r b) b).edge x d else
      (N.erase (forkDrop p q r b) b).edge x y := by
  have h := T.peel H
  by_cases ha : y = a
  · subst y
    rw [ite_eq_left rfl]
    exact to_unique T.one.left (H.noLeafRetic _ T.left)
  rw [ite_eq_right ha]
  by_cases hd : y = d
  · subst y
    rw [ite_eq_left rfl]
    exact to_unique T.two.left (H.child T.two T.ret.isRetic)
  rw [ite_eq_right hd]
  by_cases hb : y = b
  · subst y
    rw [ite_eq_left rfl]
    exact to_unique T.ret.edge (H.noLeafRetic _ T.ret.leaf)
  rw [ite_eq_right hb]
  by_cases hr : y = r
  · subst y
    rw [ite_eq_left rfl]
    exact ⟨H.parents T.ret.left T.ret.right T.ret.ne _,
      fun h => h.elim (fun e => e.symm ▸ T.ret.left) (fun e => e.symm ▸ T.ret.right)⟩
  rw [ite_eq_right hr]
  by_cases hp : y = p
  · subst y
    rw [ite_eq_left rfl]
    exact h.at_splice (.inl rfl) (T.a_live H) T.one.left
  rw [ite_eq_right hp]
  by_cases hq : y = q
  · subst y
    rw [ite_eq_left rfl]
    exact h.at_splice (.inr (.inl rfl)) (T.d_live H) T.two.left
  rw [ite_eq_right hq]
  apply h.at_old (by simp [forkDrop,hp,hq,hr,hb])
  rintro i e hi
  simp only [forkDrop,Set.mem_insert_iff,Set.mem_singleton_iff] at hi
  rcases hi with rfl|rfl|rfl|rfl
  · exact (T.one.only _ e).elim ha hr
  · exact (T.two.only _ e).elim hd hr
  · exact hb (H.single T.ret.isRetic e T.ret.edge)
  exact H.terminal T.ret.leaf e

theorem zone : (N.erase (forkDrop p q r b) b).zone d = N.zone q := by
  have h := T.peel H
  ext i
  rw [zone_iff,zone_iff]
  constructor
  · rintro ⟨hx,hv⟩
    refine ⟨(Finset.mem_erase.mp hx).2,?_⟩
    have hy := (h.visible_iff (T.d_live H) (h.kept hx)).mp hv
    exact Proof.visible_sub (Proof.dominates H (tree.edge T.two.left
      (H.child T.two T.ret.isRetic))) hy
  rintro ⟨hx,hv⟩
  have hn : i ≠ b := fun he => T.ret.flip.excluded H (he ▸ hv)
  have hi : i ∈ (N.erase (forkDrop p q r b) b).X := Finset.mem_erase.mpr ⟨hn,hx⟩
  refine ⟨hi,(h.visible_iff (T.d_live H) (h.kept hi)).mpr ?_⟩
  intro U hU
  have hp := (Proof.touch hU hv).2
  obtain ⟨u,f,hp'⟩ := hp.first (fun he => H.terminal (he.symm ▸ hx : q ∈ N.X) T.ret.right)
  rcases T.two.only u f with hu|hu
  · exact hu ▸ hp'.start
  exact (hn (T.ret.ends H (hu ▸ hp' : N.path U r i) hx).symm).elim

theorem clear : (N.erase (forkDrop p q r b) b).Clear d := by
  have h := T.peel H
  have hv := clean_head _ H _ _ _ _ _ T.ret.flip T.two
  refine ⟨fun hr => hv.1 (h.old_retic hr),?_⟩
  intro v e hr
  exact hv.2 _ (h.same_edge e (h.old_retic hr)) (h.old_retic hr)

end Tip
end Net
end ComparableLadder
