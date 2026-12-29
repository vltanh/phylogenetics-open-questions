module

public import StrandFibres.Root

@[expose] public section

noncomputable section
open scoped Classical BigOperators

namespace StrandFibres

variable {X ι : Type*} [Nonempty X] [Fintype ι]
variable {c : Equiv.Perm ι} {T U : Process X ι}

omit [Nonempty X] in
theorem serial_correspond (A B D E : Table ι) (ρ τ υ : Equiv.Perm ι)
    (hA : RowIndependent A) (h : Correspond A D ρ τ)
    (he : Correspond (serial A B) (serial D E) ρ υ) : Correspond B E τ υ := by
  intro i j
  have hh : (fun k => B k j) = (fun k => E (τ k) (υ j)) := by
    apply flow_columns hA
    intro r
    refine (he r j).trans ?_
    symm
    apply Fintype.sum_equiv τ
    intro k
    rw [h r k]
  exact congrFun hh i

theorem ancestor_eq (hT : Admissible c T) (C D : Set X)
    (hc : Node T.shape C) (hd : Branch T.shape D) (hs : D ⊆ C)
    (τ : Equiv.Perm ι) (he : ∀ i j, down T D i j = down T C i (τ j)) :
    D = C := by
  by_contra hn
  have key : Correspond (T.path C D) (identityTable ι) (Equiv.refl ι) τ := by
    apply serial_correspond (down T C) _ (down T C) _ (Equiv.refl ι) _ _
      (hT.valid_down C hc).1.2.1 (fun _ _ => rfl)
    rw [← hT.compose _ _ hc hd.node hs]
    intro i j
    simp [serial,flow,identityTable,he]
  obtain ⟨i,k,j,hik,hi,hk⟩ := hT.mix _ _ hc hd hs hn
  rw [key i j] at hi
  rw [key k j] at hk
  have hi' : i = τ j := by by_contra hn; exact hi (by simp [identityTable,hn])
  have hk' : k = τ j := by by_contra hn; exact hk (by simp [identityTable,hn])
  exact hik (hi'.trans hk'.symm)

theorem comparable_eq (hT : Admissible c T) (C D : Set X) (x : X)
    (hc : Branch T.shape C) (hd : Branch T.shape D) (hx : x ∈ C) (hy : x ∈ D)
    (τ : Equiv.Perm ι) (he : ∀ i j, down T D i j = down T C i (τ j)) :
    D = C := by
  have cmp : C ⊆ D ∨ D ⊆ C := by
    obtain ⟨a,b,rfl⟩ := hc.node
    obtain ⟨d,e,rfl⟩ := hd.node
    exact T.shape.nested a b d e x hx hy
  rcases cmp with h|h
  · exact (ancestor_eq hT D C hd.node hc h τ.symm
      (fun i j => by rw [he,Equiv.apply_symm_apply])).symm
  · exact ancestor_eq hT C D hc.node hd h τ he

theorem preserves_meet (hU : Admissible c U) (ρ : Equiv.Perm ι)
    (he : ∀ x y, x ≠ y → ∃ τ : Equiv.Perm ι,
        Correspond (down T (T.shape.common x y)) (down U (U.shape.common x y)) ρ τ)
    (x y z : X) (hxy : x ≠ y) (hxz : x ≠ z)
    (h : T.shape.common x y = T.shape.common x z) :
    U.shape.common x y = U.shape.common x z := by
  obtain ⟨τ,hτ⟩ := he x y hxy
  obtain ⟨υ,hυ⟩ := he x z hxz
  apply comparable_eq hU _ _ x ⟨x,z,hxz,rfl⟩ ⟨x,y,hxy,rfl⟩
    (U.shape.mem x z) (U.shape.mem x y) (τ.symm.trans υ)
  intro i j
  obtain ⟨r,rfl⟩ := ρ.surjective i
  obtain ⟨s,rfl⟩ := τ.surjective j
  rw [Equiv.trans_apply,Equiv.symm_apply_apply,← hτ r s,h,hυ r s]

theorem preserves_subset (hU : Admissible c U) (ρ : Equiv.Perm ι)
    (he : ∀ x y, x ≠ y → ∃ τ : Equiv.Perm ι,
        Correspond (down T (T.shape.common x y)) (down U (U.shape.common x y)) ρ τ)
    (x y : X) : T.shape.common x y ⊆ U.shape.common x y := by
  by_cases hxy : x = y
  · subst y
    rw [T.shape.tip,U.shape.tip]
  intro z hz
  by_cases hxz : x = z
  · subst z
    exact U.shape.mem x y
  by_cases hyz : y = z
  · subst z
    exact U.shape.mem_right x y
  rw [pair_clade] at hz ⊢
  rcases hz with hl|hr
  · exact Or.inl (preserves_meet hU ρ he x y z hxy hxz hl)
  · rw [T.shape.flip x y] at hr
    rw [U.shape.flip x y]
    exact Or.inr (preserves_meet hU ρ he y x z (Ne.symm hxy) hyz hr)

/-- `thm:topology` The pair and triple marginals identify every smallest clade. -/
theorem recover_topology (c : Equiv.Perm ι) (T U : Process X ι) (Z : Evidence X ι)
    (hT : Admissible c T) (hU : Admissible c U) (gT : Generates T Z) (gU : Generates U Z) :
    SameTopology T U := by
  obtain ⟨ρ,_,_,hρ⟩ := resolve_branches c T U Z hT hU gT gU
  obtain ⟨τ,_,_,hτ⟩ := resolve_branches c U T Z hU hT gU gT
  exact funext fun x => funext fun y =>
    Set.Subset.antisymm (preserves_subset hU ρ hρ x y) (preserves_subset hT τ hτ x y)

/-- `thm:paths` Comparable path matrices agree up to consistent node permutations. -/
theorem recover_channels (c : Equiv.Perm ι) (T U : Process X ι) (Z : Evidence X ι)
    (hT : Admissible c T) (hU : Admissible c U) (gT : Generates T Z) (gU : Generates U Z) :
    SameTopology T U ∧ ∃ ρ, Labelling T U ρ := by
  obtain ⟨τ,ht,ha,hb⟩ := resolve_branches c T U Z hT hU gT gU
  have h := recover_topology c T U Z hT hU gT gU
  have he : T.shape.common = U.shape.common := h
  have hh (C : Set X) : ∃ σ : Equiv.Perm ι,
      (Node T.shape C → Correspond (down T C) (down U C) τ σ) ∧
      (C = Set.univ → σ = τ) ∧ (∀ x, C = {x} → σ = Equiv.refl ι) := by
    by_cases hc : C = Set.univ
    · subst C
      refine ⟨τ,fun _ => ?_,fun _ => rfl,?_⟩
      · unfold down
        rw [hT.refl _ T.shape.whole,hU.refl _ U.shape.whole]
        intro i j
        simp [identityTable]
      · intro x hx
        exact False.elim (T.shape.distinct x x ((T.shape.tip x).trans hx.symm) rfl)
    by_cases hs : ∃ x, C = {x}
    · obtain ⟨x,rfl⟩ := hs
      exact ⟨Equiv.refl ι,fun _ => ha x,fun hu => False.elim (hc hu),fun _ _ => rfl⟩
    by_cases hC : Node T.shape C
    · obtain ⟨x,y,rfl⟩ := hC
      have hxy : x ≠ y := fun e => hs ⟨x,by rw [e,T.shape.tip]⟩
      obtain ⟨σ,hσ⟩ := hb x y hxy
      rw [← he] at hσ
      exact ⟨σ,fun _ => hσ,fun hu => False.elim (hc hu),fun x hx => False.elim (hs ⟨x,hx⟩)⟩
    exact ⟨Equiv.refl ι,fun hn => False.elim (hC hn),
      fun hu => False.elim (hc hu),fun _ _ => rfl⟩
  choose ρ hρ using hh
  refine ⟨h,ρ,fun x => (hρ _).2.2 x rfl,?_,?_⟩
  · intro i
    rw [(hρ _).2.1 rfl]
    exact (ht i).1
  · intro C D hc hd hs
    have hu : ∀ V, Node T.shape V → Node U.shape V := by
      intro V hv
      unfold Node at hv ⊢
      rwa [← he]
    exact serial_correspond (down T C) _ (down U C) _ τ _ _ (hT.valid_down _ hc).1.2.1
      ((hρ C).1 hc) (by
        rw [← hT.compose _ _ hc hd hs,← hU.compose _ _ (hu _ hc) (hu _ hd) hs]
        exact (hρ D).1 hd)

end StrandFibres
