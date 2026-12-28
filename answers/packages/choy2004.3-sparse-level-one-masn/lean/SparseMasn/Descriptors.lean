module

public import SparseMasn.Splits

@[expose] public section

open Finset
open scoped BigOperators Classical
noncomputable section

namespace SparseMasn

variable {n v w : ℕ} {N : Network n v}

namespace Network

variable {a b c h g x y s t : Fin v} {l m r q : List (Fin v)}

variable {p p' : Fin v → Fin v} {A B : Set (Fin v)} {T U : Tree n}
    {k : Finset (Fin n)} {i j : Fin n} {z : Fin v} {τ : Option (Fin v)}

variable {u i₁ i₂ : State v}


variable (d : N.Valid) (lev : N.BlockLevelOne)

include d lev

theorem move_local :
    N.states.Edge u i₁ ↔ N.Live u ∧ N.Live i₁ ∧ N.Edge u.1 i₁.1 ∧
      (u.2 = true → ∀ h, N.ArmTarget u.1 h →
        i₁.1 ≠ h ∧ (N.ArmTarget i₁.1 h → i₁.2 = true)) := by
  rw [move_iff]
  constructor
  · rintro ⟨lu,li,e,r⟩
    refine ⟨lu,li,e,?_⟩
    intro m h g
    have t := ((area_trim d lev m g).mp (r (area_self d lev _))).2
    refine ⟨fun eq => t (.inl eq.symm),?_⟩
    intro a
    by_contra bad
    have b : i₁.2 = false := by simpa using bad
    have k := r ((area_full b).mpr a.below)
    exact ((area_trim d lev m g).mp k).2 (.refl _)
  · rintro ⟨lu,li,e,r⟩
    refine ⟨lu,li,e,?_⟩
    intro y hy
    have z : N.Below i₁.1 y := hy.1
    refine ⟨(Reaches.edge e).trans z,?_⟩
    intro m h g
    obtain ⟨ne,t⟩ := r m h g
    by_cases k : N.Below i₁.1 h
    · have a := g.child d lev e k ne
      exact hy.2 (t a) _ a
    · have reach : N.Below h y → N.Below h i₁.1 := by
        apply Reaches.induct z (P := fun i => ¬N.Below i h → N.Below h y → N.Below h i) _ _ k
        · exact fun _ e => e
        · intro i j e' ih m z
          have bad : ¬N.Below j h := fun r => m ((Reaches.edge e').trans r)
          exact bypass d lev g.1 e' (fun v => bad (.inl v)) (ih bad z)
      exact fun p => g.before d lev (bypass d lev g.1 e ne (reach p))

theorem Gall.child_below (p : N.Gall s h l m) (e : N.Edge s a) : N.Below a h :=
  (p.in_arm d lev e).elim Or.inl ArmTarget.below

theorem Gall.trimmed (p : N.Gall s h l m) (e : N.Edge s i₁.1) (lf : N.Live i₁)
    (t : i₁.2 = true) : N.ArmTarget i₁.1 h := by
  rcases lf.cases with f|⟨_,_,k⟩
  · simp [f] at t
  · exact (p.in_arm d lev e).resolve_left
      (fun g => k.regular d lev (g.symm ▸ p.hybrid d))

theorem join_local :
    (i₁,i₂) ∈ N.states.join u ↔ N.states.Edge u i₁ ∧ N.states.Edge u i₂ ∧
      i₁.1 ≠ i₂.1 ∧ (N.Split u.1 → i₁.2 = true ∨ i₂.2 = true) := by
  rw [pair_iff,move_iff,move_iff]
  constructor
  · rintro ⟨i,j,ne,r⟩
    refine ⟨i,j,ne,?_⟩
    rintro ⟨h,l,m,p⟩
    by_contra bad
    simp only [not_or,Bool.not_eq_true] at bad
    exact Set.disjoint_left.mp r
      ((area_full bad.1).mpr (p.child_below d lev i.2.2.1))
      ((area_full bad.2).mpr (p.child_below d lev j.2.2.1))
  · rintro ⟨i,j,ne,r⟩
    refine ⟨i,j,ne,Set.disjoint_left.mpr ?_⟩
    intro y a b
    obtain ⟨h,l,m,p,k⟩ := gall_below d i.2.2.1 j.2.2.1 ne a.1 b.1
    rcases r ⟨h,l,m,p⟩ with v|v
    · exact a.2 v _ (p.trimmed d lev i.2.2.1 i.2.1 v) k
    · exact b.2 v _ (p.trimmed d lev j.2.2.1 j.2.1 v) k

omit lev in
theorem moves_bounded (u : State v) :
    (N.states.descend u).Nodup ∧ (N.states.descend u).length ≤ 4 := by
  refine ⟨nodup_toList _,?_⟩
  have su : univ.filter (N.Move u) ⊆ (N.children u.1).toFinset ×ˢ (univ : Finset Bool) :=
    fun _ i => mem_product.mpr
      ⟨List.mem_toFinset.mpr (mem_filter.mp i).2.2.2.1,mem_univ _⟩
  have k := card_le_card su
  simp only [card_product,card_univ,Fintype.card_bool,
    List.toFinset_card_of_nodup (d.1 u.1).1] at k
  simp only [states,length_toList]
  have p := (d.1 u.1).2
  omega

omit lev in
theorem joins_bounded (u : State v) : (N.states.join u).length ≤ 16 := by
  have su : univ.filter (fun a : State v × State v => N.Pair u a.1 a.2) ⊆
      univ.filter (N.Move u) ×ˢ univ.filter (N.Move u) :=
    fun _ i => mem_product.mpr
      ⟨mem_filter.mpr ⟨mem_univ _,(mem_filter.mp i).2.1⟩,
        mem_filter.mpr ⟨mem_univ _,(mem_filter.mp i).2.2.1⟩⟩
  have k := (moves_bounded d u).2
  simp only [states,length_toList] at k ⊢
  exact le_trans (card_le_card su) (by rw [card_product];exact Nat.mul_le_mul k k)

end Network

end SparseMasn
