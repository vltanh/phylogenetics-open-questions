module

public import HybridBudget.Board

set_option autoImplicit false

@[expose] public section

namespace HybridBudget

open Finset Relation

namespace Boards

variable {d n : ℕ} {b : Board d n} {X : Finset ℕ} {T : Table} {A : Fin d → Group}

lemma board_suffices {pairs groups outer inner}
    (h : Comb X T A) (ok : Safe b) (q : Design b pairs groups outer inner) :
    Feasible X T (d+1) (d+1) := by
  have m := h.1
  let f : Fin d × Fin 3 → ℕ := fun i => A i.1 i.2
  have inj : Function.Injective f := by
    rintro ⟨i,p⟩ ⟨j,t⟩ e
    change A i p = A j t at e
    have z : i = j := by_contra fun ne => m.diff ne p t e
    subst j
    exact Prod.ext rfl (m.inj _ e)
  let s : Fin d := ⟨0,m.2.1⟩
  let _ : Nonempty (Fin d × Fin 3) := ⟨s,0⟩
  let L (x) := b.tip (Function.invFun f x).1 (Function.invFun f x).2
  have l (i p) : L (A i p) = b.tip i p := by
    have w := Function.leftInverse_invFun inj (i,p)
    change Function.invFun f (A i p) = _ at w
    simp only [L,w]
  have g : Real (edge b) 0 L X := by
    refine ⟨ok.frame,fun _ _ => ok.paths _,?_,?_,?_⟩
    · intro x v u e
      have w := ok.2.2.2.1 (Function.invFun f x).1 (Function.invFun f x).2
      exact (card_pos.mpr (show (univ.filter (edge b (L x))).Nonempty from
          ⟨_,mem_filter.mpr ⟨mem_univ _,e⟩⟩)).ne w.1.symm
    · intro x _
      exact by_contra fun j => (ok.2.2.2.1 _ _).2 (lower (show Join (edge b) (L x) from j))
    intro x y u v z
    obtain ⟨i,p,rfl⟩ := m.cases u
    obtain ⟨j,t,rfl⟩ := m.cases v
    rw [l,l] at z
    obtain ⟨rfl,rfl⟩ := ok.2.2.2.2 _ _ _ _ z
    rfl
  refine realize g ⟨A s 0,m.leaf _ _⟩ m.1.1 ?_ (cap_of_mass ok.budget) ok.budget
  rintro ⟨x,y,z⟩ e
  obtain ⟨u,v,w,xy,xz,yz⟩ := m.1.1 _ e
  change x ∈ X at u
  change y ∈ X at v
  change z ∈ X at w
  obtain ⟨i,p,rfl⟩ := m.cases u
  obtain ⟨j,r,rfl⟩ := m.cases v
  obtain ⟨k,t,rfl⟩ := m.cases w
  have pick (a : Paint n) (g : check b a.1 a.2)
      (x : mark a.2 (b.tip i p)) (y : mark a.2 (b.tip j r)) (z : ¬mark a.2 (b.tip k t)) :
      Seen (edge b) L ⟨A i p,A j r,A k t⟩ := by
    apply Marker.seen ok.frame.dag (paints b g)
    · exact (l i p).symm ▸ x
    · exact (l j r).symm ▸ y
    exact (l k t).symm ▸ z
  by_cases ij : i = j
  · subst j
    by_cases ik : i = k
    · subst k
      obtain ⟨c,z⟩ := q.1 i t
      exact pick _ c ((z _).mpr (fun eq => xz (congrArg (A i) eq)))
        ((z _).mpr (fun eq => yz (congrArg (A i) eq))) (fun a => (z _).mp a rfl)
    obtain ⟨c,z⟩ := q.2.1 i k ik
    exact pick _ c (z _).1 (z _).1 (z _).2
  have e' : Demands T ⟨A i p,A j r,A k t⟩ := .inl e
  have ik : i ≠ k := by
    rintro rfl
    exact m.outer (Ne.symm ij) r ((m.sn i _ e').1 ⟨group_mem _ _,group_mem _ _⟩)
  have jk : j ≠ k := by
    rintro rfl
    exact m.outer ij p ((m.sn j _ e').2 ⟨group_mem _ _,group_mem _ _⟩)
  rcases h.2 _ _ _ ij ik jk _ _ _ e' with a|⟨a,c,d⟩
  · obtain ⟨g,z⟩ := q.2.2.1
    exact pick _ g ((z _ _).mpr (by omega)) ((z _ _).mpr (by omega))
      (fun r => (z _ _).mp r a)
  obtain ⟨g,z⟩ := q.2.2.2
  exact pick _ g ((z _ _).2 (by omega) c) ((z _ _).2 (by omega) d)
    ((z _ _).1 a)

end Boards

end HybridBudget
