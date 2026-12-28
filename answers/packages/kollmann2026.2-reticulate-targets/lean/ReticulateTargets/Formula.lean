module

public import ReticulateTargets.Graft

set_option autoImplicit false

@[expose] public section

namespace ReticulateTargets
open Finset Relation

noncomputable section

open scoped Classical

open Network

lemma representation (N : Network) (h : LevelOne N) (s : ShortArms N) :
    ∃ P : Shape, P.vertices.Nodup ∧ P.Short ∧ P.graph = N := by
  revert s
  apply level_induction h
  · intro M l a sh
    rcases a.cases l with t|⟨v,g⟩
    · rcases a.tree_form t with ⟨x,rfl⟩|⟨σ,rfl⟩
      · exact ⟨.tip x,by simp [Shape.vertices],trivial,rfl⟩
      refine ⟨.fork (σ 0) (.tip (σ 1)) (.tip (σ 2)),?_,?_,?_⟩
      · simp [Shape.vertices]
      · simp [Shape.Short]
      simp [Shape.graph,Shape.root,Shape.edges,ren,F,fork,act]
    rcases g.short_form sh with ⟨_,σ,rfl⟩|⟨_,σ,rfl⟩
    · refine ⟨.triangle (σ 0) (σ 1) (σ 2) (.tip (σ 3)) (.tip (σ 4)),?_,?_,?_⟩
      · simp [Shape.vertices]
      · simp [Shape.Short]
      simp [Shape.graph,Shape.root,Shape.edges,ren,C,triangle,act]
    refine ⟨.diamond (σ 0) (σ 1) (σ 2) (σ 3) (.tip (σ 4)) (.tip (σ 5)) (.tip (σ 6)),?_,?_,?_⟩
    · simp [Shape.vertices]
    · simp [Shape.Short]
    simp [Shape.graph,Shape.root,Shape.edges,ren,D,diamond,act]
  intro B H l b k _ _ ib ik s
  obtain ⟨u,v⟩ := (l.short_iff b.1 k.1).mp s
  obtain ⟨P,d,p,rfl⟩ := ib u
  obtain ⟨Q,e,q,rfl⟩ := ik v
  obtain ⟨n,j⟩ := Shape.grafted d e l
  exact ⟨_,n,Shape.hang_short p q,j⟩

namespace Proof

/-- Block representation and optima for the short-arm graph class (`thm:formula`). -/
theorem level_one_values (N : Network) (h : LevelOne N) (s : ShortArms N) :
    ∃ P : Shape, P.vertices.Nodup ∧ P.Short ∧ P.graph = N ∧
      Optimal N true false P.survivalCost ∧ Optimal N false false P.ordinaryCost := by
  obtain ⟨P,n,d,rfl⟩ := representation N h s
  exact ⟨P,n,d,rfl,short_shape_values P n d⟩

/-- Equivalence of the target families (`thm:targets`). -/
theorem level_one_families (N : Network) (h : LevelOne N) (q : Family)
    (F : Finset (List Pair)) (s tc : Bool) : N.Covers q F s tc ↔ Cover N F s tc := by
  refine ⟨fun r => ⟨r.1,?_⟩,fun c => ⟨c.1,fun T t _ => c.2 T t⟩⟩
  intro T t
  apply r.2 T t
  obtain ⟨_,child,S,m,_⟩ := level_one_targets_tree_child N T h t
  cases q with
  | all => trivial
  | orchard => exact ⟨S,m⟩
  | treeChild => exact child

end Proof

end
end ReticulateTargets
