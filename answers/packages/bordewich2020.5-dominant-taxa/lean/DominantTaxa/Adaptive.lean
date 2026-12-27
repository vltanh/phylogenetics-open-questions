module
public import DominantTaxa.Barrier
@[expose] public noncomputable section
namespace DominantTaxa
open Finset Relation
open scoped Classical
variable {X Y V W B C D : Nodes} {a b c u v w x y z r s k : ℕ} {E F G : Arcs}
  {L : ℕ → ℕ} {P : Table} {H : ℕ → Prop}

theorem quotient_sub (h : C ⊆ X) (l : c ∈ C) : quotientSet X C c ⊆ X :=
  insert_subset (h l) sdiff_subset

theorem SN.cut (g : SN P X C) (h : Y ⊆ X) (i : C ⊆ Y) : SN P Y C :=
  ⟨g.1,i,fun _ l _ m _ j => g.2.2 _ l _ m _
    (mem_sdiff.mpr ⟨h (mem_sdiff.mp j).1,(mem_sdiff.mp j).2⟩)⟩

theorem Represents.cut (g : Represents P X C c) (h : Y ⊆ X) : Represents P Y C c :=
  ⟨g.1,fun _ i _ j _ l => g.2 _ i _ (mem_sdiff.mpr ⟨h (mem_sdiff.mp j).1,(mem_sdiff.mp j).2⟩)
    _ (mem_sdiff.mpr ⟨h (mem_sdiff.mp l).1,(mem_sdiff.mp l).2⟩)⟩

theorem factor_step {k x : ℕ} {P : Table} {X C : Nodes}
    (h : Dense P X) (g : SN P X C) (p : Represents P X C x) :
    feasible k P X ↔ feasible k P C ∧ feasible k P (quotientSet X C x) := by
  have i : (X \ C) ∪ C = X := sdiff_union_of_subset g.2.1
  refine ⟨fun y => ⟨y.restrict g.2.1,y.restrict (quotient_sub g.2.1 p.1)⟩,?_⟩
  rintro ⟨a,b⟩
  have := b.expand a sdiff_disjoint h i.subset g p
  rwa [i] at this

theorem recursive_obstruction {P : Table} {X : Nodes} {k w : ℕ}
    (h : Dense P X) (p : Width P w X) (n : ¬feasible k P X) :
    ∃ Y ⊆ X, Y.card ≤ w ∧ ¬feasible k P Y := by
  induction p with
  | leaf t => exact ⟨_,Subset.refl _,t,n⟩
  | @split X C c g p _ _ l r =>
    rw [factor_step h g p] at n
    by_cases m : feasible k P C
    · have sub := quotient_sub g.2.1 p.1
      obtain ⟨Y,i,j,t⟩ := r (h.on sub) (fun e => n ⟨m,e⟩)
      exact ⟨Y,i.trans sub,j,t⟩
    obtain ⟨Y,i,j,t⟩ := l (h.on g.2.1) m
    exact ⟨Y,i.trans g.2.1,j,t⟩

end DominantTaxa
