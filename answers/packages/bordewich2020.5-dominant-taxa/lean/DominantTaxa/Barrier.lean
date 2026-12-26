module
public import DominantTaxa.Gall
@[expose] public noncomputable section
namespace DominantTaxa
open Finset Relation
open scoped Classical
variable {X Y V W B C D : Nodes} {a b c u v w x y z r s k : ℕ} {E F G : Arcs}
  {L : ℕ → ℕ} {P : Table} {H : ℕ → Prop}

variable {n : ℕ}

theorem gall_prime (h : 3 ≤ n) (v : SN (gall n) (range n) C) :
    C = range n ∨ C.card = 1 := by
  by_cases p : 1 < C.card
  case neg =>
    have := card_pos.mpr v.1
    exact .inr (by omega)
  obtain ⟨x,i,y,j,z⟩ := one_lt_card.mp p
  have f : ∃ a ∈ C, ∃ b ∈ C, a < b :=
    (lt_or_gt_of_ne z).elim (fun t => ⟨_,i,_,j,t⟩) (fun t => ⟨_,j,_,i,t⟩)
  obtain ⟨a,l,b,m,t⟩ := f
  have u := mem_range.mp (v.2.1 m)
  have top : n-1 ∈ C := by
    by_contra o
    have g : b ≠ n-1 := fun e => o (e ▸ m)
    exact v.2.2 b m a l (n-1) (mem_sdiff.mpr ⟨mem_range.mpr (by omega),o⟩)
      (by unfold gall;omega)
  left
  apply Subset.antisymm v.2.1
  intro w s
  by_contra k
  have a' : w ≠ a := fun e => k (e.symm ▸ l)
  have b' : w ≠ n-1 := fun e => k (e.symm ▸ top)
  exact v.2.2 a l (n-1) top w (mem_sdiff.mpr ⟨s,k⟩) (by unfold gall;omega)

theorem gall_lower (h : 3 ≤ n) : ¬feasible 0 (gall n) (range n) := by
  intro t
  let X : Nodes := {0,1,n-1}
  have s : X ⊆ range n := by
    intro i j
    simp only [X,mem_insert,mem_singleton] at j
    exact mem_range.mpr (by omega)
  have n1 : (0 : ℕ) ≠ n-1 := by omega
  have n2 : 1 ≠ n-1 := by omega
  have m : X.card = 3 := by simp [X,n1,n2]
  have a := outgroup_bound m ((gall_dense n).on s) (t.restrict s)
  have i : 0 ∈ X := by simp [X]
  have j : 1 ∈ X := by simp [X]
  have l : n-1 ∈ X := by simp [X]
  have u : 0 ∈ outgroups (gall n) X :=
    mem_filter.mpr ⟨i,1,j,n-1,l,by unfold gall;omega⟩
  have v : n-1 ∈ outgroups (gall n) X :=
    mem_filter.mpr ⟨l,0,i,1,j,by unfold gall;omega⟩
  exact n1 (card_le_one.mp a _ u _ v)

theorem unbounded_at_one (n : ℕ) (hn : 3 ≤ n) :
    ∃ (P : Table) (X : Finset ℕ), X.card = n ∧ Dense P X ∧
      feasible 1 P X ∧ ¬ feasible 0 P X ∧
      ∀ C, SN P X C → C = X ∨ C.card = 1 :=
  ⟨gall n,range n,card_range _,gall_dense _,gall_network hn,gall_lower hn,fun _ => gall_prime hn⟩

end DominantTaxa
