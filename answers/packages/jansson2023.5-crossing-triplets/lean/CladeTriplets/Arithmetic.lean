module
public import CladeTriplets.Work
@[expose] public noncomputable section
namespace CladeTriplets
open scoped Classical
open Finset
variable {n : ℕ} {T S : Tree n} {U V A B H : Clade n} {a b c : Fin n}

theorem edge_sub (u : U ∈ edges T) : U ⊆ parent T U := by
  obtain ⟨v,t,_⟩ := edge_info u
  exact (ssubset_def.mp (sub_parent T (T.inhabited_nodes _ v) t)).1

theorem strip_arithmetic {n : ℕ} (T S : Tree n) (w : Fin n → ℚ)
    (U V : Clade n) (u : U ∈ edges T) (v : V ∈ edges S) :
    let P := parent T U
    let Q := parent S V
    let m := fun A B => quantity w (A ∩ B)
    strips T S w U V = pairWeight w (U ∩ V) * (m P Q - m U Q - m P V + m U V) ∧
    opposite T S w U V = m U V * (m U Q - m U V) * (m P V - m U V) := by
  dsimp only
  have e (A B C : Clade n) (s : B ⊆ C) :
      quantity w (A ∩ (C \ B)) = quantity w (A ∩ C) - quantity w (A ∩ B) := by
    simp only [← atoms,← sum_sub_distrib]
    apply sum_congr rfl
    intro a _
    by_cases p : a ∈ B
    · simp [atom,p,s p]
    simp [atom,p]
  have r := edge_sub u
  have t := edge_sub v
  constructor
  · unfold strips
    congr 1
    rw [e _ _ _ t,inter_comm _ (parent S V),inter_comm _ V,e _ _ _ r,e _ _ _ r]
    rw [inter_comm (parent S V) (parent T U),inter_comm (parent S V) U,inter_comm V (parent T U),
      inter_comm V U]
    ring
  unfold opposite
  rw [e _ _ _ t,e _ _ _ r,inter_comm V (parent T U),inter_comm V U]

end CladeTriplets
