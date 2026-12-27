module
public import OrderlySplits.Refine
@[expose] public noncomputable section
namespace OrderlySplits
open scoped Classical
open Finset

variable {α : Type*} [Fintype α] [DecidableEq α]
  {F : System α} {A B C D S T U : Finset α} {x y z : α}

theorem corner_closed_circular (F : System α) (_hp : proper F) (hi : independent F)
    (hc : cornerClosed F) : circular F := by
  cases isEmpty_or_nonempty α with
  | inl _ =>
    refine ⟨Fintype.equivFin α,fun _ _ => Or.inl ?_⟩
    intro u;exact isEmptyElim u
  | inr e =>
    obtain ⟨u⟩ := e
    let X := ({u} : Finset α)ᶜ
    have k : X ≠ univ := by
      intro g
      have : u ∈ X := by rw [g];simp
      simp [X] at this
    obtain ⟨q,j⟩ := order_subset hc hi X k
    let d : α → ℕ := fun z => if z ∈ X then 1 else 0
    obtain ⟨p,f⟩ := refine_positions d (fun _ => q)
    have i {S} (s : hasSide F S) (n : u ∉ S) : intervalIn p S := by
      have t : S ⊆ X := by
        intro z g;simp only [X,mem_compl,mem_singleton];grind
      intro a l c m b v w
      have r : d a = 1 := by simp [d,t l]
      have y : d c = 1 := by simp [d,t m]
      have g := (f _ _ v).1
      have h := (f _ _ w).1
      have z : d b = 1 := by omega
      have o : b ∈ X := by simpa [d] using z
      exact j s t _ l _ m _ o ((f _ _ v).2 1 r z) ((f _ _ w).2 1 z y)
    refine ⟨p,?_⟩
    intro S l
    have s : hasSide F S := .inl l
    by_cases h : u ∈ S
    · exact Or.inr (i s.other (by simp [h]))
    exact Or.inl (i s h)

theorem orderly_triples (F : System α) (hp : proper F) (hi : independent F)
    (ho : orderly F) : circular F ↔ ¬crossingTriple F := by
  refine ⟨circular.no_triple,?_⟩
  intro k
  apply corner_closed_circular F hp hi
  intro A B C D h s t
  exact corners_of_missing ho.closed h s t fun u => k ⟨A,B,C,D,h,s,t,u⟩

end OrderlySplits
