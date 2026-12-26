module
public import OrderlySplits.Order
@[expose] public noncomputable section
namespace OrderlySplits
open scoped Classical
open Finset

variable {α : Type*} [Fintype α] [DecidableEq α]
  {F : System α} {A B C D S T U : Finset α} {x y z : α}

abbrev Positions (α : Type*) [Fintype α] := α ≃ Fin (Fintype.card α)

def Frame (F : System α) (u : α) (p : Positions α) :=
  (∀ x, p u ≤ p x) ∧ ∀ ⦃S⦄, hasSide F S → u ∉ S → intervalIn p S

theorem circular.rotate (h : circular F) (u : α) : ∃ p, Frame F u p := by
  obtain ⟨p,c⟩ := h
  let f : α → ℕ := fun x =>
    if (p u).val ≤ (p x).val then (p x).val else (p x).val + Fintype.card α
  have i : Function.Injective f := by
    intro x y e
    apply p.injective
    unfold f at e
    split_ifs at e <;> omega
  obtain ⟨q,b⟩ := orderBy f i
  refine ⟨q,fun x => ?_,?_⟩
  · rw [b]
    unfold f
    split_ifs <;> omega
  intro S s n
  have j : intervalIn p S ∨ intervalIn p Sᶜ := by
    rcases s with s|s
    · exact c S s
    have v : intervalIn p Sᶜ ∨ intervalIn p Sᶜᶜ := c _ s
    rw [compl_compl] at v
    exact v.symm
  intro x m z k y d e
  rw [b] at d e
  unfold f at d e
  by_contra l
  rcases j with j|j
  · have a : ¬(p x ≤ p y ∧ p y ≤ p z) := fun h => l (j _ m _ k _ h.1 h.2)
    have g : ¬(p z ≤ p u ∧ p u ≤ p x) := fun h => n (j _ k _ m _ h.1 h.2)
    split_ifs at d e <;> omega
  have r := mem_compl.mpr n
  have t := mem_compl.mpr l
  have a : ¬(p u ≤ p x ∧ p x ≤ p y) := fun h => mem_compl.mp (j _ r _ t _ h.1 h.2) m
  have g : ¬(p y ≤ p z ∧ p z ≤ p u) := fun h => mem_compl.mp (j _ t _ r _ h.1 h.2) k
  split_ifs at d e <;> omega

theorem circular.no_triple (h : circular F) : ¬crossingTriple F := by
  rintro ⟨A,B,C,D,p,s,t,u⟩
  obtain ⟨a,i⟩ := p.1
  obtain ⟨b,j⟩ := p.2.1
  obtain ⟨c,k⟩ := p.2.2.1
  obtain ⟨d,l⟩ := p.2.2.2.1
  obtain ⟨q,_,r⟩ := h.rotate a
  have x := s.other
  have y := t.other
  rw [part_compl p] at x
  rw [part_compl (part_swap p)] at y
  have info := part_unique p i
  have z := @r _ u (by simp [info.1,info.2.1])
  have v := @r _ x (by simp [info.2.1,info.2.2])
  have w := @r _ y (by simp [info.1,info.2.2])
  have avoid {S : Finset α} (f : intervalIn q S) {x y z : α}
      (g : x ∈ S) (m : y ∈ S) (n : z ∉ S) :
      ¬(q x ≤ q z ∧ q z ≤ q y) ∧ ¬(q y ≤ q z ∧ q z ≤ q x) :=
    ⟨fun e => n (f _ g _ m _ e.1 e.2),fun e => n (f _ m _ g _ e.1 e.2)⟩
  have := avoid z (mem_union_left _ j) (mem_union_right _ k) (show d ∉ B ∪ C by
    have := parts p d;rw [mem_union];tauto)
  have := avoid v (mem_union_left _ k) (mem_union_right _ l) (show b ∉ C ∪ D by
    have := parts p b;rw [mem_union];tauto)
  have := avoid w (mem_union_left _ j) (mem_union_right _ l) (show c ∉ B ∪ D by
    have := parts p c;rw [mem_union];tauto)
  omega

end OrderlySplits
