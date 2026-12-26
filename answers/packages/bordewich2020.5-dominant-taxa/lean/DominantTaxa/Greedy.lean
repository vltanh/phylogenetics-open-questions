module
public import DominantTaxa.Nested
@[expose] public noncomputable section
namespace DominantTaxa
open Finset Relation
open scoped Classical
variable {X Y V W B C D : Nodes} {a b c u v w x y z r s k : ℕ} {E F G : Arcs}
  {L : ℕ → ℕ} {P : Table} {H : ℕ → Prop}

theorem Width.project (m : Width P w X) (h : Dense P X)
    (t : SN P X D) (q : Represents P X D x) :
    Width P w D ∧ Width P w (quotientSet X D x) := by
  induction m generalizing D x with
  | leaf n =>
    exact ⟨.leaf ((card_le_card t.2.1).trans n),
      .leaf ((card_le_card (quotient_sub t.2.1 q.1)).trans n)⟩
  | @split X C c v p low high l r =>
    have a := quotient_sub v.2.1 p.1
    have b := quotient_sub t.2.1 q.1
    rcases v.laminar t h with z|z|z
    · have y := disjoint_quotient z.symm t.2.1 c
      obtain ⟨f,g⟩ := r (h.on a) (t.cut a y) (q.cut a)
      rw [disjoint_switch z p.1 q.1] at g
      exact ⟨f,.split (v.cut b (disjoint_quotient z v.2.1 x)) (p.cut b) low g⟩
    · obtain ⟨o,j,n⟩ := nested_split z p t q
      obtain ⟨f,g⟩ := r (h.on a) o j
      rw [n] at g
      exact ⟨.split (v.cut t.2.1 z) (p.cut t.2.1) low f,
        g.exchange h t.2.1 (nested_rep z p q) q⟩
    obtain ⟨o,j,n⟩ := nested_split z q v p
    obtain ⟨f,g⟩ := l (h.on v.2.1) (t.cut v.2.1 z) (q.cut v.2.1)
    refine ⟨f,.split o j g ?_⟩
    rw [n]
    exact high.exchange h v.2.1 p (nested_rep z q p)

theorem greedy_width {P : Table} {X C : Nodes} {w x : ℕ}
    (h : Dense P X) (g : SN P X C) (p : Represents P X C x) :
    Width P w X ↔ Width P w C ∧ Width P w (quotientSet X C x) :=
  ⟨fun t => t.project h g p,fun t => .split g p t.1 t.2⟩

end DominantTaxa
