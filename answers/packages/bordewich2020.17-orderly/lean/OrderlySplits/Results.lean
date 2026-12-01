module
public import OrderlySplits.Defs
public section
noncomputable section
open scoped Classical
namespace OrderlySplits
open Finset
variable {α : Type*} [Fintype α] [DecidableEq α]

theorem circuit (A B C D : Finset α) (hp : partition4 A B C D) :
    cut A + cut B + cut C + cut D = cut (A ∪ B) + cut (A ∪ C) + cut (B ∪ C) := by
  sorry

theorem corner_closed_circular (F : System α) (hp : proper F) (hi : independent F)
    (hc : cornerClosed F) : circular F := by
  sorry

theorem orderly_triples (F : System α) (hp : proper F) (hi : independent F)
    (ho : orderly F) : circular F ↔ ¬crossingTriple F := by
  sorry

theorem product_bound (F : System α) (hp : proper F) (hi : independent F) (ho : orderly F)
    (A B C D : Finset α) (h : partition4 A B C D) (present : pairings F A B C)
    (ab : A.card ≤ B.card) (bc : B.card ≤ C.card) (cd : C.card ≤ D.card) :
    A.card * D.card ≤ B.card * C.card := by
  sorry

theorem small_sides (F : System α) (hb : basis F) (large : 6 ≤ Fintype.card α)
    (h : ∀ A ∈ F, min A.card (univ \ A).card ≤ 2) : ¬orderly F := by
  sorry

theorem quartet_span (F : System α) (hb : basis F) (Q : Finset α) (q : Q.card = 4) :
    6 ≤ (restrictedTypes F Q).card := by
  sorry

theorem bad_quartet (F : System α) (hb : basis F) (large : 5 ≤ Fintype.card α)
    (ho : orderly F) (nc : ¬circular F) :
    ∃ Q : Finset α, Q.card = 4 ∧ (restrictedTypes F Q).card = 7 := by
  sorry

theorem through_eleven (F : System α) (hb : basis F) (lo : 5 ≤ Fintype.card α)
    (hi : Fintype.card α ≤ 11) : orderly F ↔ circular F := by
  sorry

theorem bounded_witness (F : System α) (pos : 0 < F.card) :
    ¬orderly F ↔ ∃ w : Finset α → ℕ, (∀ A ∈ F, w A ^ 2 ≤ F.card ^ F.card) ∧
      ¬inCone F (delta (weighted F (fun A => (w A : ℝ)))) := by
  sorry

theorem walsh_family (h : ℕ) (large : 2 ≤ h) :
    proper (characterCuts h) ∧ (characterCuts h).card = 2^h - 1 ∧
    independent (characterCuts h) ∧ orderly (characterCuts h) ∧ ¬circular (characterCuts h) := by
  sorry

end OrderlySplits
