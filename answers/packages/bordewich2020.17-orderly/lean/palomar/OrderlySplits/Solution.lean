module
public import OrderlySplits.Results
public section
namespace OrderlySplitsChallenge
open Finset
open scoped Classical
variable {α : Type*} [Fintype α] [DecidableEq α]
open OrderlySplits

theorem circuit (A B C D : Finset α) (hp : partition4 A B C D) :
    cut A + cut B + cut C + cut D = cut (A ∪ B) + cut (A ∪ C) + cut (B ∪ C) := by
  exact OrderlySplits.circuit A B C D hp

theorem corner_closed_circular (F : System α) (hp : proper F) (hi : independent F)
    (hc : cornerClosed F) : circular F := by
  exact OrderlySplits.corner_closed_circular F hp hi hc

theorem orderly_triples (F : System α) (hp : proper F) (hi : independent F)
    (ho : orderly F) : circular F ↔ ¬crossingTriple F := by
  exact OrderlySplits.orderly_triples F hp hi ho

theorem product_bound (F : System α) (hp : proper F) (hi : independent F) (ho : orderly F)
    (A B C D : Finset α) (h : partition4 A B C D) (present : pairings F A B C)
    (ab : A.card ≤ B.card) (bc : B.card ≤ C.card) (cd : C.card ≤ D.card) :
    A.card * D.card ≤ B.card * C.card := by
  exact OrderlySplits.product_bound F hp hi ho A B C D h present ab bc cd

theorem small_sides (F : System α) (hb : basis F) (large : 6 ≤ Fintype.card α)
    (h : ∀ A ∈ F, min A.card (univ \ A).card ≤ 2) : ¬orderly F := by
  exact OrderlySplits.small_sides F hb large h

theorem quartet_span (F : System α) (hb : basis F) (Q : Finset α) (q : Q.card = 4) :
    6 ≤ (restrictedTypes F Q).card := by
  exact OrderlySplits.quartet_span F hb Q q

theorem bad_quartet (F : System α) (hb : basis F) (large : 5 ≤ Fintype.card α)
    (ho : orderly F) (nc : ¬circular F) :
    ∃ Q : Finset α, Q.card = 4 ∧ (restrictedTypes F Q).card = 7 := by
  exact OrderlySplits.bad_quartet F hb large ho nc

theorem through_eleven (F : System α) (hb : basis F) (lo : 5 ≤ Fintype.card α)
    (hi : Fintype.card α ≤ 11) : orderly F ↔ circular F := by
  exact OrderlySplits.through_eleven F hb lo hi

theorem bounded_witness (F : System α) (pos : 0 < F.card) :
    ¬orderly F ↔ ∃ w : Finset α → ℕ, (∀ A ∈ F, w A ^ 2 ≤ F.card ^ F.card) ∧
      ¬inCone F (delta (weighted F (fun A => (w A : ℝ)))) := by
  exact OrderlySplits.bounded_witness F pos

theorem walsh_family (h : ℕ) (large : 2 ≤ h) :
    proper (characterCuts h) ∧ (characterCuts h).card = 2^h - 1 ∧
    independent (characterCuts h) ∧ orderly (characterCuts h) ∧ ¬circular (characterCuts h) := by
  exact OrderlySplits.walsh_family h large

theorem full_classification (F : System α) (hb : basis F) : orderly F ↔ circular F :=
  OrderlySplits.full_classification F hb

theorem closure_test (F : System α) (hb : basis F) (lo : 5 ≤ Fintype.card α) :
    orderly F ↔ Closed F :=
  OrderlySplits.closure_test F hb lo

theorem balanced_triple (F : System α) (hi : independent F) (ho : orderly F)
    (A B C D : Finset α) (h : partition4 A B C D) (s : pairings F A B C) :
    A.card = B.card ∧ A.card = C.card ∧ A.card = D.card ∧
    ¬hasSide F A ∧ ¬hasSide F B ∧ ¬hasSide F C ∧ ¬hasSide F D :=
  OrderlySplits.balanced_triple F hi ho A B C D h s

theorem restriction_rank (F : System α) (hb : basis F) (Q : Finset α) :
    Nat.choose Q.card 2 ≤ (restrictedTypes F Q).card :=
  OrderlySplits.restriction_rank F hb Q

theorem rank_witness (F : System α) (pos : 0 < F.card)
    (w : Finset α → ℝ) (n : ∀ A ∈ F, 0 ≤ w A) :
    ∃ u : Finset α → ℕ, (∀ A ∈ F, u A ^ 2 ≤ F.card ^ F.card) ∧
      ∀ x y, strictSide (weighted F w) x y =
        strictSide (weighted F (fun A => (u A : ℝ))) x y :=
  OrderlySplits.rank_witness F pos w n

end OrderlySplitsChallenge
