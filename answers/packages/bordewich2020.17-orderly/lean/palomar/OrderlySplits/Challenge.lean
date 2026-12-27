module
public import Mathlib
@[expose] public section
-- BEGIN SHARED DEFINITIONS
noncomputable section
open scoped Classical
namespace OrderlySplits
open Finset
variable {α : Type*} [Fintype α] [DecidableEq α]
abbrev System (α : Type*) := Finset (Finset α)
def cut (A : Finset α) (x y : α) : ℝ :=
  if (x ∈ A) ↔ (y ∈ A) then 0 else 1
def hasSide (F : System α) (A : Finset α) : Prop := A ∈ F ∨ univ \ A ∈ F
def proper (F : System α) : Prop := ∀ A ∈ F, A.Nonempty ∧ A ≠ univ
def weighted (F : System α) (w : Finset α → ℝ) (x y : α) : ℝ :=
  ∑ A ∈ F, w A * cut A x y
def inCone (F : System α) (D : α → α → ℝ) : Prop :=
  ∃ w : Finset α → ℝ, (∀ A ∈ F, 0 ≤ w A) ∧ D = weighted F w
def strictSide (D : α → α → ℝ) (u v : α) : Finset α :=
  univ.filter fun x => D x u < D x v
def delta (D : α → α → ℝ) (x y : α) : ℝ :=
  ∑ u : α, ∑ v ∈ univ.erase u, cut (strictSide D u v) x y
def orderly (F : System α) : Prop := ∀ D, inCone F D → inCone F (delta D)
def independent (F : System α) : Prop :=
  LinearIndependent ℝ (fun A : {A : Finset α // A ∈ F} => cut A.val)
def basis (F : System α) : Prop :=
  proper F ∧ independent F ∧ F.card = Nat.choose (Fintype.card α) 2
def intervalIn (p : α ≃ Fin (Fintype.card α)) (A : Finset α) : Prop :=
  ∀ a ∈ A, ∀ c ∈ A, ∀ b, p a ≤ p b → p b ≤ p c → b ∈ A
def circular (F : System α) : Prop :=
  ∃ p : α ≃ Fin (Fintype.card α), ∀ A ∈ F, intervalIn p A ∨ intervalIn p (univ \ A)
def partition4 (A B C D : Finset α) : Prop :=
  A.Nonempty ∧ B.Nonempty ∧ C.Nonempty ∧ D.Nonempty ∧ A ∪ B ∪ C ∪ D = univ ∧
  Disjoint A B ∧ Disjoint A C ∧ Disjoint A D ∧ Disjoint B C ∧ Disjoint B D ∧ Disjoint C D
def pairings (F : System α) (A B C : Finset α) : Prop :=
  hasSide F (A ∪ B) ∧ hasSide F (A ∪ C) ∧ hasSide F (B ∪ C)
def cornerClosed (F : System α) : Prop := ∀ A B C D : Finset α, partition4 A B C D →
  hasSide F (A ∪ B) → hasSide F (A ∪ C) →
  hasSide F A ∧ hasSide F B ∧ hasSide F C ∧ hasSide F D
def crossingTriple (F : System α) : Prop :=
  ∃ A B C D : Finset α, partition4 A B C D ∧ pairings F A B C
def restrictedTypes (F : System α) (Q : Finset α) : Finset (Finset (Finset α)) :=
  (F.filter fun A => (A ∩ Q).Nonempty ∧ (Q \ A).Nonempty).image
    fun A => ({A ∩ Q, Q \ A} : Finset (Finset α))
abbrev Cube (h : ℕ) := Fin h → ZMod 2
def characterCuts (h : ℕ) : System (Cube h) :=
  (Finset.univ.erase (0 : Cube h)).image fun s =>
    univ.filter fun x : Cube h => (∑ i, s i * x i) = 1
def Closed (F : System α) :=
  ∀ ⦃A B C D : Finset α⦄, partition4 A B C D →
    hasSide F (A ∪ B) → hasSide F (A ∪ C) → ¬hasSide F A →
      hasSide F (A ∪ D) ∧ A.card * D.card ≤ B.card * C.card
end OrderlySplits
-- END SHARED DEFINITIONS

namespace OrderlySplitsChallenge
open Finset
open scoped Classical
variable {α : Type*} [Fintype α] [DecidableEq α]
open OrderlySplits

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

theorem full_classification (F : System α) (hb : basis F) : orderly F ↔ circular F := by sorry

theorem closure_test (F : System α) (hb : basis F) (lo : 5 ≤ Fintype.card α) :
    orderly F ↔ Closed F := by sorry

theorem balanced_triple (F : System α) (hi : independent F) (ho : orderly F)
    (A B C D : Finset α) (h : partition4 A B C D) (s : pairings F A B C) :
    A.card = B.card ∧ A.card = C.card ∧ A.card = D.card ∧
    ¬hasSide F A ∧ ¬hasSide F B ∧ ¬hasSide F C ∧ ¬hasSide F D := by sorry

theorem restriction_rank (F : System α) (hb : basis F) (Q : Finset α) :
    Nat.choose Q.card 2 ≤ (restrictedTypes F Q).card := by sorry

theorem rank_witness (F : System α) (pos : 0 < F.card)
    (w : Finset α → ℝ) (n : ∀ A ∈ F, 0 ≤ w A) :
    ∃ u : Finset α → ℕ, (∀ A ∈ F, u A ^ 2 ≤ F.card ^ F.card) ∧
      ∀ x y, strictSide (weighted F w) x y =
        strictSide (weighted F (fun A => (u A : ℝ))) x y := by sorry

end OrderlySplitsChallenge
