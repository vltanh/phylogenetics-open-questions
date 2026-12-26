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
