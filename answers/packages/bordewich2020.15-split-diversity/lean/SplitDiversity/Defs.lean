module
public import Mathlib
@[expose] public section
-- BEGIN SHARED DEFINITIONS
noncomputable section
open scoped Classical
namespace SplitDiversity
open Finset
variable {n m t : ℕ}
abbrev Sides (n m : ℕ) := Fin m → Finset (Fin n)
def Proper (B : Sides n m) : Prop := ∀ i, (B i).Nonempty ∧ B i ≠ univ
def Hit (B : Sides n m) (Y : Finset (Fin n)) (i : Fin m) : Prop :=
  (Y ∩ B i).Nonempty ∧ (Y \ B i).Nonempty
noncomputable def score (B : Sides n m) (w : Fin m → ℚ) (Y : Finset (Fin n)) : ℚ :=
  by classical exact ∑ i ∈ univ.filter (Hit B Y), w i
def oriented (B : Sides n m) (flips : Finset (Fin m)) : Sides n m :=
  fun i => if i ∈ flips then univ \ B i else B i
def away (B : Sides n m) (a : Fin n) : Sides n m :=
  fun i => if a ∈ B i then univ \ B i else B i
def Load (B : Sides n m) (r : ℕ) : Prop :=
  ∀ x : Fin n, (univ.filter (fun i => x ∈ B i)).card ≤ r
def Interval (A : Finset ℕ) : Prop := ∀ x ∈ A, ∀ z ∈ A, ∀ y, x ≤ y → y ≤ z → y ∈ A
def Live (A : Finset ℕ) (i : ℕ) : Prop := ¬Interval A ∧ (∃ x ∈ A, x ≤ i) ∧ (∃ x ∈ A, i < x)
noncomputable def memory (A : Fin m → Finset ℕ) (i : ℕ) (Y : Finset ℕ) : Finset (Fin m) := by
  classical exact univ.filter fun s => Live (A s) i ∧ (Y ∩ A s).Nonempty
noncomputable def covered (A : Fin m → Finset ℕ) (w : Fin m → ℚ) (Y : Finset ℕ) : ℚ := by
  classical exact ∑ s ∈ univ.filter (fun s => (Y ∩ A s).Nonempty), w s
noncomputable def gain (A : Fin m → Finset ℕ) (w : Fin m → ℚ) (last j : ℕ)
    (H : Finset (Fin m)) : ℚ := by
  classical exact ∑ s ∈ univ.filter (fun s => j ∈ A s ∧
    (if Interval (A s) then ∀ l ∈ A s, last < l else s ∉ H)), w s
def permitted (A : Fin m → Finset ℕ) : Prop := ∀ s, 0 ∉ A s
/-- An order starting at the named anchor. Removing the anchor leaves the linear order. -/
def Starts (p : Fin n ≃ Fin n) (a : Fin n) : Prop := (p a).val = 0
def Runs (B : Sides n m) (a : Fin n) (p : Fin n ≃ Fin n) (i : Fin m) : Prop :=
  Interval (((away B a i).image p).image Fin.val)
def CircleAfter (B : Sides n m) (D : Finset (Fin m)) : Prop :=
  ∃ p : Fin n ≃ Fin n, ∀ i, i ∉ D → ∃ a : Fin n, Starts p a ∧ Runs B a p i
def Earn (items : Fin t → Finset (Fin m)) (Y : Finset (Fin t)) : Finset (Fin m) :=
  Y.biUnion items
def Matching (items : Fin t → Finset (Fin m)) (M : Finset (Finset (Fin m))) : Prop :=
  (∀ e ∈ M, e.Nonempty ∧ e.card ≤ 2 ∧ ∃ x, e ⊆ items x) ∧
  ∀ e ∈ M, ∀ f ∈ M, e ≠ f → Disjoint e f
def ordinaryScore (B : Sides n m) (w : Fin m → ℚ) (a : Fin n) (Y : Finset (Fin n)) : ℚ :=
  ∑ i ∈ univ.filter (fun i => a ∉ B i ∧ (Y ∩ B i).Nonempty), w i
def Branch (B : Sides n m) (a : Fin n) (F : Finset (Fin n)) : Prop :=
  ∃ W : Fin m → Option (Fin n),
    (∀ i x, W i = some x → a ∈ B i ∧ x ∉ B i) ∧
    F = insert a (univ.filter (fun x => ∃ i, W i = some x))
def FourCut {α : Type*} [DecidableEq α] (Q A : Finset α) : Finset (Finset α) :=
  {Q ∩ A, Q \ A}
def Weak {α : Type*} [DecidableEq α] (X : Finset α) (rows : Finset (Finset α)) : Prop :=
  ∀ Q ⊆ X, Q.card = 4 →
    (((rows.filter fun A => (Q ∩ A).card = 2).image (FourCut Q)).card ≤ 2)
def Triangle (edges : Finset (Finset (Fin n))) : Prop :=
  ∃ a b c : Fin n, a ≠ b ∧ b ≠ c ∧ a ≠ c ∧
    ({a,b} : Finset (Fin n)) ∈ edges ∧ ({b,c} : Finset (Fin n)) ∈ edges ∧
    ({a,c} : Finset (Fin n)) ∈ edges
def Stars (edges : Finset (Finset (Fin n))) : Finset (Finset (Finset (Fin n))) :=
  univ.image fun v : Fin n => edges.filter fun e => v ∈ e
end SplitDiversity
-- END SHARED DEFINITIONS
