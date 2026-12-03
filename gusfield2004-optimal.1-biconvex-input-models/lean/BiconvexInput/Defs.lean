module

public import Mathlib

/-! The literal finite graphs and adaptive entry-query model.  This file's shared
definitions are copied verbatim into the independent Palomar Challenge. -/

@[expose] public section

-- BEGIN SHARED DEFINITIONS
namespace BiconvexInput

open scoped BigOperators

abbrev BiGraph (L R : Type*) := L → R → Prop

def RowConvex {L R : Type*} (E : BiGraph L R) (rank : R → ℕ) : Prop :=
  ∀ x a b c, rank a ≤ rank b → rank b ≤ rank c → E x a → E x c → E x b

def Biconvex {L R : Type*} (E : BiGraph L R) : Prop :=
  ∃ l : L → ℕ, ∃ r : R → ℕ,
    Function.Injective l ∧ Function.Injective r ∧
      RowConvex E r ∧ RowConvex (fun y x => E x y) l

/-- Nested left neighborhoods, the usual bipartite chain-graph property. -/
def Chain {L R : Type*} (E : BiGraph L R) : Prop :=
  ∀ x x', (∀ y, E x y → E x' y) ∨ (∀ y, E x' y → E x y)

def Adj {L R : Type*} (E : BiGraph L R) : L ⊕ R → L ⊕ R → Prop
  | .inl x, .inr y => E x y
  | .inr y, .inl x => E x y
  | _, _ => False

inductive Walk {L R : Type*} (E : BiGraph L R) : L ⊕ R → L ⊕ R → Prop
  | refl (v) : Walk E v v
  | step {a b c} : Walk E a b → Adj E b c → Walk E a c

def Connected {L R : Type*} (E : BiGraph L R) : Prop :=
  ∀ a b, Walk E a b

def Covers {L R : Type*} [DecidableEq L] [DecidableEq R]
    (E : BiGraph L R) (A : Finset L) (B : Finset R) : Prop :=
  ∀ x y, E x y → x ∈ A ∨ y ∈ B

def CoverNumber {L R : Type*} [DecidableEq L] [DecidableEq R]
    (E : BiGraph L R) (k : ℕ) : Prop :=
  (∃ A B, Covers E A B ∧ A.card + B.card = k) ∧
    ∀ A B, Covers E A B → k ≤ A.card + B.card

def coverBase (p q : ℕ) : BiGraph (Fin (p+1)) (Fin (q+1)) :=
  fun x y => x.val = 0 ∨ y.val = 0

def coverPlus {p q : ℕ} (a : Fin p) (b : Fin q) :
    BiGraph (Fin (p+1)) (Fin (q+1)) :=
  fun x y => coverBase p q x y ∨ (x.val = a.val+1 ∧ y.val = b.val+1)

def specialRank {p : ℕ} (a : Fin p) (x : Fin (p+1)) : ℕ :=
  if x.val = 0 then 0 else if x.val = a.val+1 then 1 else x.val+1

def recognitionBase (p q : ℕ) : BiGraph (Fin (p+2)) (Fin (q+2)) :=
  fun x y => (x.val < p ∧ y.val = 0) ∨
    (x.val = p ∧ y.val ≤ 1) ∨ (x.val = p+1 ∧ 1 ≤ y.val)

def recognitionPlus {p q : ℕ} (a : Fin p) (b : Fin q) :
    BiGraph (Fin (p+2)) (Fin (q+2)) :=
  fun x y => recognitionBase p q x y ∨ (x.val = a.val ∧ y.val = b.val+2)

/-- An entry-query algorithm, with arbitrary data-dependent queries. -/
inductive QueryTree (Cell Out : Type*)
  | done (answer : Out)
  | ask (cell : Cell) (zero one : QueryTree Cell Out)

namespace QueryTree

def eval {Cell Out : Type*} : QueryTree Cell Out → (Cell → Bool) → Out
  | .done a, _ => a
  | .ask c zero one, f => if f c then eval one f else eval zero f

def transcript {Cell Out : Type*} : QueryTree Cell Out → (Cell → Bool) → List Cell
  | .done _, _ => []
  | .ask c zero one, f => c :: (if f c then transcript one f else transcript zero f)

end QueryTree

def OneChange {Cell I : Type*} (base : Cell → Bool) (changed : I → Cell → Bool)
    (cell : I → Cell) : Prop :=
  ∀ i c, c ≠ cell i → changed i c = base c

noncomputable def bit (P : Prop) : ℝ := by
  classical
  exact if P then 1 else 0

noncomputable def expectation {Seed : Type*} [Fintype Seed]
    (weight : Seed → ℝ) (f : Seed → ℝ) : ℝ := ∑ s, weight s * f s

noncomputable def error {Seed Cell Out : Type*} [Fintype Seed]
    (weight : Seed → ℝ) (algorithm : Seed → QueryTree Cell Out)
    (input : Cell → Bool) (answer : Out) : ℝ :=
  expectation weight (fun s => bit ((algorithm s).eval input ≠ answer))

noncomputable def expectedQueries {Seed Cell Out : Type*} [Fintype Seed]
    (weight : Seed → ℝ) (algorithm : Seed → QueryTree Cell Out)
    (input : Cell → Bool) : ℝ :=
  expectation weight (fun s => ((algorithm s).transcript input).length)

def coverCell {p q : ℕ} (i : Fin p × Fin q) : Fin (p+1) × Fin (q+1) :=
  (⟨i.1.val+1, by omega⟩, ⟨i.2.val+1, by omega⟩)

def recognitionCell {p q : ℕ} (i : Fin p × Fin q) : Fin (p+2) × Fin (q+2) :=
  (⟨i.1.val, by omega⟩, ⟨i.2.val+2, by omega⟩)

def coverOracle (p q : ℕ) (c : Fin (p+1) × Fin (q+1)) : Bool :=
  @decide (coverBase p q c.1 c.2) (by unfold coverBase; infer_instance)

def coverChanged {p q : ℕ} (i : Fin p × Fin q)
    (c : Fin (p+1) × Fin (q+1)) : Bool :=
  @decide (coverPlus i.1 i.2 c.1 c.2) (by unfold coverPlus coverBase; infer_instance)

def recognitionOracle (p q : ℕ) (c : Fin (p+2) × Fin (q+2)) : Bool :=
  @decide (recognitionBase p q c.1 c.2) (by unfold recognitionBase; infer_instance)

def recognitionChanged {p q : ℕ} (i : Fin p × Fin q)
    (c : Fin (p+2) × Fin (q+2)) : Bool :=
  @decide (recognitionPlus i.1 i.2 c.1 c.2)
    (by unfold recognitionPlus recognitionBase; infer_instance)

end BiconvexInput
-- END SHARED DEFINITIONS
