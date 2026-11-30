module

public import Mathlib

/-! Independent Palomar targets. Only the intentional theorem bodies below
are admissions. Definitions are copied literally from the source library. -/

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

namespace BiconvexInputChallenge
open BiconvexInput
open scoped BigOperators

theorem cover_family {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) :
    Connected (coverBase p q) ∧ Chain (coverBase p q) ∧
      Biconvex (coverBase p q) ∧ CoverNumber (coverBase p q) 2 ∧
      (∀ a : Fin p, ∀ b : Fin q,
        Connected (coverPlus a b) ∧ Chain (coverPlus a b) ∧
          Biconvex (coverPlus a b) ∧ CoverNumber (coverPlus a b) 3) := by
  sorry

theorem recognition_family (p q : ℕ) :
    Connected (recognitionBase p q) ∧ Biconvex (recognitionBase p q) ∧
      (∀ a : Fin p, ∀ b : Fin q,
        Connected (recognitionPlus a b) ∧ ¬ Biconvex (recognitionPlus a b)) := by
  sorry

theorem transcript_stability {Cell Out : Type*} (D : QueryTree Cell Out)
    (f g : Cell → Bool) :
    (∀ c ∈ D.transcript f, f c = g c) →
      D.eval f = D.eval g ∧ D.transcript f = D.transcript g := by
  sorry

theorem deterministic_query_bound {Cell I Out : Type*} [Fintype I] [DecidableEq Cell]
    (D : QueryTree Cell Out) (base : Cell → Bool) (changed : I → Cell → Bool)
    (cell : I → Cell) (hinj : Function.Injective cell)
    (hchange : OneChange base changed cell)
    (hdiff : ∀ i, D.eval base ≠ D.eval (changed i)) :
    Fintype.card I ≤ (D.transcript base).length := by
  sorry

theorem randomized_query_bound {Seed Cell I Out : Type*}
    [Fintype Seed] [Fintype I] [DecidableEq Cell]
    (weight : Seed → ℝ) (hw : ∀ s, 0 ≤ weight s) (hsum : ∑ s, weight s = 1)
    (algorithm : Seed → QueryTree Cell Out)
    (base : Cell → Bool) (changed : I → Cell → Bool) (cell : I → Cell)
    (hinj : Function.Injective cell) (hchange : OneChange base changed cell)
    (answer₀ : Out) (answer : I → Out) (hdiff : ∀ i, answer₀ ≠ answer i)
    (ε : ℝ) (h₀ : error weight algorithm base answer₀ ≤ ε)
    (h₁ : ∀ i, error weight algorithm (changed i) (answer i) ≤ ε) :
    (1-2*ε) * (Fintype.card I : ℝ) ≤ expectedQueries weight algorithm base := by
  sorry

theorem cover_deterministic_bound {p q : ℕ}
    (D : QueryTree (Fin (p+1) × Fin (q+1)) ℕ)
    (h₀ : D.eval (coverOracle p q) = 2)
    (h₁ : ∀ i : Fin p × Fin q, D.eval (coverChanged i) = 3) :
    p*q ≤ (D.transcript (coverOracle p q)).length := by
  sorry

theorem recognition_deterministic_bound {p q : ℕ}
    (D : QueryTree (Fin (p+2) × Fin (q+2)) Bool)
    (h₀ : D.eval (recognitionOracle p q) = true)
    (h₁ : ∀ i : Fin p × Fin q, D.eval (recognitionChanged i) = false) :
    p*q ≤ (D.transcript (recognitionOracle p q)).length := by
  sorry

theorem cover_randomized_bound {Seed : Type*} [Fintype Seed] {p q : ℕ}
    (weight : Seed → ℝ) (hw : ∀ s, 0 ≤ weight s) (hsum : ∑ s, weight s = 1)
    (algorithm : Seed → QueryTree (Fin (p+1) × Fin (q+1)) ℕ)
    (ε : ℝ) (h₀ : error weight algorithm (coverOracle p q) 2 ≤ ε)
    (h₁ : ∀ i : Fin p × Fin q, error weight algorithm (coverChanged i) 3 ≤ ε) :
    (1-2*ε) * (p*q : ℕ) ≤ expectedQueries weight algorithm (coverOracle p q) := by
  sorry

theorem recognition_randomized_bound {Seed : Type*} [Fintype Seed] {p q : ℕ}
    (weight : Seed → ℝ) (hw : ∀ s, 0 ≤ weight s) (hsum : ∑ s, weight s = 1)
    (algorithm : Seed → QueryTree (Fin (p+2) × Fin (q+2)) Bool)
    (ε : ℝ) (h₀ : error weight algorithm (recognitionOracle p q) true ≤ ε)
    (h₁ : ∀ i : Fin p × Fin q, error weight algorithm (recognitionChanged i) false ≤ ε) :
    (1-2*ε) * (p*q : ℕ) ≤ expectedQueries weight algorithm (recognitionOracle p q) := by
  sorry

theorem approximation_gap {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q)
    (a : Fin p) (b : Fin q) (ρ : ℝ) (hρ : ρ < 3/2)
    (A₀ A₁ : Finset (Fin (p+1))) (B₀ B₁ : Finset (Fin (q+1)))
    (h₀ : ((A₀.card+B₀.card : ℕ) : ℝ) ≤ ρ*2)
    (h₁ : Covers (coverPlus a b) A₁ B₁) :
    A₀.card+B₀.card < 3 ∧ 3 ≤ A₁.card+B₁.card := by
  sorry

end BiconvexInputChallenge
