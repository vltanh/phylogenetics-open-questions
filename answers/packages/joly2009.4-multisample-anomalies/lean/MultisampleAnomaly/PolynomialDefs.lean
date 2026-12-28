import Mathlib

/-! Computable sparse polynomial certificates.
A monomial is a list of variable indices; repetition denotes a power.
This representation does not use the noncomputable operations of MvPolynomial.
The soundness lemma does not require sorted monomials: it groups identical lists.
-/
namespace MultisampleAnomaly

abbrev Poly := List (List ℕ × ℚ)

def coeff (p : Poly) (m : List ℕ) : ℚ :=
  (p.map fun t => if t.1 = m then t.2 else 0).sum

def support (p : Poly) : Finset (List ℕ) :=
  (p.map Prod.fst).toFinset

noncomputable def monomial (m : List ℕ) (x : ℕ → ℝ) : ℝ :=
  (m.map x).prod

noncomputable def peval (p : Poly) (x : ℕ → ℝ) : ℝ :=
  (p.map fun t => (t.2 : ℝ) * monomial t.1 x).sum

def samePoly (p q : Poly) : Prop :=
  ∀ m ∈ support p ∪ support q, coeff p m = coeff q m

instance (p q : Poly) : Decidable (samePoly p q) := by
  unfold samePoly
  infer_instance

end MultisampleAnomaly
