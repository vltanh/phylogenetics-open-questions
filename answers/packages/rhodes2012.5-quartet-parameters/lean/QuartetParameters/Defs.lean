import Mathlib

open scoped BigOperators

namespace QuartetParameters

inductive Split
  | ab_cd | ac_bd | ad_bc
  deriving DecidableEq

def leafOrder : Split → Fin 4 → Fin 4
  | .ab_cd => ![0, 1, 2, 3]
  | .ac_bd => ![0, 2, 1, 3]
  | .ad_bc => ![0, 3, 1, 2]

abbrev Coordinate (q r : ℕ) :=
  (Fin r × Fin q × Fin q) ⊕ (Fin r × Fin 4 × Fin q × Fin (q - 1))

abbrev Parameters (q r : ℕ) (K : Type*) := Coordinate q r → K
abbrev Pattern (q : ℕ) := Fin 4 → Fin q

def weight {q r : ℕ} {K : Type*}
    (θ : Parameters q r K) (s : Fin r) (i j : Fin q) : K :=
  θ (.inl (s, i, j))

def pendant {q r : ℕ} {K : Type*} [Ring K]
    (θ : Parameters q r K) (s : Fin r) (k : Fin 4) (i j : Fin q) : K :=
  if h : j.val < q - 1 then
    θ (.inr (s, k, i, ⟨j.val, h⟩))
  else
    1 - ∑ l : Fin (q - 1), θ (.inr (s, k, i, l))

def massOne {q r : ℕ} {K : Type*} [Ring K] (θ : Parameters q r K) : Prop :=
  ∑ s, ∑ i, ∑ j, weight θ s i j = 1

def stochastic {q r : ℕ} (θ : Parameters q r ℝ) : Prop :=
  (∀ s i j, 0 ≤ weight θ s i j) ∧ ∀ s k i j, 0 ≤ pendant θ s k i j

def positive {q r : ℕ} (θ : Parameters q r ℝ) : Prop :=
  (∀ s i j, 0 < weight θ s i j) ∧ ∀ s k i j, 0 < pendant θ s k i j

def law {q r : ℕ} {K : Type*} [CommRing K] (trees : Fin r → Split)
    (θ : Parameters q r K) (x : Pattern q) : K :=
  ∑ s, ∑ i, ∑ j, weight θ s i j *
    pendant θ s 0 i (x (leafOrder (trees s) 0)) *
    pendant θ s 1 i (x (leafOrder (trees s) 1)) *
    pendant θ s 2 j (x (leafOrder (trees s) 2)) *
    pendant θ s 3 j (x (leafOrder (trees s) 3))

def labelEquivalent {q r : ℕ} {K : Type*} [CommRing K]
    (trees : Fin r → Split) (a b : Parameters q r K) : Prop :=
  ∃ (σ : Equiv.Perm (Fin r)) (left right : Fin r → Equiv.Perm (Fin q)),
    (∀ s, trees (σ s) = trees s) ∧
    (∀ s i j, weight a s i j = weight b (σ s) (left s i) (right s j)) ∧
    (∀ s k i j, pendant a s k i j =
      pendant b (σ s) k (if k.val < 2 then left s i else right s i) j)

def Generic {q r : ℕ} (goal : Parameters q r ℝ → Prop) : Prop :=
  ∃ exception : MvPolynomial (Coordinate q r) ℝ,
    (∃ θ, massOne θ ∧ positive θ ∧ MvPolynomial.eval θ exception ≠ 0) ∧
    ∀ θ, massOne θ → positive θ → MvPolynomial.eval θ exception ≠ 0 → goal θ

def mixedLawFiber {q r : ℕ} (trees : Fin r → Split) (θ : Parameters q r ℝ) :
    Set (Parameters q r ℝ) :=
  {a | massOne a ∧ stochastic a ∧ law trees a = law trees θ}

abbrev UnitMass (q r : ℕ) :=
  {θ : Parameters q r ℝ // massOne θ}

def LocalInversion {q r : ℕ} (trees : Fin r → Split)
    (θ : Parameters q r ℝ) (h : massOne θ) : Prop :=
  ∃ U : Set (UnitMass q r), IsOpen U ∧ ⟨θ, h⟩ ∈ U ∧
    Set.InjOn (fun a : UnitMass q r => law trees a.val) U

def positiveHiddenMass {q r : ℕ} (a : Parameters q r ℝ) : Prop :=
  ∀ s i, 0 < ∑ j, weight a s i j

def localFinite {q r : ℕ} (trees : Fin r → Split) (θ : Parameters q r ℝ) : Prop :=
  (mixedLawFiber trees θ).Finite ∧
    (∀ a ∈ mixedLawFiber trees θ, positiveHiddenMass a) ∧
    ∀ h : massOne θ, LocalInversion trees θ h

def localFiberDimension {q r : ℕ} (trees : Fin r → Split)
    (θ : Parameters q r ℝ) (d : ℕ) : Prop :=
  ∃ (U : Set (Parameters q r ℝ)) (V : Set (Fin d → ℝ)),
    IsOpen U ∧ θ ∈ U ∧ IsOpen V ∧ 0 ∈ V ∧
    Nonempty (↥(U ∩ mixedLawFiber trees θ) ≃ₜ ↥V)

abbrev Factors (n q : ℕ) := Fin n × Bool × Fin q → ℂ

def productMatrix {n q : ℕ} (p : Factors n q) (s : Fin n) :
    Matrix (Fin q) (Fin q) ℂ := fun i j => p (s, false, i) * p (s, true, j)

def normalizedFactors {n q : ℕ} (p : Factors n q) : Prop :=
  ∀ s bit, ∑ x, p (s, bit, x) = 1

end QuartetParameters
