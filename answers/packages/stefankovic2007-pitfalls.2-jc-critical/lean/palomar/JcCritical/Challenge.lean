import Mathlib

set_option autoImplicit false

namespace JcCriticalChallenge

abbrev Leaf := Fin 4
abbrev State := Fin 4
abbrev Pattern := Leaf → State
abbrev Topology := Fin 3
abbrev Law := Pattern → ℝ

def side (i : Topology) : Finset Leaf :=
  if i = 0 then {0, 1} else if i = 1 then {0, 2} else {0, 3}

noncomputable def jc (p : ℝ) (a b : State) : ℝ :=
  if a = b then 1 - 3 * p else p

noncomputable def jcDerivative (a b : State) : ℝ := if a = b then -3 else 1

noncomputable def direction (i : Leaf) : ℝ := if i = 0 ∨ i = 3 then 1 else -1

def rootState (i : Topology) (a b : State) (j : Leaf) : State :=
  if j ∈ side i then a else b

noncomputable def treeLaw (i : Topology) (p : Leaf → ℝ) (a : ℝ) : Law :=
  fun y => (∑ u : State, ∑ v : State, jc a u v *
    ∏ j : Leaf, jc (p j) (rootState i u v j) (y j)) / 4

noncomputable def equalFit (i : Topology) (p a : ℝ) : Law := treeLaw i (fun _ => p) a

noncomputable def dataLaw (C z beta : ℝ) : Law :=
  fun y => (∑ u : State, ∑ v : State, jc (beta * z) u v *
    ∑ S ∈ (Finset.univ : Finset Leaf).powerset.filter (fun S => S.card % 2 = 0),
      z ^ (S.card / 2) * ∏ j : Leaf,
        if j ∈ S then direction j * jcDerivative (rootState 0 u v j) (y j)
        else jc C (rootState 0 u v j) (y j)) / 4

noncomputable def star (C : ℝ) : Law := equalFit 0 C 0

noncomputable def commonTangent (C : ℝ) : Law :=
  fun y => deriv (fun p => equalFit 0 p 0 y) C

noncomputable def internalTangent (C : ℝ) (i : Topology) : Law :=
  fun y => deriv (fun a => equalFit i C a y) 0

noncomputable def mixedTangent (C : ℝ) : Law :=
  fun y => deriv (fun z => dataLaw C z 0 y) 0

noncomputable def inner (C : ℝ) (D E : Law) : ℝ := ∑ y, D y * E y / star C y

noncomputable def residual (C : ℝ) (i : Topology) : Law :=
  let w := commonTangent C
  let j := internalTangent C i
  fun y => j y - inner C j w / inner C w w * w y

noncomputable def normalSquare (C : ℝ) : ℝ := inner C (residual C 0) (residual C 0)
noncomputable def normalCross (C : ℝ) : ℝ := inner C (residual C 0) (residual C 1)
noncomputable def normalOffset (C : ℝ) (i : Topology) : ℝ :=
  inner C (mixedTangent C) (residual C i)

noncomputable def drift (C beta : ℝ) : Law :=
  fun y => beta * internalTangent C 0 y + mixedTangent C y

noncomputable def normalScore (C beta : ℝ) (i : Topology) : ℝ :=
  inner C (drift C beta) (residual C i)

noncomputable def leadingBeta (C : ℝ) : ℝ :=
  let r := C / (1 - 3 * C)
  (4 * (1 + 3 * r)^4 * (1 + 11 * r + 7 * r^2 + 13 * r^3)) /
    ((1 - r)^2 * (1 + r) * (1 + 4 * r + 46 * r^2 + 20 * r^3 + 57 * r^4))

noncomputable def rootDerivative (C : ℝ) : ℝ :=
  normalScore C (leadingBeta C) 0 * (normalSquare C - normalCross C) / normalSquare C

noncomputable def logScore (D Q : Law) : ℝ := ∑ y, D y * Real.log (Q y)

noncomputable def bestScore (D : Law) (i : Topology) : ℝ :=
  sSup {s | ∃ (p : Leaf → ℝ) (a : ℝ),
    (∀ j, 0 ≤ p j ∧ p j ≤ 1 / 4) ∧ 0 ≤ a ∧ a ≤ 1 / 4 ∧
    (∀ y, 0 < treeLaw i p a y) ∧ s = logScore D (treeLaw i p a)}

noncomputable def scoreEquation (C z beta : ℝ) (i : Topology) (p a : ℝ)
    (pendant : Bool) : ℝ :=
  ∑ y, dataLaw C z beta y *
    (if pendant then deriv (fun q => equalFit i q a y) p
     else deriv (fun b => equalFit i p b y) a) *
    ∏ w ∈ Finset.univ.erase y, equalFit i p a w

structure FitBranches where
  pendant : Topology → ℝ → ℝ → ℝ
  internal : Topology → ℝ → ℝ → ℝ

def crossingFit (C : ℝ) (F : FitBranches) : Prop :=
  ∀ i : Topology, i = 0 ∨ i = 2 →
    (AnalyticAt ℝ (fun x : ℝ × ℝ => F.pendant i x.1 x.2) (0, leadingBeta C) ∧
     AnalyticAt ℝ (fun x : ℝ × ℝ => F.internal i x.1 x.2) (0, leadingBeta C) ∧
     ∃ e : ℝ, 0 < e ∧ ∀ z beta : ℝ, |z| < e → |beta - leadingBeta C| < e →
       (z = 0 → F.pendant i z beta = C ∧ F.internal i z beta = 0) ∧
       ∀ j, scoreEquation C z beta i (F.pendant i z beta) (F.internal i z beta) j = 0)

noncomputable def profileTerm (C beta : ℝ) (i : Topology) : ℝ :=
  (inner C (drift C beta) (commonTangent C))^2 /
      (2 * inner C (commonTangent C) (commonTangent C)) +
    (max 0 (normalScore C beta i))^2 / (2 * normalSquare C)

noncomputable def normalizedEquation (C : ℝ) (F : FitBranches) (z beta : ℝ) : ℝ :=
  if z = 0 then profileTerm C beta 0 - profileTerm C beta 2 else
    (∑ y, dataLaw C z beta y * Real.log
      (equalFit 0 (F.pendant 0 z beta) (F.internal 0 z beta) y /
       equalFit 2 (F.pendant 2 z beta) (F.internal 2 z beta) y)) / z^2

noncomputable def coeff (f : ℝ → ℝ) (n : ℕ) : ℝ :=
  iteratedDeriv n f 0 / (n.factorial : ℝ)

noncomputable def prefix (beta : ℕ → ℝ) (n : ℕ) (z : ℝ) : ℝ :=
  ∑ j ∈ Finset.range n, beta j * z^j

def inRange (C : ℝ) : Prop := 0 < C ∧ C < 1 / 4


theorem normal_signs_and_root (C : ℝ) (hC : inRange C) :
    0 < normalSquare C ∧ normalCross C < 0 ∧
    normalOffset C 0 = normalOffset C 1 ∧ normalOffset C 0 < 0 ∧
    -normalOffset C 0 < normalOffset C 2 ∧
    leadingBeta C = (normalOffset C 2 - normalOffset C 0) /
      (normalSquare C - normalCross C) ∧ 0 < rootDerivative C := by
  sorry

theorem topology_profile (C M : ℝ) (hC : inRange C) (hM : 0 < M) :
    ∃ K e : ℝ, 0 ≤ K ∧ 0 < e ∧
    ∀ (i : Topology) (z beta : ℝ), 0 < z → z < e → 0 ≤ beta → beta ≤ M →
      |bestScore (dataLaw C z beta) i - logScore (dataLaw C z beta) (star C) -
       z^2 * profileTerm C beta i| ≤ K * z^3 := by
  sorry

theorem large_alpha_order (C : ℝ) (hC : inRange C) :
    ∃ M e : ℝ, 0 < M ∧ 0 < e ∧ ∀ z beta : ℝ, 0 < z → z < e →
      M ≤ beta → beta * z ≤ 1 / 4 →
      max (bestScore (dataLaw C z beta) 1) (bestScore (dataLaw C z beta) 2) <
        bestScore (dataLaw C z beta) 0 := by
  sorry

theorem analytic_branches (C : ℝ) (hC : inRange C) :
    ∃ F : FitBranches, crossingFit C F ∧
      AnalyticAt ℝ (fun x : ℝ × ℝ => normalizedEquation C F x.1 x.2)
        (0, leadingBeta C) ∧
      deriv (fun beta => normalizedEquation C F 0 beta) (leadingBeta C) =
        rootDerivative C := by
  sorry

theorem exact_convergent_series (C : ℝ) (hC : inRange C) :
    ∃ (F : FitBranches) (beta : ℝ → ℝ) (bn : ℕ → ℝ) (e : ℝ),
      crossingFit C F ∧ 0 < e ∧ bn 0 = leadingBeta C ∧
      (∀ n : ℕ, 0 < n → bn n =
        -coeff (fun z => normalizedEquation C F z (prefix bn n z)) n / rootDerivative C) ∧
      ∀ z : ℝ, |z| < e →
        HasSum (fun n => bn n * z^n) (beta z) ∧ normalizedEquation C F z (beta z) = 0 := by
  sorry

theorem only_crossing (C : ℝ) (hC : inRange C) :
    ∃ (F : FitBranches) (beta : ℝ → ℝ) (e : ℝ),
      crossingFit C F ∧ 0 < e ∧ AnalyticAt ℝ beta 0 ∧ beta 0 = leadingBeta C ∧
      (∀ z : ℝ, |z| < e → normalizedEquation C F z (beta z) = 0) ∧
      ∀ z b : ℝ, 0 < z → z < e → 0 ≤ b → b * z ≤ 1 / 4 →
        let D := dataLaw C z b
        (bestScore D 0 = bestScore D 2 ↔ b = beta z) ∧
        (bestScore D 0 < bestScore D 2 ↔ b < beta z) ∧
        (bestScore D 2 < bestScore D 0 ↔ beta z < b) ∧
        bestScore D 1 < max (bestScore D 0) (bestScore D 2) := by
  sorry

theorem benchmark_coefficient (F : FitBranches) (hF : crossingFit (1 / 8) F) :
    leadingBeta (1 / 8) = 1792 / 57 ∧
    -coeff (fun z => normalizedEquation (1 / 8) F z (1792 / 57)) 1 /
        rootDerivative (1 / 8) = -73405119954944 / 43472636937 := by
  sorry

end JcCriticalChallenge
