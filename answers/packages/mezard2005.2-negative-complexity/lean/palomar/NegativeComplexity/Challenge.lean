import Mathlib

set_option autoImplicit false

namespace NegativeComplexityChallenge

noncomputable def spin (b : Bool) : ℝ := if b then 1 else -1

noncomputable def channel (lambda : ℝ) (x y : Bool) : ℝ :=
  (1 + lambda * spin x * spin y) / 2

noncomputable def posterior (m : ℝ) (x : Bool) : ℝ := (1 + m * spin x) / 2

noncomputable def rawEdge (lambda m n : ℝ) : ℝ :=
  ∑ x : Bool, ∑ y : Bool, posterior m x * channel lambda x y * posterior n y

noncomputable def rawVertex {d : ℕ} (lambda : ℝ) (m : Fin d → ℝ) : ℝ :=
  ∑ x : Bool, ∏ i, ∑ y : Bool, channel lambda x y * posterior (m i) y

noncomputable def edgeWeight (lambda m n : ℝ) : ℝ := 1 + lambda * m * n

noncomputable def vertexWeight {d : ℕ} (lambda : ℝ) (m : Fin d → ℝ) : ℝ :=
  ((∏ i, (1 + lambda * m i)) + (∏ i, (1 - lambda * m i))) / 2

noncomputable def weightedLog (w : ℝ) : ℝ := w * Real.log w

def consistent {A : Type} [Fintype A] (weight m : A → ℝ) : Prop :=
  (∀ a, 0 ≤ weight a ∧ |m a| ≤ 1) ∧ (∑ a, weight a = 1) ∧
    ∑ a, weight a * m a = 0

noncomputable def complexity {A : Type} [Fintype A] (k : ℕ) (lambda : ℝ)
    (weight m : A → ℝ) : ℝ :=
  ((k + 1 : ℝ) / 2) *
    (∑ a, ∑ b, weight a * weight b * weightedLog (edgeWeight lambda (m a) (m b))) -
  ∑ s : Fin (k + 1) → A, (∏ i, weight (s i)) *
    weightedLog (vertexWeight lambda (fun i => m (s i)))

def colorInvariant {A : Type} [Fintype A] (weight m : A → ℝ) : Prop :=
  ∀ z : ℝ, (∑ a, if m a = z then weight a else 0) =
    ∑ a, if m a = -z then weight a else 0

noncomputable def entropyGap (m : ℝ) : ℝ :=
  (weightedLog (1 + m) + weightedLog (1 - m)) / 2

noncomputable def trialWeight (a : Bool) : ℝ := if a then 1/11 else 10/11
noncomputable def trialMagnetization (a : Bool) : ℝ := if a then 9/10 else -9/100
noncomputable def trialLambda : ℝ := 99/200

def Boundary (k : ℕ) : ℕ → Type
  | 0 => Bool
  | l + 1 => Fin k → Boundary k l

def boundaryFintype (k : ℕ) : (l : ℕ) → Fintype (Boundary k l)
  | 0 => inferInstanceAs (Fintype Bool)
  | l + 1 =>
    letI := boundaryFintype k l
    inferInstanceAs (Fintype (Fin k → Boundary k l))

instance (k l : ℕ) : Fintype (Boundary k l) := boundaryFintype k l

noncomputable def broadcastLaw (k : ℕ) (lambda : ℝ) :
    (l : ℕ) → Bool → Boundary k l → ℝ
  | 0, x, y => if x = y then 1 else 0
  | l + 1, x, y => ∏ i : Fin k, ∑ z : Bool, channel lambda x z * broadcastLaw k lambda l z (y i)

noncomputable def information (k : ℕ) (lambda : ℝ) (l : ℕ) : ℝ :=
  (∑ x : Bool, ∑ y : Boundary k l,
    broadcastLaw k lambda l x y * Real.log
      (broadcastLaw k lambda l x y /
      ((broadcastLaw k lambda l false y + broadcastLaw k lambda l true y) / 2))) / 2

def reconstructible (k : ℕ) (lambda : ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ L : ℕ, ∀ l : ℕ, L ≤ l → c ≤ information k lambda l

noncomputable def moment {A : Type} [Fintype A] (weight X : A → ℝ) (j : ℕ) : ℝ :=
  ∑ a, weight a * (X a)^j

noncomputable def quarticTerm (k : ℕ) (lambda mu2 : ℝ) : ℝ :=
  (k + 1 : ℝ) * lambda^2 / 4 * (1 - (k : ℝ) * lambda^2) * mu2^2

noncomputable def sixthTerm (k : ℕ) (lambda mu2 mu3 : ℝ) : ℝ :=
  (k + 1 : ℝ) / 12 * ((k : ℝ) * lambda^6 - lambda^3) * mu3^2 +
    ((k + 1).choose 3 : ℝ) * lambda^6 * mu2^3

noncomputable def skewWeight (r : ℕ) (a : Bool) : ℝ :=
  if a then 1 / ((r : ℝ) + 1) else (r : ℝ) / ((r : ℝ) + 1)

noncomputable def skewMagnetization (r : ℕ) (t : ℝ) (a : Bool) : ℝ :=
  if a then (r : ℝ) * t else -t


theorem binary_normalizations {d : ℕ} (lambda a b : ℝ) (m : Fin d → ℝ) :
    rawEdge lambda a b / rawEdge lambda 0 0 = edgeWeight lambda a b ∧
      rawVertex lambda m / rawVertex lambda (fun _ => 0) = vertexWeight lambda m := by
  sorry

theorem log_interval (w : ℝ) (N : ℕ) (h : 0 < w) :
    let z := (w - 1) / (w + 1)
    |Real.log w - 2 * ∑ i ∈ Finset.range N, z^(2*i+1) / (2*(i : ℝ)+1)| ≤
      2 * |z|^(2*N+1) / ((2*(N : ℝ)+1) * (1-z^2)) := by
  sorry

theorem explicit_negative :
    consistent trialWeight trialMagnetization ∧
      (∀ a, |trialMagnetization a| < 1) ∧
      -8 / 10^6 < complexity 4 trialLambda trialWeight trialMagnetization ∧
      complexity 4 trialLambda trialWeight trialMagnetization < -7 / 10^6 := by
  sorry

theorem binary_entropy_contraction (m lambda : ℝ) (hm : |m| ≤ 1) (hl : |lambda| ≤ 1) :
    entropyGap (lambda * m) ≤ lambda^2 * entropyGap m := by
  sorry

theorem strict_nonreconstruction (k : ℕ) (lambda : ℝ)
    (hl : |lambda| ≤ 1) (hKS : (k : ℝ) * lambda^2 < 1) :
    (∀ l, information k lambda l ≤ ((k : ℝ) * lambda^2)^l * Real.log 2) ∧
      ¬ reconstructible k lambda := by
  sorry

theorem binary_counterexample :
    consistent trialWeight trialMagnetization ∧
      complexity 4 trialLambda trialWeight trialMagnetization < 0 ∧
      ¬ reconstructible 4 trialLambda := by
  sorry

theorem sixth_order {A : Type} [Fintype A] (k : ℕ) (lambda : ℝ)
    (w X : A → ℝ) (hw : ∀ a, 0 ≤ w a) (hMass : ∑ a, w a = 1)
    (hMean : ∑ a, w a * X a = 0) :
    ∃ C epsilon : ℝ, 0 ≤ C ∧ 0 < epsilon ∧ ∀ t : ℝ, |t| < epsilon →
      |complexity k lambda w (fun a => t * X a) -
        quarticTerm k lambda (moment w X 2) * t^4 -
        sixthTerm k lambda (moment w X 2) (moment w X 3) * t^6| ≤ C * |t|^8 := by
  sorry

theorem all_branching_factors (k : ℕ) (hk : 2 ≤ k) :
    ∃ (r : ℕ) (lambda t : ℚ), 0 < lambda ∧ 0 < t ∧
      (k : ℝ) * (lambda : ℝ)^2 < 1 ∧
      consistent (skewWeight r) (skewMagnetization r t) ∧
      (∀ a, |skewMagnetization r t a| < 1) ∧
      complexity k lambda (skewWeight r) (skewMagnetization r t) < 0 ∧
      ¬ reconstructible k lambda := by
  sorry

theorem color_invariant_repair {A : Type} [Fintype A] (k : ℕ) (lambda : ℝ)
    (w m : A → ℝ) (hl : |lambda| ≤ 1)
    (hc : consistent w m) (hs : colorInvariant w m) :
    complexity k lambda w m = complexity k (-lambda) w m ∧
      (complexity k lambda w m < 0 → reconstructible k lambda) := by
  sorry

end NegativeComplexityChallenge
