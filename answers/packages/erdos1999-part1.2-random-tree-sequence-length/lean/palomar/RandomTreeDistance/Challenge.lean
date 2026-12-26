module
public import RandomTreeDistance.Law
public import RandomTreeDistance.Profile
public section

namespace RandomTreeDistanceChallenge
open RandomTreeDistance Finset Filter Topology
open scoped Classical

section
theorem distance_defined_iff {sites : ℕ} (x : Pattern sites) (hs : 0 < sites) :
    empiricalDistance x ≠ none ↔ sites < 2 * agreeCount x := by
  sorry
end

section
theorem likelihood_moments (sites : ℕ) (r : ℝ) :
    fairExpectation sites (likelihood r) = 1 ∧
    fairExpectation sites (fun x => likelihood r x ^ 2) = (1 + r ^ 2) ^ sites := by
  sorry
end

section
theorem pair_probability_upper (sites : ℕ) (r : ℝ) (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1) :
    positiveProbability sites r ≤ upper sites r := by
  sorry
end

section
theorem conditional_upper (exp : Experiment) (f : ℕ → ℝ) (n sites : ℕ)
    (t : Fin (exp.modelCount n)) (hs : 0 < sites) (hf₀ : 0 < f n) (hf₁ : f n < 1 / 2)
    (hcor : exp.correlationBound f) :
    exp.success n t sites ≤ min 1 (upper sites ((1 - 2 * f n) ^ exp.diameter n t)) := by
  sorry
end

section
theorem joint_probability_upper (exp : Experiment) (f : ℕ → ℝ) (n sites : ℕ)
    (hs : 0 < sites) (hf₀ : 0 < f n) (hf₁ : f n < 1 / 2) (hcor : exp.correlationBound f)
    (d η : ℝ) (hd : 0 ≤ d) (hη₀ : 0 ≤ η) (hη₁ : η ≤ 1)
    (short : exp.shortMass n d ≤ η) :
    exp.jointSuccess n sites ≤ (1 + η) / 2 +
      (1 / 2) * Real.sqrt ((1 + Real.exp (-2 * rateExponent (f n) * d)) ^ sites - 1) := by
  sorry
end

section
theorem joint_sample_lower (exp : Experiment) (f : ℕ → ℝ) (n sites : ℕ)
    (hs : 0 < sites) (hf₀ : 0 < f n) (hf₁ : f n < 1 / 2) (hcor : exp.correlationBound f)
    (d η ε : ℝ) (hd : 0 ≤ d) (hη₀ : 0 ≤ η) (hη₁ : η ≤ 1)
    (short : exp.shortMass n d ≤ η) (hgap : η < 1 - 2 * ε)
    (hconfidence : 1 - ε ≤ exp.jointSuccess n sites) :
    Real.exp (2 * rateExponent (f n) * d) * Real.log (1 + (1 - 2 * ε - η) ^ 2) ≤ (sites : ℝ) := by
  sorry
end

section
theorem uniform_fixed_confidence (exp : Experiment) (f g ε : ℝ) (hf₀ : 0 < f)
    (hfg : f ≤ g) (hg₁ : g < 1 / 2) (hε₀ : 0 < ε) (hε₁ : ε < 1 / 2)
    (hcor : exp.correlationBound (fun _ => f))
    (hsufficient : exp.sufficientBound (fun _ => f) (fun _ => g))
    (hdiam : exp.uniformDiameterFacts) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ (n : ℕ) in atTop, ∀ sites : ℕ, 0 < sites →
      (1 - ε ≤ exp.jointSuccess n sites → Real.exp (c * Real.sqrt n) ≤ (sites : ℝ)) ∧
      (Real.exp (C * Real.sqrt n) ≤ (sites : ℝ) → 1 - ε ≤ exp.jointSuccess n sites) := by
  sorry
end

section
theorem uniform_consistency_iff (exp : Experiment) (f g : ℝ) (hf₀ : 0 < f)
    (hfg : f ≤ g) (hg₁ : g < 1 / 2) (samples : ℕ → ℕ) (hsites : ∀ n, 0 < samples n)
    (hcor : exp.correlationBound (fun _ => f))
    (hsufficient : exp.sufficientBound (fun _ => f) (fun _ => g))
    (hdiam : exp.uniformDiameterFacts) :
    Tendsto (fun n : ℕ => exp.jointSuccess n (samples n)) atTop (nhds 1) ↔
      Tendsto (fun n : ℕ => Real.log (samples n) / Real.sqrt n) atTop atTop := by
  sorry
end

section
theorem yule_polynomial_bounds (exp : Experiment) (f g : ℝ) (hf₀ : 0 < f)
    (hfg : f ≤ g) (hg₁ : g < 1 / 2)
    (hcor : exp.correlationBound (fun _ => f))
    (hsufficient : exp.sufficientBound (fun _ => f) (fun _ => g))
    (hdiam : exp.yuleDiameterFacts) :
    ∃ a A : ℝ, 0 < a ∧ 0 < A ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ (n : ℕ) in atTop, ∀ sites : ℕ, 0 < sites →
        (sites : ℝ) ≤ Real.exp (a * Real.log n) → exp.jointSuccess n sites ≤ 1 / 2 + ε) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ (n : ℕ) in atTop, ∀ sites : ℕ, 0 < sites →
        Real.exp (A * Real.log n) ≤ (sites : ℝ) → 1 - ε ≤ exp.jointSuccess n sites) := by
  sorry
end

section
theorem variable_rate_bounds (uniform yule : Experiment) (ε : ℝ)
    (hε₀ : 0 < ε) (hε₁ : ε < 1 / 2)
    (hcor : uniform.correlationBound (fun n => 1 / Real.log n))
    (huniformUpper : uniform.sufficientBound (fun n => 1 / Real.log n)
      (fun n => Real.log (Real.log n) / Real.log n))
    (hyuleUpper : yule.sufficientBound (fun n => 1 / Real.log n)
      (fun n => Real.log (Real.log n) / Real.log n))
    (huniform : uniform.uniformDiameterFacts) (hyule : yule.yuleDiameterFacts) :
    (∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ (n : ℕ) in atTop, ∀ sites : ℕ, 0 < sites →
      (1 - ε ≤ uniform.jointSuccess n sites →
        Real.exp (c * Real.sqrt n / Real.log n) ≤ (sites : ℝ)) ∧
      (Real.exp (C * Real.sqrt n * Real.log (Real.log n) / Real.log n) ≤ (sites : ℝ) →
        1 - ε ≤ uniform.jointSuccess n sites)) ∧
    (∃ A : ℝ, 0 < A ∧ ∀ η : ℝ, 0 < η → ∀ᶠ (n : ℕ) in atTop, ∀ sites : ℕ, 0 < sites →
      Real.exp (A * Real.log (Real.log n)) ≤ (sites : ℝ) → 1 - η ≤ yule.jointSuccess n sites) := by
  sorry
end

section
theorem spacedLeaves {V : Type} [Fintype V] [DecidableEq V]
    (T : WeightedTree V) (a b : V) (m : ℕ) (B s : ℝ)
    (hm : 0 < m) (hab : a ≠ b)
    (hd : T.distance a b = T.diameter) (hs : s ≤ T.diameter)
    (hB : 0 < B) (hstep : B < s / (2 * m + 2))
    (hbound : ∀ S ∈ T.splits, T.length S ≤ B) :
    ∃ u : Fin m → V, ∀ i : Fin m,
      let q := s / (2 * m + 2)
      ((i.val : ℝ) + 1) * q ≤ T.attachment a b (u i) ∧
      T.attachment a b (u i) ≤ ((i.val : ℝ) + 1) * q + B ∧
      T.diameter - s / 2 - B ≤ T.distance (u i) b ∧
      ∀ j : Fin m, i ≠ j → q - B ≤ T.distance (u i) (u j) := by
  sorry
end

section
variable {V : Type} [Fintype V] [DecidableEq V]
theorem site_law (T : WeightedTree V) : law T.siteMass := by
  sorry
end

section
variable {V : Type} [Fintype V] [DecidableEq V]
theorem pair_unit (T : WeightedTree V) (ω : T.EdgeSigns) (i j : V) : |T.pairSign ω i j| = 1 := by
  sorry
end

section
variable {V : Type} [Fintype V] [DecidableEq V]
theorem pair_mean (T : WeightedTree V) (i j : V) :
    avg T.siteMass (fun ω => T.pairSign ω i j) = Real.exp (-T.distance i j) := by
  sorry
end

section
variable {V : Type} [Fintype V] [DecidableEq V]
theorem pair_mult (T : WeightedTree V) (ω : T.EdgeSigns) (i j b : V) :
    T.pairSign ω i b * T.pairSign ω j b = T.pairSign ω i j := by
  sorry
end

section
variable {V : Type} [Fintype V] [DecidableEq V]
theorem dist_nonneg (T : WeightedTree V) (i j : V) : 0 ≤ T.distance i j := by
  sorry
end

section
variable {V : Type} [Fintype V] [DecidableEq V]
theorem dist_self (T : WeightedTree V) (i : V) : T.distance i i = 0 := by
  sorry
end

section
variable {V : Type} [Fintype V] [DecidableEq V]
theorem dist_le (T : WeightedTree V) (i j : V) : T.distance i j ≤ T.diameter := by
  sorry
end

section
variable {V : Type} [Fintype V] [DecidableEq V]
theorem diam_attained (T : WeightedTree V) [Nonempty V] : ∃ a b, T.distance a b = T.diameter := by
  sorry
end

section
variable {X : Type} {k : ℕ}
variable [Fintype X] {p : X → ℝ}
theorem simultaneousPositive (hp : law p) {m : ℕ} (hm : 0 < m)
    (hk : 0 < k) (z : Fin m → X → ℝ)
    (hz : ∀ i x, |z i x| = 1) (hpz : ∀ i, 0 ≤ avg p (z i))
    (hl : ∀ i, Real.sqrt k * avg p (z i) ≤ 1 / m)
    (hc : ∀ i j, |avg p (fun x => z i x * z j x)| ≤ 1)
    (hd : ∀ i j, i ≠ j → |avg p (fun x => z i x * z j x)| ≤ 1 / m)
    (A : Finset (Fin k → X)) (hA : ∀ ω ∈ A, ∀ i, 0 < ∑ a, z i (ω a)) :
    ∑ ω ∈ A, iid p k ω ≤ 486 / m := by
  sorry
end

section
theorem diameterObstruction {V : Type} [Fintype V] [DecidableEq V]
    (T : WeightedTree V) (i j : V) (k : ℕ) (ne : i ≠ j) (hk : 0 < k)
    (small : Real.exp (-T.distance i j) ^ 2 ≤ 1/2) :
    T.allFiniteProbability k ≤ 1 - Real.exp (-2 * k * Real.exp (-T.distance i j) ^ 2) / 4 := by
  sorry
end

section
variable {X : Type} [Fintype X]
theorem signed_deviation (p f : X → ℝ) (hp : law p) (hf : ∀ x, |f x| = 1)
    (r : ℝ) (hr : avg p f = r) (hb : |r| ≤ 1)
    (δ σ : ℝ) (hd : 0 ≤ δ) (du : δ ≤ 1) (hs : |σ| = 1)
    (k : ℕ) (hk : 0 < k) :
    avg (iid p k) (fun ω => Real.exp ((k:ℝ) * (δ/2 * (σ * ((∑ i, f (ω i)) / k - r)) - δ^2/2)))
      ≤ Real.exp (-(k:ℝ) * δ^2 / 4) := by
  sorry
end

section
variable {X : Type} [Fintype X]
theorem log_accuracy (y d a : ℝ) (ha : 0 < a)
    (err : |y - Real.exp (-d)| ≤ min 1 a * Real.exp (-d) / 20) :
    0 < y ∧ |-Real.log y - d| ≤ a / 16 := by
  sorry
end

section
theorem pathAccuracy {V : Type} [Fintype V] [DecidableEq V]
    (T : WeightedTree V) (k : ℕ) (a : ℝ) (hk : 0 < k) (ha : 0 < a) :
    1 - ∑ i : V, ∑ j : V, pairTail k a (T.distance i j) ≤ T.goodMatrixProbability k a := by
  sorry
end

section
theorem dominatedAccuracy {V : Type} [Fintype V] [DecidableEq V]
    (T U : WeightedTree V) (k : ℕ) (a : ℝ) (hk : 0 < k) (ha : 0 < a)
    (h : ∀ i j, U.distance i j ≤ T.distance i j) :
    T.accuracyFloor k a ≤ U.goodMatrixProbability k a := by
  sorry
end

section
theorem diameterFloor {V : Type} [Fintype V] [DecidableEq V]
    (T : WeightedTree V) (k : ℕ) (a : ℝ) :
    1 - recoveryFailureBound (Fintype.card V) k a T.diameter ≤ T.accuracyFloor k a := by
  sorry
end

section
theorem weightedAccuracy {V : Type} [Fintype V] [DecidableEq V]
    (T : WeightedTree V) (k : ℕ) (a : ℝ) (hn : 4 ≤ Fintype.card V) (hk : 0 < k) (ha : 0 < a)
    (hbound : ∀ S ∈ T.splits, a ≤ T.length S) :
    1 - recoveryFailureBound (Fintype.card V) k a T.diameter ≤ T.goodMatrixProbability k a := by
  sorry
end

section
theorem finiteSaturation {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    (T : WeightedTree V) (k m : ℕ) (B : ℝ) (hk : 0 < k) (hm : 0 < m)
    (hB : 0 < B) (hbound : ∀ S ∈ T.splits, T.length S ≤ B)
    (hs : (2 * (m : ℝ) + 2) * (B + Real.log m + 1) ≤ T.diameter - Real.log k / 2) :
    T.allFiniteProbability k ≤ 486 / m := by
  sorry
end

section
theorem farDiameterSaturation (B : ℝ) (hB : 0 < B) :
    ∀ ε : ℝ, 0 < ε → ∃ R : ℝ,
      ∀ (n : ℕ) (T : WeightedTree (Fin (n + 4))) (k : ℕ), 0 < k →
        (∀ S ∈ T.splits, T.length S ≤ B) → R ≤ T.diameter - Real.log k / 2 →
        T.allFiniteProbability k ≤ ε := by
  sorry
end

section
theorem treeBounds (E : WeightedExperiment)
    (tree : ∀ n, 4 ≤ n → E.Model n → WeightedTree (Fin n)) (B : ℝ) (hB : 0 < B)
    (hm : E.treeModel B tree) : E.thresholdBounds := by
  sorry
end

section
theorem weightedLimit (E : WeightedExperiment) (hE : E.thresholdBounds)
    (k : ℕ → ℕ) (s : ℕ → ℝ) (F : ℝ → ℝ) (c : ℝ) (hk : ∀ n, 0 < k n)
    (hs : Tendsto s atTop atTop)
    (hbuffer : Tendsto (fun n : ℕ =>
      (Real.log (Real.log n) + 2 * |Real.log (min 1 (E.minLength n))|) / s n) atTop (nhds 0))
    (hscale : Tendsto (fun n : ℕ => Real.log (k n) / s n) atTop (nhds c))
    (hF : ContinuousAt F c)
    (hdiam : ∀ d : ℝ, ContinuousAt F d →
      Tendsto (fun n => E.shortMass n (d * s n)) atTop (nhds (F d)))
    (hleft : ∀ η : ℝ, 0 < η → ∃ d ∈ Set.Ioo (c - η) c, ContinuousAt F d)
    (hright : ∀ η : ℝ, 0 < η → ∃ d ∈ Set.Ioo c (c + η), ContinuousAt F d) :
    Tendsto (fun n => E.jointSuccess n (k n)) atTop (nhds (F c)) := by
  sorry
end

section
theorem uniformSharpCurve (E : WeightedExperiment) (hE : E.thresholdBounds)
    (k : ℕ → ℕ) (F : ℝ → ℝ) (c μ a : ℝ) (hk : ∀ n, 0 < k n)
    (hμ : 0 < μ) (ha : 0 < a) (hmin : ∀ n, a ≤ E.minLength n)
    (hc : Tendsto (fun n : ℕ => Real.log (k n) / Real.sqrt n) atTop (nhds c))
    (hF : Continuous F)
    (hdiam : ∀ d : ℝ, Tendsto (fun n => E.shortMass n (d * Real.sqrt n)) atTop
      (nhds (F (d / (4 * Real.sqrt 2 * μ))))) :
    Tendsto (fun n => E.jointSuccess n (k n)) atTop
      (nhds (F (c / (4 * Real.sqrt 2 * μ)))) := by
  sorry
end

section
theorem yuleSharpExponent (E : WeightedExperiment) (hE : E.thresholdBounds)
    (k : ℕ → ℕ) (c v a : ℝ) (hk : ∀ n, 0 < k n) (hv : 0 < v)
    (ha : 0 < a) (hmin : ∀ n, a ≤ E.minLength n)
    (hc : Tendsto (fun n : ℕ => Real.log (k n) / Real.log n) atTop (nhds c))
    (hdiam : ∀ d : ℝ, d ≠ 4 * v →
      Tendsto (fun n => E.shortMass n (d * Real.log n)) atTop
        (nhds (if d < 4 * v then 0 else 1))) :
    (c < 4 * v → Tendsto (fun n => E.jointSuccess n (k n)) atTop (nhds 0)) ∧
    (4 * v < c → Tendsto (fun n => E.jointSuccess n (k n)) atTop (nhds 1)) := by
  sorry
end

section
theorem windowFloor {V : Type} [Fintype V] [DecidableEq V]
    (T : WeightedTree V) (k : ℕ) (a b p h C : ℝ) (hk : 0 < k)
    (ha : 0 < a) (hb : a ≤ b) (hp : 0 < p) (hw : regularWindow T p h C) :
    1 - C * Real.exp (p * (Real.log (2048 * p / (min 1 a)^2) -
      (Real.log k - 4*h))) ≤ T.accuracyFloor k b := by
  sorry
end

section
theorem windowRecovery {V : Type} [Fintype V] [DecidableEq V]
    (T : WeightedTree V) (k : ℕ) (a b p h C : ℝ) (hk : 0 < k)
    (ha : 0 < a) (hb : a ≤ b) (hp : 0 < p) (hw : regularWindow T p h C) :
    1 - C * Real.exp (p * (Real.log (2048 * p / (min 1 a)^2) -
      (Real.log k - 4*h))) ≤ T.goodMatrixProbability k b := by
  sorry
end

section
theorem windowObstruction {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    (T : WeightedTree V) (k : ℕ) (h C L : ℝ) (hk : 0 < k)
    (hD : 2 * h - C ≤ T.diameter) (hh : 1 ≤ 2*h - C)
    (hL : Real.log k - 4*h ≤ L) :
    T.allFiniteProbability k ≤ 1 - Real.exp (-2 * Real.exp (L + 2*C)) / 4 := by
  sorry
end

section
theorem windowConfidence (E : WeightedExperiment)
    (tree : ∀ n, 4 ≤ n → E.Model n → WeightedTree (Fin n))
    (B a p : ℝ) (h : ℕ → ℝ) (hB : 0 < B) (ha : 0 < a) (hp : 0 < p)
    (hmin : ∀ n, a ≤ E.minLength n)
    (hm : E.treeModel B tree) (hw : E.windowLaw tree p h)
    (hh : Tendsto h atTop atTop) :
    (∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ᶠ n in atTop, ∀ k : ℕ, 0 < k →
      (Real.log k - 4*h n ≤ -R → E.jointSuccess n k ≤ ε) ∧
      (R ≤ Real.log k - 4*h n → 1 - ε ≤ E.jointSuccess n k)) ∧
    (∀ L : ℝ, ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop, ∀ k : ℕ, 0 < k →
      Real.log k - 4*h n ≤ L → E.jointSuccess n k ≤ 1 - δ) := by
  sorry
end

section
theorem criticalConsistency (E : WeightedExperiment)
    (tree : ∀ n, 4 ≤ n → E.Model n → WeightedTree (Fin n))
    (B a p : ℝ) (h : ℕ → ℝ) (hB : 0 < B) (ha : 0 < a) (hp : 0 < p)
    (hmin : ∀ n, a ≤ E.minLength n)
    (hm : E.treeModel B tree) (hw : E.windowLaw tree p h)
    (hh : Tendsto h atTop atTop)
    (k : ℕ → ℕ) (hk : ∀ n, 0 < k n) :
    (Tendsto (fun n => E.jointSuccess n (k n)) atTop (nhds 1) ↔
       Tendsto (fun n => Real.log (k n) - 4*h n) atTop atTop) ∧
    (Tendsto (fun n => Real.log (k n) - 4*h n) atTop atBot →
       Tendsto (fun n => E.jointSuccess n (k n)) atTop (nhds 0)) := by
  sorry
end

section
theorem heightWindow {V : Type} [Fintype V] [DecidableEq V] (T : WeightedTree V)
    (p h C : ℝ) (hp : 0 < p) (hd : 2*h - C ≤ T.diameter)
    (H : V → ℝ) (bound : ∀ i j, T.distance i j ≤ H i + H j)
    (hsum : ∑ i, Real.exp (2*p*(H i - h)) ≤ C) :
    regularWindow T p h (C + C^2) := by
  sorry
end

section
theorem yuleWindow (E : WeightedExperiment)
    (tree : ∀ n, 4 ≤ n → E.Model n → WeightedTree (Fin n))
    (B a v θ : ℝ) (hB : 0 < B) (ha : 0 < a) (hv : 0 < v) (hθ : 0 < θ)
    (hmin : ∀ n, a ≤ E.minLength n) (hm : E.treeModel B tree)
    (hlaw : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, ∀ hn : 4 ≤ n,
      ∃ A : Set (E.Model n), @MeasurableSet _ (E.measurableModel n) A ∧
      1 - ε ≤ (E.law n A).toReal ∧ ∀ t ∈ A,
        let T := tree n hn t
        let h := v * Real.log n - (3/(2*θ)) * Real.log (Real.log n)
        2*h - C ≤ T.diameter ∧ ∃ H : Fin n → ℝ, (∀ i j, T.distance i j ≤ H i + H j) ∧
          ∑ i, Real.exp (2*θ*(H i - h)) ≤ C)
    (k : ℕ → ℕ) (hk : ∀ n, 0 < k n) :
    let gap := fun n => Real.log (k n) - 4*v * Real.log n + 6/θ * Real.log (Real.log n)
    (Tendsto (fun n => E.jointSuccess n (k n)) atTop (nhds 1) ↔
       Tendsto gap atTop atTop) ∧
    (Tendsto gap atTop atBot → Tendsto (fun n => E.jointSuccess n (k n)) atTop (nhds 0)) := by
  sorry
end

end RandomTreeDistanceChallenge
