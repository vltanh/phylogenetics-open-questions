import Mathlib

open Filter Set MeasureTheory
open scoped BigOperators Topology Classical

namespace SaturationPriors

def IsLaw {Ω : Type*} [Fintype Ω] (p : Ω → ℝ) : Prop :=
  (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1

noncomputable def affinity {Ω : Type*} [Fintype Ω] (p q : Ω → ℝ) : ℝ :=
  ∑ i, Real.sqrt (p i) * Real.sqrt (q i)

noncomputable def distance {Ω : Type*} [Fintype Ω] (p q : Ω → ℝ) : ℝ :=
  Real.sqrt (∑ i, (Real.sqrt (p i) - Real.sqrt (q i)) ^ 2)

noncomputable def iidLaw {Ω : Type*} (p : Ω → ℝ) (n : ℕ) (x : Fin n → Ω) : ℝ :=
  ∏ i, p (x i)

def nearZero : Filter ℝ := nhdsWithin 0 (Ioi 0)

open scoped Real in
noncomputable def tailDensity (d : ℝ → ℝ) (t₀ w b t : ℝ) : ℝ :=
  w * b * (d t ^ (b - 1)) * (-deriv d t) / (d t₀ ^ b)

open scoped Real in
noncomputable def tailMass (d : ℝ → ℝ) (t₀ w b t : ℝ) : ℝ :=
  w * ((d t / d t₀) ^ b)

def asymptoticRatio (l : Filter ℝ) (f g : ℝ → ℝ) : Prop :=
  Tendsto (fun x => f x / g x) l (𝓝 1)

open scoped Real in
def powerDistance (d : ℝ → ℝ) (s : ℝ) : Prop :=
  ∃ C > 0, asymptoticRatio atTop d (fun t => C * t ^ (-s)) ∧
    asymptoticRatio atTop (fun t => -deriv d t) (fun t => C * s * t ^ (-s - 1))

def expDistance (d : ℝ → ℝ) («λ» : ℝ) : Prop :=
  ∃ C > 0, asymptoticRatio atTop d (fun t => C * Real.exp (-«λ» * t)) ∧
    asymptoticRatio atTop (fun t => -deriv d t) (fun t => C * «λ» * Real.exp (-«λ» * t))

noncomputable def leadingExponent (q r : ℝ) : ℝ := if q = 0 then r else 2 * r

noncomputable def leadingCoefficient (q a : ℝ) : ℝ :=
  if q = 0 then a else a ^ 2 / (4 * q)

def HasExponent {Ω : Type*} (active : Finset Ω) (q r : Ω → ℝ) (k : ℝ) : Prop :=
  (∃ i ∈ active, leadingExponent (q i) (r i) = k) ∧
    ∀ i ∈ active, k ≤ leadingExponent (q i) (r i)

def assignmentLikelihood {Ω : Type*} [Fintype Ω] (p : Ω → ℝ) (counts : Ω → ℕ) : ℝ :=
  ∏ i, p i ^ counts i

structure RootedTree (v l : ℕ) where
  root : Fin v
  parent : Fin v → Fin v
  depth : Fin v → ℕ
  parent_lower : ∀ i ≠ root, depth (parent i) < depth i
  leaf : Fin l ↪ Fin v
  leaf_terminal : ∀ i : Fin l, ∀ j ≠ root, parent j ≠ leaf i

def RootedTree.Below {v l : ℕ} (T : RootedTree v l) (i j : Fin v) : Prop :=
  Relation.ReflTransGen (fun a c => c ≠ T.root ∧ T.parent c = a) i j

def RootedTree.LeavesOnBothSides {v l : ℕ} (T : RootedTree v l) (e : Fin v) : Prop :=
  e ≠ T.root ∧ (∃ i, T.Below e (T.leaf i)) ∧ (∃ j, ¬ T.Below e (T.leaf j))

structure ReversibleQ (a : ℕ) where
  pi : Fin a → ℝ
  pi_total : ∑ i, pi i = 1
  pi_positive : ∀ i, 0 < pi i
  Q : Matrix (Fin a) (Fin a) ℝ
  row_sum : ∀ i, ∑ j, Q i j = 0
  offdiag : ∀ i j, i ≠ j → 0 ≤ Q i j
  balance : ∀ i j, pi i * Q i j = pi j * Q j i
  irreducible : ∀ i j, Relation.ReflTransGen (fun x y => x ≠ y ∧ 0 < Q x y) i j
  mean_rate_one : -(∑ i, pi i * Q i i) = 1

def QEigenfunction {a : ℕ} (Q : Matrix (Fin a) (Fin a) ℝ) («λ» : ℝ) (f : Fin a → ℝ) : Prop :=
  f ≠ 0 ∧ ∀ i, ∑ j, Q i j * f j = -«λ» * f i

def IsSpectralGap {a : ℕ} (Q : ReversibleQ a) («λ» : ℝ) : Prop :=
  0 < «λ» ∧ (∃ f, QEigenfunction Q.Q «λ» f) ∧
    ∀ l > 0, (∃ f, QEigenfunction Q.Q l f) → «λ» ≤ l

abbrev SitePattern (a l : ℕ) := Fin l → Fin a

noncomputable def siteWithTransitions {a v l : ℕ} (T : RootedTree v l)
    (pi : Fin a → ℝ) (P : Fin v → Matrix (Fin a) (Fin a) ℝ)
    (pattern : SitePattern a l) : ℝ :=
  ∑ x : Fin v → Fin a,
    if ∀ i, x (T.leaf i) = pattern i then
      pi (x T.root) * ∏ j ∈ Finset.univ.erase T.root, P j (x (T.parent j)) (x j)
    else 0

noncomputable def transitions {a v : ℕ} (Q : Matrix (Fin a) (Fin a) ℝ)
    (length : Fin v → ℝ) (rate : ℝ) (j : Fin v) : Matrix (Fin a) (Fin a) ℝ :=
  NormedSpace.exp ((rate * length j) • Q)

noncomputable def treeLaw {a v l : ℕ} (T : RootedTree v l)
    (pi : Fin a → ℝ) (Q : Matrix (Fin a) (Fin a) ℝ)
    (length : Fin v → ℝ) (rate : ℝ) : SitePattern a l → ℝ :=
  siteWithTransitions T pi (transitions Q length rate)

noncomputable def cutLaw {a v l : ℕ} (T : RootedTree v l) (Q : ReversibleQ a)
    (length : Fin v → ℝ) (e : Fin v) (rate : ℝ) : SitePattern a l → ℝ :=
  siteWithTransitions T Q.pi (fun j =>
    if j = e then fun _ y => Q.pi y else transitions Q.Q length rate j)

noncomputable def gammaMixture {Ω : Type*} (family : ℝ → Ω → ℝ) (α : ℝ) (x : Ω) : ℝ :=
  ∫ r in Ioi 0, ProbabilityTheory.gammaPDFReal α α r * family r x

structure FiniteRates (m : ℕ) where
  rate : Fin m → ℝ
  weight : Fin m → ℝ
  rate_positive : ∀ i, 0 < rate i
  weight_positive : ∀ i, 0 < weight i
  total_weight : ∑ i, weight i = 1

noncomputable def finiteMixture {Ω : Type*} {m : ℕ}
    (R : FiniteRates m) (family : ℝ → Ω → ℝ) (x : Ω) : ℝ :=
  ∑ i, R.weight i * family (R.rate i) x

noncomputable def generator {a : ℕ} (pi : Fin a → ℝ)
    (s : Fin a → Fin a → ℝ) : Matrix (Fin a) (Fin a) ℝ :=
  fun i j => if i = j then -(∑ k ∈ Finset.univ.erase i, s i k * pi k) else s i j * pi j

noncomputable def normalize {a : ℕ} (pi : Fin a → ℝ)
    (Q : Matrix (Fin a) (Fin a) ℝ) : Matrix (Fin a) (Fin a) ℝ :=
  (-(∑ i, pi i * Q i i))⁻¹ • Q

-- State order A,C,G,T. The two transitions preserve parity.
def transitionPair (i j : Fin 4) : Prop := i ≠ j ∧ i.val % 2 = j.val % 2

noncomputable def uniformFour : Fin 4 → ℝ := fun _ => 1 / 4

noncomputable def k80AtGauge (u : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  normalize uniformFour (generator uniformFour (fun i j =>
    if transitionPair i j then 1 else u))

def unorderedPair (a b i j : Fin 4) : Prop :=
  (i = a ∧ j = b) ∨ (i = b ∧ j = a)

noncomputable def gtrAtGauge (pi : Fin 4 → ℝ) (s : Fin 4 → Fin 4 → ℝ)
    (a b : Fin 4) (u : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  normalize pi (generator pi (fun i j => if unorderedPair a b i j then 1 else u * s i j))

open scoped Real

theorem product_affinity {Ω : Type*} [Fintype Ω] (p q : Ω → ℝ)
    (hp : IsLaw p) (hq : IsLaw q) (n : ℕ) :
    affinity (iidLaw p n) (iidLaw q n) = (1 - distance p q ^ 2 / 2) ^ n := by
  sorry

theorem calibrated_tail (d : ℝ → ℝ) (t₀ w b : ℝ)
    (hb : 0 < b) (hw : 0 < w) (hw₁ : w < 1)
    (hpos : ∀ t ≥ t₀, 0 < d t)
    (hd : ContDiffOn ℝ 1 d (Ici t₀))
    (hdec : StrictAntiOn d (Ici t₀)) (hlim : Tendsto d atTop (𝓝 0))
    (t : ℝ) (ht : t₀ ≤ t) :
    IntegrableOn (tailDensity d t₀ w b) (Ioi t) ∧
      (∫ x in Ioi t, tailDensity d t₀ w b x) = tailMass d t₀ w b t := by
  sorry

theorem finite_pattern_expansion {Ω : Type*} [Fintype Ω] (p : ℝ → Ω → ℝ)
    (q : Ω → ℝ) (active : Finset Ω) (a r : Ω → ℝ) (k : ℝ)
    (hq : IsLaw q) (hp : ∀ᶠ u in nearZero, IsLaw (p u))
    (hdiff : ∀ i, ∀ᶠ u in nearZero, DifferentiableAt ℝ (fun v => p v i) u)
    (hactive : ∀ i ∈ active, 0 < r i ∧ a i ≠ 0 ∧
      asymptoticRatio nearZero (fun u => p u i - q i) (fun u => a i * u ^ r i) ∧
      asymptoticRatio nearZero (fun u => deriv (fun v => p v i) u)
        (fun u => r i * a i * u ^ (r i - 1)))
    (hinactive : ∀ i ∉ active, ∀ᶠ u in nearZero, p u i = q i)
    (hk : HasExponent active q r k) :
    let C := ∑ i ∈ active.filter (fun i => leadingExponent (q i) (r i) = k),
      leadingCoefficient (q i) (a i)
    0 < C ∧
      asymptoticRatio nearZero (fun u => distance (p u) q)
        (fun u => Real.sqrt C * u ^ (k / 2)) ∧
      asymptoticRatio nearZero (fun u => deriv (fun v => distance (p v) q) u)
        (fun u => Real.sqrt C * (k / 2) * u ^ (k / 2 - 1)) := by
  classical
  sorry

theorem power_calibrated_density (d : ℝ → ℝ) (s t₀ w b : ℝ)
    (hs : 0 < s) (hw : 0 < w) (hb : 0 < b) (h₀ : 0 < d t₀)
    (hd : powerDistance d s) :
    ∃ C > 0, asymptoticRatio atTop (tailDensity d t₀ w b)
      (fun t => C * t ^ (-1 - b * s)) := by
  sorry

theorem exponential_calibrated_density (d : ℝ → ℝ) («λ» t₀ w b : ℝ)
    (hRate : 0 < «λ») (hw : 0 < w) (hb : 0 < b) (h₀ : 0 < d t₀)
    (hd : expDistance d «λ») :
    ∃ C > 0, asymptoticRatio atTop (tailDensity d t₀ w b)
      (fun t => C * Real.exp (-b * «λ» * t)) := by
  sorry

theorem likelihood_power {Ω : Type*} [Fintype Ω] (p : ℝ → Ω → ℝ)
    (q a r : Ω → ℝ) (counts : Ω → ℕ)
    (hq : IsLaw q)
    (hpos : ∀ i, q i > 0 → Tendsto (fun t => p t i) atTop (𝓝 (q i)))
    (hzero : ∀ i, q i = 0 → counts i > 0 → 0 < a i ∧ 0 < r i ∧
      asymptoticRatio atTop (fun t => p t i) (fun t => a i * t ^ (-r i))) :
    let M : ℝ := ∑ i, if q i = 0 then (counts i : ℝ) * r i else 0
    ∃ C > 0, asymptoticRatio atTop (fun t => assignmentLikelihood (p t) counts)
      (fun t => C * t ^ (-M)) := by
  classical
  sorry

theorem posterior_moment_threshold (L prior : ℝ → ℝ) (M s b C D j : ℝ)
    (hC : 0 < C) (hD : 0 < D) (hM : 0 ≤ M) (hs : 0 < s) (hb : 0 < b)
    (hj : 0 < j) (hmL : Measurable L) (hmP : Measurable prior)
    (hL : asymptoticRatio atTop L (fun t => C * t ^ (-M)))
    (hP : asymptoticRatio atTop prior (fun t => D * t ^ (-1 - b * s))) :
    (∃ c > 0, IntegrableOn (fun t => t ^ j * L t * prior t) (Ioi c)) ↔
      j < M + b * s := by
  sorry

theorem constant_rate_branch {a v l : ℕ} (T : RootedTree v l)
    (Q : ReversibleQ a) (len : Fin v → ℝ) (e : Fin v) («λ» : ℝ)
    (he : T.LeavesOnBothSides e) (hpositive : ∀ i ≠ T.root, 0 < len i)
    (hgap : IsSpectralGap Q «λ») :
    expDistance (fun t =>
      distance (treeLaw T Q.pi Q.Q (Function.update len e t) 1) (cutLaw T Q len e 1)) «λ» := by
  sorry

theorem gamma_rate_branch {a v l : ℕ} (T : RootedTree v l)
    (Q : ReversibleQ a) (len : Fin v → ℝ) (e : Fin v) (α : ℝ)
    (he : T.LeavesOnBothSides e) (hpositive : ∀ i ≠ T.root, 0 < len i)
    (ha : 2 ≤ a) (hα : 0 < α) :
    powerDistance (fun t =>
      distance (gammaMixture (treeLaw T Q.pi Q.Q (Function.update len e t)) α)
        (gammaMixture (cutLaw T Q len e) α)) α := by
  sorry

theorem gamma_shape_saturation {a v l : ℕ} (T : RootedTree v l)
    (Q : ReversibleQ a) (len : Fin v → ℝ)
    (hpositive : ∀ i ≠ T.root, 0 < len i) (ha : 2 ≤ a) (hl : 2 ≤ l) :
    powerDistance (fun α =>
      distance (gammaMixture (treeLaw T Q.pi Q.Q len) α) (treeLaw T Q.pi Q.Q len 1)) 1 := by
  sorry

theorem k80_ratio_saturation {v l m : ℕ} (T : RootedTree v l)
    (len : Fin v → ℝ) (R : FiniteRates m)
    (hpositive : ∀ i ≠ T.root, 0 < len i) (hl : 2 ≤ l) :
    powerDistance (fun κ =>
      distance (finiteMixture R (treeLaw T uniformFour (k80AtGauge κ⁻¹) len))
        (finiteMixture R (treeLaw T uniformFour (k80AtGauge 0) len))) (1 / 2) := by
  sorry

theorem gtr_ratio_saturation {v l m : ℕ} (T : RootedTree v l)
    (len : Fin v → ℝ) (R : FiniteRates m) (pi : Fin 4 → ℝ)
    (s : Fin 4 → Fin 4 → ℝ) (a b : Fin 4)
    (hpositive : ∀ i ≠ T.root, 0 < len i) (hl : 2 ≤ l)
    (hpi : IsLaw pi) (hpospi : ∀ i, 0 < pi i) (hab : a ≠ b)
    (hs : ∀ i j, s i j = s j i) (hpos : ∀ i j, i ≠ j → 0 < s i j) :
    powerDistance (fun r =>
      distance (finiteMixture R (treeLaw T pi (gtrAtGauge pi s a b r⁻¹) len))
        (finiteMixture R (treeLaw T pi (gtrAtGauge pi s a b 0) len))) (1 / 2) := by
  sorry

end SaturationPriors
