import Mathlib

/-! Definitions only. Rows are coefficients of linear diversity indices. -/
namespace ReverseIndicesChallenge
noncomputable section
attribute [local instance] Classical.propDecidable
open scoped BigOperators

variable {X : Type*} [Fintype X] [DecidableEq X]

def mass (A : Finset X) (g : X → ℝ) : ℝ := ∑ x ∈ A, g x

def Complete (g : X → ℝ) : Prop := (∑ x, g x) = 1

def Supported (A : Finset X) (g : X → ℝ) : Prop := ∀ x, x ∉ A → g x = 0

def LocalRow (A : Finset X) (g : X → ℝ) : Prop := Complete g ∧ Supported A g

def Probability (g : X → ℝ) : Prop := Complete g ∧ ∀ x, 0 ≤ g x

def LocalProbability (A : Finset X) (g : X → ℝ) : Prop :=
  LocalRow A g ∧ ∀ x, 0 ≤ g x

def mix (p : ℝ) (h k : X → ℝ) (x : X) : ℝ := p * h x + (1 - p) * k x

def uniformRow (A : Finset X) (x : X) : ℝ :=
  if x ∈ A then 1 / (A.card : ℝ) else 0

def pointRow (a : X) (x : X) : ℝ := if x = a then 1 else 0

def normalizedRow (A : Finset X) (g : X → ℝ) (x : X) : ℝ :=
  if x ∈ A then g x / mass A g else 0

/-- Uniform choice in the exactly characterized zero-mass fiber. -/
def reverseRow (A : Finset X) (g : X → ℝ) : X → ℝ :=
  if mass A g = 0 then uniformRow A else normalizedRow A g

/-- The full cluster has no proper associated split, so its row is a stated convention. -/
def clusterRow (C : Finset X) (g : X → ℝ) : X → ℝ :=
  if C = Finset.univ then uniformRow C else reverseRow C g

/-- A complete supported row for every signed input, including singular side masses.
It is an affine correction, not an asserted inverse of a fixed half-lift. -/
def affineRow (A : Finset X) (g : X → ℝ) (x : X) : ℝ :=
  if x ∈ A then 2 * g x + (1 - 2 * mass A g) / (A.card : ℝ) else 0

def score {I : Type*} [Fintype I] (K : I → X → ℝ) (w : I → ℝ) (x : X) : ℝ :=
  ∑ i, w i * K i x

def fpSplitRow (A : Finset X) : X → ℝ :=
  mix (1 / 2) (uniformRow A) (uniformRow Aᶜ)

def shapleySplitRow (A : Finset X) : X → ℝ :=
  mix ((Aᶜ.card : ℝ) / Fintype.card X) (uniformRow A) (uniformRow Aᶜ)

/-- Literal separation of the two endpoints of an unordered pair coordinate. -/
def cutCoeff {E : Type*} (u v : E → X) (A : Finset X) (e : E) : ℝ :=
  if (u e ∈ A ∧ v e ∉ A) ∨ (v e ∈ A ∧ u e ∉ A) then 1 else 0

def cutValue {E : Type*} [Fintype E] (u v : E → X)
    (A : Finset X) (t : E → ℝ) : ℝ := ∑ e, cutCoeff u v A e * t e

def pauplinRow {E : Type*} [Fintype E] (u v : E → X)
    (A : Finset X) (t : E → ℝ) (x : X) : ℝ :=
  (∑ e, if u e = x ∨ v e = x then cutCoeff u v A e * t e else 0) / 2

def cutMatrix {S E : Type*} (u v : E → X) (A : S → Finset X) : Matrix S E ℝ :=
  fun s e => cutCoeff u v (A s) e

/-- The published nested sum; no independent index is substituted. -/
def sourcePauplin {S E : Type*} [Fintype S] [Fintype E]
    (u v : E → X) (A : S → Finset X) (R : Matrix E S ℝ) (s : S) (x : X) : ℝ :=
  (∑ e, if u e = x ∨ v e = x then ∑ j, cutMatrix u v A s e * R e j else 0) / 2

end
end ReverseIndicesChallenge

namespace ReverseIndicesChallenge
noncomputable section
open scoped BigOperators

variable {X : Type*} [Fintype X] [DecidableEq X]

theorem mass_add_compl (A : Finset X) (g : X → ℝ) :
    mass A g + mass Aᶜ g = ∑ x, g x := by
  sorry

theorem mass_nonneg (A : Finset X) (g : X → ℝ) (hg : ∀ x, 0 ≤ g x) :
    0 ≤ mass A g := by
  sorry

theorem complete_mass_compl (A : Finset X) (g : X → ℝ) (hg : Complete g) :
    mass Aᶜ g = 1 - mass A g := by
  sorry

theorem supported_mass_compl (A : Finset X) (g : X → ℝ) (hg : Supported A g) :
    mass Aᶜ g = 0 := by
  sorry

theorem local_mass (A : Finset X) (g : X → ℝ) (hg : LocalRow A g) :
    mass A g = 1 := by
  sorry

theorem mass_mix (A : Finset X) (p : ℝ) (h k : X → ℝ) :
    mass A (mix p h k) = p * mass A h + (1 - p) * mass A k := by
  sorry

theorem mass_linear (A : Finset X) (g z : X → ℝ) (a b : ℝ) :
    mass A (fun x => a*g x+b*z x) = a*mass A g+b*mass A z := by
  sorry

theorem mix_complete (p : ℝ) (h k : X → ℝ) (hh : Complete h) (hk : Complete k) :
    Complete (mix p h k) := by
  sorry

theorem local_mix_mass (A : Finset X) (p : ℝ) (h k : X → ℝ)
    (hh : LocalRow A h) (hk : LocalRow Aᶜ k) :
    mass A (mix p h k) = p := by
  sorry

theorem mix_nonneg (p : ℝ) (h k : X → ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (hh : ∀ x, 0 ≤ h x) (hk : ∀ x, 0 ≤ k x) : ∀ x, 0 ≤ mix p h k x := by
  sorry

theorem uniform_local (A : Finset X) (hA : A.Nonempty) :
    LocalProbability A (uniformRow A) := by
  sorry

theorem normalized_local (A : Finset X) (g : X → ℝ) (ha : mass A g ≠ 0) :
    LocalRow A (normalizedRow A g) := by
  sorry

theorem normalized_nonneg (A : Finset X) (g : X → ℝ) (hg : ∀ x, 0 ≤ g x) :
    ∀ x, 0 ≤ normalizedRow A g x := by
  sorry

theorem zero_mass_nonnegative (A : Finset X) (g : X → ℝ)
    (hg : ∀ x, 0 ≤ g x) (hz : mass A g = 0) : ∀ x ∈ A, g x = 0 := by
  sorry

theorem reverse_local (A : Finset X) (hA : A.Nonempty) (g : X → ℝ) :
    LocalRow A (reverseRow A g) := by
  sorry

theorem reverse_nonnegative (A : Finset X) (hA : A.Nonempty) (g : X → ℝ)
    (hg : ∀ x, 0 ≤ g x) : LocalProbability A (reverseRow A g) := by
  sorry

/-- Exact scalar reconstruction on one side, including a zero-mass side. -/
theorem reverse_scaled (A : Finset X) (g : X → ℝ)
    (hz : mass A g = 0 → ∀ x ∈ A, g x = 0) (x : X) :
    mass A g * reverseRow A g x = if x ∈ A then g x else 0 := by
  sorry

theorem reverse_mix (A : Finset X) (g : X → ℝ) (hg : Complete g)
    (hzA : mass A g = 0 → ∀ x ∈ A, g x = 0)
    (hzB : mass Aᶜ g = 0 → ∀ x ∈ Aᶜ, g x = 0) :
    mix (mass A g) (reverseRow A g) (reverseRow Aᶜ g) = g := by
  sorry

/-- Every nonnegative complete split row has an exact local disintegration. -/
theorem probability_disintegration (A : Finset X) (hA : A.Nonempty) (hB : Aᶜ.Nonempty)
    (g : X → ℝ) (hg : Probability g) :
    0 ≤ mass A g ∧ mass A g ≤ 1 ∧
      LocalProbability A (reverseRow A g) ∧ LocalProbability Aᶜ (reverseRow Aᶜ g) ∧
      mix (mass A g) (reverseRow A g) (reverseRow Aᶜ g) = g := by
  sorry

/-- A fixed lift's mixing parameter is forced by the original split row. -/
theorem lift_forces_mass (A : Finset X) (g h k : X → ℝ) (p : ℝ)
    (hh : LocalRow A h) (hk : LocalRow Aᶜ k) (he : mix p h k = g) : mass A g = p := by
  sorry

theorem lift_forces_side (A : Finset X) (g h k : X → ℝ) (p : ℝ)
    (hk : Supported Aᶜ k) (he : mix p h k = g) (x : X) (hx : x ∈ A) :
    p * h x = g x := by
  sorry

theorem lift_unique_nonzero (A : Finset X) (g h k : X → ℝ) (p : ℝ)
    (hh : LocalRow A h) (hk : LocalRow Aᶜ k) (he : mix p h k = g) (hp : p ≠ 0) :
    h = normalizedRow A g := by
  sorry

theorem mix_swap (p : ℝ) (h k : X → ℝ) : mix (1 - p) k h = mix p h k := by
  sorry

theorem lift_unique_compl_nonzero (A : Finset X) (g h k : X → ℝ) (p : ℝ)
    (hh : LocalRow A h) (hk : LocalRow Aᶜ k) (he : mix p h k = g) (hp : 1 - p ≠ 0) :
    k = normalizedRow Aᶜ g := by
  sorry

/-- The only obstruction for signed rows is a nonzero restriction with zero side mass. -/
theorem signed_disintegration_iff (A : Finset X) (hA : A.Nonempty) (hB : Aᶜ.Nonempty)
    (g : X → ℝ) (hg : Complete g) :
    (∃ p h k, LocalRow A h ∧ LocalRow Aᶜ k ∧ mix p h k = g) ↔
      (mass A g = 0 → ∀ x ∈ A, g x = 0) ∧
      (mass Aᶜ g = 0 → ∀ x ∈ Aᶜ, g x = 0) := by
  sorry

/-- At a zero mixing parameter the entire local row is invisible to the lift. -/
theorem zero_fiber (h h' k : X → ℝ) : mix 0 h k = mix 0 h' k := by
  sorry

theorem one_fiber (h k k' : X → ℝ) : mix 1 h k = mix 1 h k' := by
  sorry

/-- Exact range of the half-lift used in the source paper. -/
theorem half_lift_range (A : Finset X) (hA : A.Nonempty) (hB : Aᶜ.Nonempty)
    (g : X → ℝ) (hg : Complete g) :
    (∃ h k, LocalRow A h ∧ LocalRow Aᶜ k ∧ mix (1 / 2) h k = g) ↔ mass A g = 1 / 2 := by
  sorry

theorem half_inverse_formula (A : Finset X) (g : X → ℝ) (hm : mass A g = 1 / 2)
    (x : X) : reverseRow A g x = if x ∈ A then 2 * g x else 0 := by
  sorry

/-- Uniform affine correction handles every signed row; no exact-lift claim is made here. -/
theorem affine_local (A : Finset X) (hA : A.Nonempty) (g : X → ℝ) :
    LocalRow A (affineRow A g) := by
  sorry

/-- The mass parameter exactly restores the information discarded by affine correction. -/
theorem affine_reconstruction (A : Finset X) (hA : A.Nonempty) (g : X → ℝ)
    (x : X) (hx : x ∈ A) :
    g x = affineRow A g x / 2 + (mass A g - 1/2) * uniformRow A x := by
  sorry

theorem affine_combination (A : Finset X) (g z : X → ℝ) (a b : ℝ)
    (hab : a+b = 1) (x : X) :
    affineRow A (fun y => a*g y+b*z y) x = a*affineRow A g x+b*affineRow A z x := by
  sorry

theorem affine_balanced (A : Finset X) (g : X → ℝ) (hm : mass A g = 1/2) :
    affineRow A g = reverseRow A g := by
  sorry

/-- Complete rows induce complete scores for every real weighting. -/
theorem score_complete {I : Type*} [Fintype I] (K : I → X → ℝ)
    (hK : ∀ i, Complete (K i)) (w : I → ℝ) :
    (∑ x, score K w x) = ∑ i, w i := by
  sorry

theorem score_linear {I : Type*} [Fintype I] (K : I → X → ℝ)
    (w z : I → ℝ) (a b : ℝ) (x : X) :
    score K (fun i => a*w i+b*z i) x = a*score K w x+b*score K z x := by
  sorry

theorem reverse_kernel_complete {I : Type*} [Fintype I] (A : I → Finset X)
    (hA : ∀ i, (A i).Nonempty) (G : I → X → ℝ) (w : I → ℝ) :
    (∑ x, score (fun i => reverseRow (A i) (G i)) w x) = ∑ i, w i := by
  sorry

theorem cluster_local (C : Finset X) (hC : C.Nonempty) (g : X → ℝ) :
    LocalRow C (clusterRow C g) := by
  sorry

theorem cluster_nonnegative (C : Finset X) (hC : C.Nonempty) (g : X → ℝ)
    (hg : ∀ x, 0 ≤ g x) : LocalProbability C (clusterRow C g) := by
  sorry

theorem cluster_kernel_complete {I : Type*} [Fintype I] (C : I → Finset X)
    (hC : ∀ i, (C i).Nonempty) (G : I → X → ℝ) (w : I → ℝ) :
    (∑ x, score (fun i => clusterRow (C i) (G i)) w x) = ∑ i, w i := by
  sorry

theorem cluster_kernel_linear {I : Type*} [Fintype I] (C : I → Finset X)
    (G : I → X → ℝ) (w z : I → ℝ) (a b : ℝ) (x : X) :
    score (fun i => clusterRow (C i) (G i)) (fun i => a*w i+b*z i) x =
      a*score (fun i => clusterRow (C i) (G i)) w x +
      b*score (fun i => clusterRow (C i) (G i)) z x := by
  sorry

theorem point_local (A : Finset X) (a : X) (ha : a ∈ A) :
    LocalProbability A (pointRow a) := by
  sorry

/-- Any linear transformation preserves the half-lift's midpoints. -/
theorem linear_map_midpoint (F : (X → ℝ) →ₗ[ℝ] (X → ℝ)) (h k : X → ℝ) :
    F (mix (1/2) h k) = mix (1/2) (F h) (F k) := by
  sorry

/-- No midpoint-preserving positive extension of the exact half-inverse exists when
the selected side has two taxa and the other side is nonempty. -/
theorem no_positive_midpoint_inverse (A : Finset X) (a a' b : X)
    (ha : a ∈ A) (ha' : a' ∈ A) (haa' : a ≠ a') (hb : b ∉ A)
    (F : (X → ℝ) → (X → ℝ))
    (hmid : ∀ x y, F (mix (1/2) (pointRow x) (pointRow y)) =
      mix (1/2) (F (pointRow x)) (F (pointRow y)))
    (hprob : ∀ x, Probability (F (pointRow x)))
    (hinv : ∀ h k, LocalProbability A h → LocalProbability Aᶜ k →
      F (mix (1/2) h k) = h) : False := by
  sorry

end
end ReverseIndicesChallenge

namespace ReverseIndicesChallenge
noncomputable section
open scoped BigOperators Matrix

variable {X : Type*} [Fintype X] [DecidableEq X]

theorem reverse_of_mix (A : Finset X) (h k : X → ℝ) (p : ℝ)
    (hh : LocalRow A h) (hk : LocalRow Aᶜ k) (hp : p ≠ 0) :
    reverseRow A (mix p h k) = h := by
  sorry

/-- The reverse of the source's unrooted Fair Proportion row is the cluster FP row. -/
theorem reverse_fp (A : Finset X) (hA : A.Nonempty) (hB : Aᶜ.Nonempty) :
    reverseRow A (fpSplitRow A) = uniformRow A := by
  sorry

/-- This is precisely the unequal side allocation in source equation (15). -/
theorem shapley_side_mass (A : Finset X) (hA : A.Nonempty) (hB : Aᶜ.Nonempty) :
    mass A (shapleySplitRow A) = (Aᶜ.card : ℝ) / Fintype.card X := by
  sorry

theorem reverse_shapley (A : Finset X) (hA : A.Nonempty) (hB : Aᶜ.Nonempty) :
    reverseRow A (shapleySplitRow A) = uniformRow A := by
  sorry

/-- Expansion into the literal Shapley split formula used in the source. -/
theorem shapley_formula (A : Finset X) (hA : A.Nonempty) (hB : Aᶜ.Nonempty) (x : X) :
    shapleySplitRow A x = if x ∈ A then
      (Aᶜ.card : ℝ) / ((Fintype.card X : ℝ) * A.card) else
      (A.card : ℝ) / ((Fintype.card X : ℝ) * Aᶜ.card) := by
  sorry

theorem cutCoeff_compl {E : Type*} (u v : E → X) (A : Finset X) (e : E) :
    cutCoeff u v Aᶜ e = cutCoeff u v A e := by
  sorry

theorem cutValue_compl {E : Type*} [Fintype E] (u v : E → X)
    (A : Finset X) (t : E → ℝ) : cutValue u v Aᶜ t = cutValue u v A t := by
  sorry

theorem pauplinRow_compl {E : Type*} [Fintype E] (u v : E → X)
    (A : Finset X) (t : E → ℝ) : pauplinRow u v Aᶜ t = pauplinRow u v A t := by
  sorry

/-- Each crossing pair contributes once to either side's coefficient sum. -/
theorem incident_cut_side {E : Type*} (u v : E → X) (hne : ∀ e, u e ≠ v e)
    (A : Finset X) (e : E) (z : ℝ) :
    (∑ x ∈ A, if u e = x ∨ v e = x then cutCoeff u v A e * z else 0) =
      cutCoeff u v A e * z := by
  sorry

theorem pauplin_side_mass {E : Type*} [Fintype E] (u v : E → X)
    (hne : ∀ e, u e ≠ v e) (A : Finset X) (t : E → ℝ) :
    mass A (pauplinRow u v A t) = cutValue u v A t / 2 := by
  sorry

theorem pauplin_complete {E : Type*} [Fintype E] (u v : E → X)
    (hne : ∀ e, u e ≠ v e) (A : Finset X) (t : E → ℝ)
    (ht : cutValue u v A t = 1) : Complete (pauplinRow u v A t) := by
  sorry

/-- The literal nested source formula factors through the inverse's row sums. -/
theorem source_factor {S E : Type*} [Fintype S] [Fintype E]
    (u v : E → X) (A : S → Finset X) (R : Matrix E S ℝ) (s : S) :
    sourcePauplin u v A R s = pauplinRow u v (A s) (fun e => ∑ j, R e j) := by
  sorry

theorem right_inverse_cut_constraint {S E : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    (u v : E → X) (A : S → Finset X) (R : Matrix E S ℝ)
    (hR : cutMatrix u v A * R = 1) (s : S) :
    cutValue u v (A s) (fun e => ∑ j, R e j) = 1 := by
  sorry

/-- Every generalized Pauplin row, circular or otherwise and even when signed, lies in
the exact range of the source's half-lift. -/
theorem source_half_mass {S E : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    (u v : E → X) (hne : ∀ e, u e ≠ v e) (A : S → Finset X)
    (R : Matrix E S ℝ) (hR : cutMatrix u v A * R = 1) (s : S) :
    Complete (sourcePauplin u v A R s) ∧ mass (A s) (sourcePauplin u v A R s) = 1/2 := by
  sorry

theorem source_reverse_formula {S E : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    (u v : E → X) (hne : ∀ e, u e ≠ v e) (A : S → Finset X)
    (R : Matrix E S ℝ) (hR : cutMatrix u v A * R = 1) (s : S) (x : X) :
    reverseRow (A s) (sourcePauplin u v A R s) x =
      if x ∈ A s then 2 * sourcePauplin u v A R s x else 0 := by
  sorry

end
end ReverseIndicesChallenge
