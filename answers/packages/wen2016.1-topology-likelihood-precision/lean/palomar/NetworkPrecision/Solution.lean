module

public import NetworkPrecision

set_option autoImplicit false

@[expose] public section

namespace NetworkPrecision
open Finset MeasureTheory Real
open scoped Classical

variable {n : ℕ} {X : Type} [fx : Fintype X] [dx : DecidableEq X]

theorem switching_display (N : BinaryNetwork n X) (b : Reticulation N → Bool) :
    switchTree N b = display N b := by
  exact Proof.switching_display N b

theorem weighted_minorization (N : BinaryNetwork n X) (t : Vertex n → Vertex n → ℝ)
    (ht : ∀ e : Edge N, 0 ≤ t e.1.1 e.1.2) (γ : Vertex n → ℝ) (hg : legal γ)
    (g : Clades X) : protectedMass N t * switched N γ g ≤ mass N t γ g := by
  exact Proof.weighted_minorization N t ht γ hg g

theorem weighted_law (N : BinaryNetwork n X) (t : Vertex n → Vertex n → ℝ)
    (ht : ∀ e : Edge N, 0 ≤ t e.1.1 e.1.2) (γ : Vertex n → ℝ) (hg : legal γ) :
    (∑ g, mass N t γ g) = 1 ∧ (∑ g, switched N γ g) = 1 ∧
    1 - (∑ g, min (mass N t γ g) (switched N γ g)) ≤ 1 - protectedMass N t ∧
    ∀ g, |mass N t γ g - switched N γ g| ≤ 1 - protectedMass N t := by
  exact Proof.weighted_law N t ht γ hg

theorem finite_length_coupling (N : BinaryNetwork n X)
    (length : Vertex n → Vertex n → ℝ) (hpos : ∀ e : Edge N, 0 < length e.1.1 e.1.2) :
    switchTV N length ≤ 1 - ∏ e : Edge N, (1 - Real.exp (-length e.1.1 e.1.2)) ∧
      1 - ∏ e : Edge N, (1 - Real.exp (-length e.1.1 e.1.2)) ≤
        ∑ e : Edge N, Real.exp (-length e.1.1 e.1.2) := by
  exact Proof.finite_length_coupling N length hpos

theorem marginal_switch_bound (N : BinaryNetwork n X)
    (length : Vertex n → Vertex n → ℝ) (hpos : ∀ e : Edge N, 0 < length e.1.1 e.1.2)
    (g : Clades X) :
    |topologyMass N length g - switchMass N g| ≤
      ∑ e : Edge N, Real.exp (-length e.1.1 e.1.2) := by
  exact Proof.marginal_switch_bound N length hpos g

theorem integer_gap_lengths (N : BinaryNetwork n X) :
    (∀ x, vertexAge N (N.leaf x) = 0) ∧
    (∀ e : Edge N, (gapLength N : ℝ) ≤ integerLength N e.1.1 e.1.2) := by
  exact (fun (_ : Fintype X) (_ : DecidableEq X) =>
    Proof.integer_gap_lengths N) fx dx

theorem scaled_likelihood_gap (N : BinaryNetwork n X) (g : Clades X) :
    |topologyMass N (integerLength N) g - switchMass N g| ≤ switchUnit N / 8 ∧
    (switchCount N g = 0 → topologyMass N (integerLength N) g ≤ switchUnit N / 8) ∧
    (0 < switchCount N g → 7 * switchUnit N / 8 ≤ topologyMass N (integerLength N) g) := by
  exact Proof.scaled_likelihood_gap N g

theorem relative_evaluation_decides_containment (N : BinaryNetwork n X) (g : Clades X)
    (estimate : ℝ)
    (accuracy : |estimate - topologyMass N (integerLength N) g| ≤
      topologyMass N (integerLength N) g / 4) :
    (0 < switchCount N g ↔ switchUnit N / 2 < estimate) := by
  exact Proof.relative_evaluation_decides_containment N g estimate accuracy

theorem absolute_evaluation_decides_containment (N : BinaryNetwork n X) (g : Clades X)
    (estimate : ℝ)
    (accuracy : |estimate - topologyMass N (integerLength N) g| ≤ switchUnit N / 8) :
    (0 < switchCount N g ↔ switchUnit N / 2 < estimate) := by
  exact Proof.absolute_evaluation_decides_containment N g estimate accuracy

theorem recover_count (N : BinaryNetwork n X) (g : Clades X) (estimate : ℝ)
    (accuracy : |estimate - topologyMass N (integerLength N) g| ≤ switchUnit N / 8) :
    ⌊(2 : ℝ) ^ Fintype.card (Reticulation N) * estimate + 1/2⌋₊ = switchCount N g := by
  exact Proof.recover_count N g estimate accuracy

theorem display_count (N : BinaryNetwork n X) (g : Clades X) (estimate : ℝ)
    (accuracy : |estimate - topologyMass N (integerLength N) g| ≤ switchUnit N / 8) :
    ⌊(2 : ℝ) ^ Fintype.card (Reticulation N) * estimate + 1/2⌋₊ =
    (Finset.univ.filter (fun b : Reticulation N → Bool => display N b = g)).card := by
  exact Proof.display_count N g estimate accuracy

theorem weighted_sampling (N : BinaryNetwork n X) (t : Vertex n → Vertex n → ℝ)
    (γ : Vertex n → ℝ) (f : Clades X → ℝ) (hf : ∀ g, 0 ≤ f g ∧ f g ≤ 1)
    (s : ℕ) (hs : 0 < s) (z : ℝ) (hz : 0 < z ∧ z < 1) :
    mean N t γ f ∈ Set.Icc (0 : ℝ) 1 ∧
    risk N t γ f s z ≤ 2 * Real.exp (-((s:ℝ) * (2*z^2))) ∧
    risk N t γ f s (mean N t γ f * z) ≤
      2 * Real.exp (-((s:ℝ) * (z^2/(z+2) * mean N t γ f))) := by
  exact Proof.weighted_sampling N t γ f hf s hs z hz

theorem additive_sampling_bound (N : BinaryNetwork n X)
    (length : Vertex n → Vertex n → ℝ) (hpos : ∀ e : Edge N, 0 < length e.1.1 e.1.2)
    (f : Clades X → ℝ) (hf : ∀ g, 0 ≤ f g ∧ f g ≤ 1)
    (s : ℕ) (eps delta : ℝ) (heps : 0 < eps ∧ eps < 1) (hdelta : 0 < delta ∧ delta < 1)
    (hs : Real.log (2 / delta) / (2 * eps ^ 2) ≤ (s : ℝ)) :
    failureMass N length f s eps false ≤ delta := by
  exact Proof.additive_sampling_bound N length hpos f hf s eps delta heps hdelta hs

theorem indicator_relative_sampling_bound (N : BinaryNetwork n X)
    (length : Vertex n → Vertex n → ℝ) (hpos : ∀ e : Edge N, 0 < length e.1.1 e.1.2)
    (g : Clades X) (pStar : ℝ) (hp : 0 < pStar ∧ pStar ≤ topologyMass N length g)
    (s : ℕ) (zeta delta : ℝ) (hzeta : 0 < zeta ∧ zeta < 1)
    (hdelta : 0 < delta ∧ delta < 1)
    (hs : 3 * Real.log (2 / delta) / (zeta ^ 2 * pStar) ≤ (s : ℝ)) :
    failureMass N length (fun tree => if tree = g then 1 else 0) s zeta true ≤ delta := by
  exact Proof.indicator_relative_sampling_bound N length hpos g pStar hp s zeta delta hzeta hdelta hs

theorem joint_sampling (N : BinaryNetwork n X) (t : Vertex n → Vertex n → ℝ)
    (l : ℕ) (Γ : Fin l → Vertex n → ℝ) (f : Fin l → Clades X → ℝ)
    (hf : ∀ i g, 0 ≤ f i g ∧ f i g ≤ 1) (s : ℕ) (z : ℝ) (hz : 0 < z)
    (hs : 0 < s) :
    (∫ u, jointScore N t Γ f u ∂batchLaw n (Fintype.card X) l) = likelihood N t Γ f ∧
    batchRisk N t Γ f s z ≤ 2 * Real.exp (-((s:ℝ) * (2*z^2))) := by
  exact Proof.joint_sampling N t l Γ f hf s z hz hs

theorem factor_sampling (N : BinaryNetwork n X) (t : Vertex n → Vertex n → ℝ)
    (l : ℕ) (Γ : Fin l → Vertex n → ℝ) (f : Fin l → Clades X → ℝ)
    (hf : ∀ i g, 0 ≤ f i g ∧ f i g ≤ 1)
    (s : ℕ) (hs : 0 < s) (z a : ℝ) (hz : 0 < z ∧ z < 1) (ha : 0 < a ∧ a < 1)
    (h : (l:ℝ)*a ≤ z/2) (pStar : ℝ) (hp : ∀ i, pStar ≤ mean N t (Γ i) (f i)) :
    factorRisk N t Γ f s (likelihood N t Γ f * z) ≤
      (l:ℝ) * (2 * Real.exp (-((s:ℝ) * (a^2/(a+2) * pStar)))) := by
  exact Proof.factor_sampling N t l Γ f hf s hs z a hz ha h pStar hp

theorem poisson_rejection (a : ℝ) (ha : a ∈ Set.Icc (0:ℝ) 1) :
    (∀ k, accept a k ∈ Set.Icc (0:ℝ) 1) ∧
    HasSum (fun k => proposal k * accept a k) (exp a / 4) ∧
    1/4 ≤ exp a / 4 ∧
    ∀ k, proposal k * accept a k / (exp a / 4) = pois a k := by
  exact Proof.poisson_rejection a ha

theorem poisson_survival (a b : ℝ) :
    HasSum (fun k => pois a k * (1-b)^k) (exp (-(a*b))) := by
  exact Proof.poisson_survival a b

theorem poisson_split (a b : ℝ) (i j : ℕ) :
    pois a (i+j) * (((i+j).choose j : ℝ) * (1-b)^i * b^j) =
      pois (a*(1-b)) i * pois (a*b) j := by
  exact Proof.poisson_split a b i j

theorem timeout_bound {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (f g cost : Ω → ℝ) (hf : Measurable f) (hg : Measurable g)
    (bf : ∀ w, f w ∈ Set.Icc (0:ℝ) 1) (bg : ∀ w, g w ∈ Set.Icc (0:ℝ) 1)
    (mc : Integrable cost μ) (bc : ∀ w, 0 ≤ cost w)
    (B : ℝ) (hB : 0 < B) (agrees : ∀ w, cost w ≤ B → f w = g w)
    (s : ℕ) (hs : 0 < s) (d : ℝ) (hd : 0 < d) :
    cappedRisk μ g s (∫ w, f w ∂μ) (d + (∫ w, cost w ∂μ) / B) ≤
      2 * exp (-((s:ℝ) * (2*d^2))) := by
  exact Proof.timeout_bound μ f g cost hf hg bf bg mc bc B hB agrees s hs d hd

end NetworkPrecision
