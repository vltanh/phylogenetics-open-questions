import Mathlib

/-! Independent Challenge. Only model definitions are copied.
Target holes below are intentional. -/

-- BEGIN SHARED DEFINITIONS

noncomputable section KernelModel
open scoped BigOperators
namespace SpectralRecovery
namespace Kernel
variable {E : Type*} [Fintype E] [DecidableEq E]
abbrev PairState (E : Type*) := E → E → ℝ
abbrev PairKernel (E : Type*) := E → E → E → E → ℝ
def Nonnegative (P : PairState E) : Prop := ∀ i j, 0 ≤ P i j
def Supported (S : Finset E) (P : PairState E) : Prop :=
  ∀ i j, i ∉ S ∨ j ∉ S → P i j = 0
def DiagonalPositive (S : Finset E) (P : PairState E) : Prop :=
  ∀ i ∈ S, 0 < P i i
def initial (h : E) : PairState E :=
  fun i j => if i = h ∧ j = h then 1 else 0
def mask (S : Finset E) (P : PairState E) : PairState E :=
  fun i j => if i ∈ S ∧ j ∈ S then P i j else 0
def survive (κ : E → ℝ) (t : ℝ) (P : PairState E) : PairState E :=
  fun i j => P i j * if i = j then Real.exp (-κ i * t) else 1
def push (P : PairState E) (K : PairKernel E) : PairState E :=
  fun u v => ∑ i : E, ∑ j : E, P i j * K i j u v
def epochDensity (κ : E → ℝ) (P : PairState E) (t : ℝ) : ℝ :=
  ∑ e : E, κ e * P e e * Real.exp (-κ e * t)
def leftMass (γ ρ : ℝ) : ℝ := γ ^ 2 + ρ * γ * (1 - γ)
def rightMass (γ ρ : ℝ) : ℝ := (1 - γ) ^ 2 + ρ * γ * (1 - γ)
def crossMass (γ ρ : ℝ) : ℝ := (1 - ρ) * γ * (1 - γ)
def splitJoint (l r : E) (γ ρ : ℝ) (u v : E) : ℝ :=
  if u = l ∧ v = l then leftMass γ ρ
  else if u = r ∧ v = r then rightMass γ ρ
  else if (u = l ∧ v = r) ∨ (u = r ∧ v = l) then crossMass γ ρ
  else 0
def splitRoute (c l r : E) (γ : ℝ) (i u : E) : ℝ :=
  if i = c then
    if u = l then γ else if u = r then 1 - γ else 0
  else if u = i then 1 else 0
def splitKernel (c l r : E) (γ ρ : ℝ) : PairKernel E :=
  fun i j u v => if i = c ∧ j = c then splitJoint l r γ ρ u v
    else splitRoute c l r γ i u * splitRoute c l r γ j v
def mergeRoute (C : Finset E) (p : E) (i u : E) : ℝ :=
  if i ∈ C then if u = p then 1 else 0
  else if u = i then 1 else 0
def mergeKernel (C : Finset E) (p : E) : PairKernel E :=
  fun i j u v => mergeRoute C p i u * mergeRoute C p j v
inductive Evolved (κ : E → ℝ) (h : E) : Finset E → PairState E → Prop
  | seed : Evolved κ h {h} (initial h)
  | flow (S : Finset E) (P : PairState E) (t : ℝ)
      (prev : Evolved κ h S P) (ht : 0 < t) :
      Evolved κ h S (survive κ t P)
  | join (S C : Finset E) (P : PairState E) (p : E)
      (prev : Evolved κ h S P) (hC : C.Nonempty) (hCS : C ⊆ S)
      (hp : p ∉ S) :
      Evolved κ h ((S \ C) ∪ {p})
        (mask ((S \ C) ∪ {p}) (push P (mergeKernel C p)))
  | branch (S : Finset E) (P : PairState E) (c l r : E) (γ ρ : ℝ)
      (prev : Evolved κ h S P) (hc : c ∈ S) (hl : l ∉ S) (hr : r ∉ S)
      (hlr : l ≠ r) (hγ : 0 < γ) (hγ' : γ < 1)
      (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1) :
      Evolved κ h ((S \ {c}) ∪ {l, r})
        (mask ((S \ {c}) ∪ {l, r}) (push P (splitKernel c l r γ ρ)))
end Kernel
end SpectralRecovery
end KernelModel

noncomputable section SpectrumModel
open scoped BigOperators
namespace SpectralRecovery
end SpectralRecovery
end SpectrumModel

noncomputable section RecoveryModel
open scoped BigOperators
namespace SpectralRecovery
@[ext]
structure ExpEdge where
  rate : ℝ
  birth : ℝ
  death : Option ℝ
  amplitude : ℝ
def ExpEdge.Active (e : ExpEdge) (t : ℝ) : Prop :=
  e.birth < t ∧ match e.death with
    | none => True
    | some d => t < d
def ExpEdge.Valid (e : ExpEdge) : Prop :=
  0 < e.rate ∧ 0 < e.amplitude ∧
    ∀ d, e.death = some d → e.birth < d
def ExpEdge.coeff (e : ExpEdge) (t : ℝ) : ℝ :=
  by
    classical
    exact if e.Active t then e.amplitude else 0
def profileDensity {ι : Type*} [Fintype ι] (E : ι → ExpEdge) (t : ℝ) : ℝ :=
  ∑ i, (E i).coeff t * Real.exp (-(E i).rate * t)
def rateCoefficient {ι : Type*} [Fintype ι] (E : ι → ExpEdge) (r t : ℝ) : ℝ :=
  ∑ i, if (E i).rate = r then (E i).coeff t else 0
def profileRates {ι : Type*} [Fintype ι] (E : ι → ExpEdge) : Finset ℝ :=
  Finset.univ.image (fun i => (E i).rate)
def profileEndpoints {ι : Type*} [Fintype ι] (E : ι → ExpEdge) : Finset ℝ :=
  Finset.univ.image (fun i => (E i).birth) ∪
    Finset.univ.biUnion (fun i => match (E i).death with
      | none => ∅
      | some d => {d})
def ExpEdge.Follows (e f : ExpEdge) : Prop := e.death = some f.birth
end SpectralRecovery
end RecoveryModel

noncomputable section HistoryModel
open scoped BigOperators
namespace SpectralRecovery
namespace History
open Kernel
variable {E : Type*} [Fintype E] [DecidableEq E]
inductive Persists (κ : E → ℝ) (e : E) (b : ℝ) (B : PairState E) :
    ℝ → PairState E → Prop
  | born : Persists κ e b B b B
  | flow (t s : ℝ) (P : PairState E) (prev : Persists κ e b B t P)
      (hs : 0 ≤ s) : Persists κ e b B (t + s) (survive κ s P)
  | split (t : ℝ) (P : PairState E) (c l r : E) (γ ρ : ℝ)
      (prev : Persists κ e b B t P) (hec : e ≠ c) (hel : e ≠ l) (her : e ≠ r) :
      Persists κ e b B t (push P (splitKernel c l r γ ρ))
  | merge (t : ℝ) (P : PairState E) (C : Finset E) (p : E)
      (prev : Persists κ e b B t P) (heC : e ∉ C) (hep : e ≠ p) :
      Persists κ e b B t (push P (mergeKernel C p))
def edgeFromBirth (κ : E → ℝ) (birth : E → ℝ) (death : E → Option ℝ)
    (B : E → PairState E) (e : E) : ExpEdge where
  rate := κ e
  birth := birth e
  death := death e
  amplitude := κ e * B e e e * Real.exp (κ e * birth e)
end History
end SpectralRecovery
end HistoryModel

noncomputable section HybridModel
namespace SpectralRecovery
namespace Hybrid
open Kernel
def decodeGamma (u v : ℝ) : ℝ := (1 + u - v) / 2
def decodeRho (u v : ℝ) : ℝ :=
  1 - (1 - u - v) / (2 * decodeGamma u v * (1 - decodeGamma u v))
def massAt (A κ t : ℝ) : ℝ := A / κ * Real.exp (-κ * t)
end Hybrid
end SpectralRecovery
end HybridModel

noncomputable section AssemblyModel
open scoped BigOperators
namespace SpectralRecovery
abbrev EdgeGeometry := ℝ × ℝ × Option ℝ
def ExpEdge.geometry (e : ExpEdge) : EdgeGeometry := (e.rate, e.birth, e.death)
end SpectralRecovery
end AssemblyModel
-- END SHARED DEFINITIONS

namespace SpectralRecoveryChallenge

open SpectralRecovery SpectralRecovery.Kernel SpectralRecovery.History SpectralRecovery.Hybrid
open scoped BigOperators
variable {E : Type*} [Fintype E] [DecidableEq E]

/-- Lemma 1: reachable-state positivity and support. -/
theorem evolved_invariants (κ : E → ℝ) (h : E) (S : Finset E)
    (P : PairState E) (hrun : Evolved κ h S P) :
    Nonnegative P ∧ Supported S P ∧ DiagonalPositive S P := by
  sorry

/-- Equation 3: hybrid transition normalization. -/
theorem split_kernel_total (c l r i j : E) (γ ρ : ℝ) (hlr : l ≠ r) :
    (∑ u : E, ∑ v : E, splitKernel c l r γ ρ i j u v) = 1 := by
  sorry

/-- Equation 3: tree transition normalization. -/
theorem merge_kernel_total (C : Finset E) (p i j : E) :
    (∑ u : E, ∑ v : E, mergeKernel C p i j u v) = 1 := by
  sorry

/-- Equation 3: hybrid support preserves all probability. -/
theorem split_mask_is_identity (S : Finset E) (P : PairState E)
    (c l r : E) (γ ρ : ℝ) (hP : Supported S P) :
    mask ((S \ {c}) ∪ {l, r}) (push P (splitKernel c l r γ ρ)) =
      push P (splitKernel c l r γ ρ) := by
  sorry

/-- Equation 3: tree support preserves all probability. -/
theorem merge_mask_is_identity (S C : Finset E) (P : PairState E)
    (p : E) (hP : Supported S P) :
    mask ((S \ C) ∪ {p}) (push P (mergeKernel C p)) = push P (mergeKernel C p) := by
  sorry

/-- Theorem 4: actual fresh-hybrid diagonal probabilities. -/
theorem evolved_hybrid_diagonals (κ : E → ℝ) (h : E) (S : Finset E)
    (P : PairState E) (hrun : Evolved κ h S P)
    (c l r : E) (γ ρ : ℝ) (hc : c ∈ S) (hl : l ∉ S) (hr : r ∉ S)
    (hlr : l ≠ r) :
    push P (splitKernel c l r γ ρ) l l = P c c * leftMass γ ρ ∧
    push P (splitKernel c l r γ ρ) r r = P c c * rightMass γ ρ := by
  sorry

/-- Lemma 1: arbitrary intervening-event history. -/
theorem persistent_diagonal (κ : E → ℝ) (e : E) (b : ℝ) (B : PairState E)
    (t : ℝ) (P : PairState E) (hh : Persists κ e b B t P) :
    P e e = B e e * Real.exp (-κ e * (t - b)) := by
  sorry

/-- Lemma 1: positive model-derived edge records. -/
theorem records_from_reachable_births_valid (κ : E → ℝ) (h : E)
    (birth : E → ℝ) (death : E → Option ℝ) (B : E → PairState E)
    (S : E → Finset E) (hκ : ∀ e, 0 < κ e)
    (hB : ∀ e, Evolved κ h (S e) (B e)) (hmem : ∀ e, e ∈ S e)
    (hlife : ∀ e d, death e = some d → birth e < d) :
    ∀ e, (edgeFromBirth κ birth death B e).Valid := by
  sorry

/-- Lemma 1: actual two-lineage density equals the edge profile. -/
theorem density_from_actual_histories (κ : E → ℝ)
    (birth : E → ℝ) (death : E → Option ℝ) (B : E → PairState E)
    (P : PairState E) (t : ℝ)
    (hh : ∀ e, (edgeFromBirth κ birth death B e).Active t →
      Persists κ e (birth e) (B e) t P)
    (hz : ∀ e, ¬ (edgeFromBirth κ birth death B e).Active t → P e e = 0) :
    (∑ e : E, κ e * P e e) = profileDensity (edgeFromBirth κ birth death B) t := by
  sorry

/-- Theorem 4: complete model-derived lifetime recovery. -/
theorem model_derived_profiles_identifiable
    {F : Type*} [Fintype F] [DecidableEq F]
    (κ : E → ℝ) (κ' : F → ℝ)
    (b : E → ℝ) (b' : F → ℝ)
    (d : E → Option ℝ) (d' : F → Option ℝ)
    (B : E → PairState E) (B' : F → PairState F)
    (h : E) (h' : F) (S : E → Finset E) (S' : F → Finset F)
    (hκ : ∀ e, 0 < κ e) (hκ' : ∀ e, 0 < κ' e)
    (hB : ∀ e, Evolved κ h (S e) (B e))
    (hB' : ∀ e, Evolved κ' h' (S' e) (B' e))
    (hmem : ∀ e, e ∈ S e) (hmem' : ∀ e, e ∈ S' e)
    (hlife : ∀ e t, d e = some t → b e < t)
    (hlife' : ∀ e t, d' e = some t → b' e < t)
    (hsep : Function.Injective κ) (hsep' : Function.Injective κ')
    (P : ℝ → PairState E) (P' : ℝ → PairState F)
    (htrace : ∀ t, t ∉ profileEndpoints (edgeFromBirth κ b d B) →
      (∀ e, (edgeFromBirth κ b d B e).Active t →
        Persists κ e (b e) (B e) t (P t)) ∧
      (∀ e, ¬ (edgeFromBirth κ b d B e).Active t → P t e e = 0))
    (htrace' : ∀ t, t ∉ profileEndpoints (edgeFromBirth κ' b' d' B') →
      (∀ e, (edgeFromBirth κ' b' d' B' e).Active t →
        Persists κ' e (b' e) (B' e) t (P' t)) ∧
      (∀ e, ¬ (edgeFromBirth κ' b' d' B' e).Active t → P' t e e = 0))
    (heq : ∀ t,
      t ∉ profileEndpoints (edgeFromBirth κ b d B) ∪
        profileEndpoints (edgeFromBirth κ' b' d' B') →
      (∑ e : E, κ e * P t e e) = ∑ e : F, κ' e * P' t e e) :
    (∀ e, ∃! f, edgeFromBirth κ b d B e = edgeFromBirth κ' b' d' B' f) ∧
    (∀ f, ∃! e, edgeFromBirth κ' b' d' B' f = edgeFromBirth κ b d B e) := by
  sorry

/-- Lemma 2: finite Vandermonde uniqueness. -/
theorem finite_power_coefficients_unique {n : ℕ} (x c : Fin n → ℝ)
    (hx : Function.Injective x)
    (hm : ∀ j : Fin n, (∑ i : Fin n, c i * x i ^ (j : ℕ)) = 0) :
    c = 0 := by
  sorry

/-- Lemma 2: local spectral uniqueness. -/
theorem finite_exp_coefficients_unique_fintype {ι : Type*} [Fintype ι]
    (λ c : ι → ℝ) (hλ : Function.Injective λ) {a b : ℝ} (hab : a < b)
    (hf : ∀ t ∈ Set.Ioo a b, (∑ i : ι, c i * Real.exp (λ i * t)) = 0) :
    c = 0 := by
  sorry

/-- Theorem 3: arbitrary finite positive separated edge-family recovery. -/
theorem separated_profiles_identifiable {ι κ : Type*} [Fintype ι] [Fintype κ]
    (E : ι → ExpEdge) (F : κ → ExpEdge)
    (hE : ∀ i, (E i).Valid) (hF : ∀ j, (F j).Valid)
    (hEs : Function.Injective (fun i => (E i).rate))
    (hFs : Function.Injective (fun j => (F j).rate))
    (heq : ∀ t, t ∉ profileEndpoints E ∪ profileEndpoints F →
      profileDensity E t = profileDensity F t) :
    (∀ i, ∃! j, E i = F j) ∧ (∀ j, ∃! i, F j = E i) := by
  sorry

/-- Theorem 4: recovered endpoints determine incidence. -/
theorem recovered_incidence (e₁ e₂ f₁ f₂ : ExpEdge)
    (h₁ : e₁ = f₁) (h₂ : e₂ = f₂) : e₁.Follows e₂ ↔ f₁.Follows f₂ := by
  sorry

/-- Equation 5: endpoint mass from the observed amplitude. -/
theorem boundary_mass_from_amplitude (κ p b t : ℝ) (hκ : κ ≠ 0) :
    massAt (κ * p * Real.exp (κ * b)) κ t =
      p * Real.exp (-κ * (t - b)) := by
  sorry

/-- Equation 6: joint inheritance and correlation inverse. -/
theorem diagonal_ratio_inverse (p γ ρ : ℝ) (hp : p ≠ 0)
    (hγ : γ ≠ 0) (hγ1 : γ ≠ 1) :
    decodeGamma ((p * leftMass γ ρ) / p) ((p * rightMass γ ρ) / p) = γ ∧
    decodeRho ((p * leftMass γ ρ) / p) ((p * rightMass γ ρ) / p) = ρ := by
  sorry

/-- Theorem 4: uniqueness of inheritance and correlation. -/
theorem pair_inheritance_injective (γ ρ γ' ρ' : ℝ)
    (hγ : γ ≠ 0) (hγ1 : γ ≠ 1)
    (hL : leftMass γ ρ = leftMass γ' ρ')
    (hR : rightMass γ ρ = rightMass γ' ρ') :
    γ = γ' ∧ ρ = ρ' := by
  sorry

/-- Corollary 5: full labelled-network assembly from leaf-wise geometry. -/
theorem leafwise_geometry_assembly {H E F : Type*}
    (A : E → EdgeGeometry) (B : F → EdgeGeometry)
    (a : H → E → Prop) (b : H → F → Prop)
    (hA : Function.Injective (fun e => (A e).1))
    (hB : Function.Injective (fun f => (B f).1))
    (hcoverA : ∀ e, ∃ h, a h e) (hcoverB : ∀ f, ∃ h, b h f)
    (hlocalA : ∀ h e, a h e → ∃ f, b h f ∧ A e = B f)
    (hlocalB : ∀ h f, b h f → ∃ e, a h e ∧ B f = A e) :
    (∀ e, ∃! f, A e = B f) ∧
    (∀ f, ∃! e, B f = A e) ∧
    (∀ e f, A e = B f → ∀ h, a h e ↔ b h f) := by
  sorry

/-- Corollary 6: one of the first three local jets detects each binary event. -/
theorem at_most_three_rate_jump_detected {n : ℕ} (hn : n ≤ 3)
    (λ c : Fin n → ℝ) (hλ : Function.Injective λ) (hc : c ≠ 0) :
    (∑ i : Fin n, c i) ≠ 0 ∨
    (∑ i : Fin n, c i * λ i) ≠ 0 ∨
    (∑ i : Fin n, c i * λ i ^ 2) ≠ 0 := by
  sorry

end SpectralRecoveryChallenge
