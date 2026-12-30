module

public import NetworkFit.GridDefs

public section

namespace NetworkFitChallenge

open NetworkFit WholeGeneML
open scoped BigOperators

/-- Proposition 2.1: nonnegative marginal evidence. -/
theorem evidence_nonneg {Ω Q : Type} [Fintype Q] (Y : Q → Type)
    (g : (q : Q) → Ω → Y q) (w : Q → ℝ)
    (a p : (q : Q) → Y q → ℝ)
    (hw : ∀ q, 0 ≤ w q) (ha : ∀ q y, 0 ≤ a q y)
    (hp : ∀ q y, 0 < p q y) (x : Ω) :
    0 ≤ evidence Y g w a p x := by
  sorry

/-- Proposition 2.1: exact mean under arbitrary quartet dependence. -/
theorem evidence_mean {Ω Q : Type} [Fintype Ω] [Fintype Q]
    (Y : Q → Type) [∀ q, Fintype (Y q)] [∀ q, DecidableEq (Y q)]
    (μ : Law Ω) (g : (q : Q) → Ω → Y q) (w : Q → ℝ)
    (a p : (q : Q) → Y q → ℝ)
    (hw : ∑ q, w q = 1) (ha : ∀ q, ∑ y, a q y = 1)
    (hp : ∀ q y, 0 < p q y)
    (hm : ∀ q y, marginal μ (g q) y = p q y) :
    mean μ (evidence Y g w a p) = 1 := by
  sorry

/-- Proposition 2.1: finite type-I bound. -/
theorem finite_markov {Ω : Type} [Fintype Ω] (μ : Law Ω)
    (f : Ω → ℝ) (hf : ∀ x, 0 ≤ f x) (hmean : mean μ f ≤ 1)
    (α : ℝ) (hα : 0 < α) :
    eventMass μ (fun x => 1 / α ≤ f x) ≤ α := by
  sorry

/-- Theorem 2.2: exact profile is a lower certificate. -/
theorem profile_lower {Ω Θ : Type} (H : Set Θ) (hH : H.Nonempty)
    (E : Θ → Ω → ℝ) (hE : ∀ θ ∈ H, ∀ x, 0 ≤ E θ x) :
    LowerCertificate H E (profile H E) := by
  sorry

/-- Theorem 2.2: composite-null type-I control. -/
theorem profile_valid {Ω Q Θ : Type} [Fintype Ω] [Fintype Q]
    (Y : Q → Type) [∀ q, Fintype (Y q)] [∀ q, DecidableEq (Y q)]
    (μ : Law Ω) (g : (q : Q) → Ω → Y q) (w : Q → ℝ)
    (a : (q : Q) → Y q → ℝ) (p : Θ → (q : Q) → Y q → ℝ)
    (H : Set Θ) (θ0 : Θ) (hθ : θ0 ∈ H)
    (hw0 : ∀ q, 0 ≤ w q) (hw1 : ∑ q, w q = 1)
    (ha0 : ∀ q y, 0 ≤ a q y) (ha1 : ∀ q, ∑ y, a q y = 1)
    (hp : ∀ θ ∈ H, ∀ q y, 0 < p θ q y)
    (hm : ∀ q y, marginal μ (g q) y = p θ0 q y)
    (α : ℝ) (hα : 0 < α) :
    eventMass μ (fun x => 1/α ≤ profile H (fun θ => evidence Y g w a (p θ)) x) ≤ α := by
  sorry

/-- Theorem 2.2: certified lower bounds suffice. -/
theorem certificate_valid {Ω Q Θ : Type} [Fintype Ω] [Fintype Q]
    (Y : Q → Type) [∀ q, Fintype (Y q)] [∀ q, DecidableEq (Y q)]
    (μ : Law Ω) (g : (q : Q) → Ω → Y q) (w : Q → ℝ)
    (a : (q : Q) → Y q → ℝ) (p : Θ → (q : Q) → Y q → ℝ)
    (H : Set Θ) (θ0 : Θ) (hθ : θ0 ∈ H) (C : Ω → ℝ)
    (hc : LowerCertificate H (fun θ => evidence Y g w a (p θ)) C)
    (hw : ∑ q, w q = 1) (ha : ∀ q, ∑ y, a q y = 1)
    (hp : ∀ q y, 0 < p θ0 q y)
    (hm : ∀ q y, marginal μ (g q) y = p θ0 q y)
    (α : ℝ) (hα : 0 < α) :
    eventMass μ (fun x => 1 / α ≤ C x) ≤ α := by
  sorry

/-- Theorems 2.2 and Proposition 4.1: nested nulls. -/
theorem profile_antitone {Ω Θ : Type} (H K : Set Θ) (hH : H.Nonempty)
    (hHK : H ⊆ K) (E : Θ → Ω → ℝ)
    (hE : ∀ θ ∈ K, ∀ x, 0 ≤ E θ x) (x : Ω) :
    profile K E x ≤ profile H E x := by
  sorry

/-- Theorem 2.2: fitted-point inequality has the wrong direction for rejection. -/
theorem fitted_point_upper {Ω Θ : Type} (H : Set Θ) (E : Θ → Ω → ℝ)
    (hE : ∀ θ ∈ H, ∀ x, 0 ≤ E θ x)
    (fit : Ω → Θ) (hfit : ∀ x, fit x ∈ H) (x : Ω) :
    profile H E x ≤ E (fit x) x := by
  sorry

/-- Proposition 2.3: independent-training averaging. -/
theorem training_valid {Z Ω : Type} [Fintype Z] [Fintype Ω]
    (ν : Law Z) (μ : Z → Law Ω) (A : Z → Ω → Prop)
    (α : ℝ) (h : ∀ z, eventMass (μ z) (A z) ≤ α) :
    (∑ z, ν.mass z * eventMass (μ z) (A z)) ≤ α := by
  sorry

/-- Proposition 3.1: positive predictive probabilities. -/
theorem predictive_positive (c : Counts) (j : Fin 3) : 0 < predictive c j := by
  sorry

/-- Proposition 3.1: normalized predictive probabilities. -/
theorem predictive_normalized (c : Counts) : ∑ j : Fin 3, predictive c j = 1 := by
  sorry

/-- Proposition 3.1: positive word mass. -/
theorem polya_positive (c : Counts) : ∀ n (x : Word (Fin 3) n), 0 < polya c n x := by
  sorry

/-- Proposition 3.1: normalized word mass. -/
theorem polya_normalized (c : Counts) : ∀ n, ∑ x : Word (Fin 3) n, polya c n x = 1 := by
  sorry

/-- Proposition 3.1: factorial count identity. -/
theorem polya_closed (c : Counts) : ∀ n (x : Word (Fin 3) n),
    polya c n x = dirichletMass (finalCounts c n x) / dirichletMass c := by
  sorry

/-- Proposition 3.1: uniform-Dirichlet word mass from zero counts. -/
theorem universal_mass (n : ℕ) (x : Word (Fin 3) n) :
    polya (0,0,0) n x = dirichletMass (finalCounts (0,0,0) n x) := by
  sorry

/-- Proposition 3.1: iid likelihood from counts. -/
theorem iid_count_likelihood (p : Fin 3 → ℝ) (n : ℕ) (x : Word (Fin 3) n) :
    iid p n x = quartetLikelihood (finalCounts (0,0,0) n x) p := by
  sorry

/-- Proposition 3.1: projection of independent whole loci. -/
theorem iid_projection {A B : Type} [Fintype A] [Fintype B] [DecidableEq B]
    (μ : Law A) (g : A → B) :
    ∀ n (y : Word B n),
      (∑ x : Word A n, if mapWord g n x = y then iid μ.mass n x else 0) =
        iid (marginal μ g) n y := by
  sorry

/-- Theorem 3.2: maximizing parameter is feasible. -/
theorem rayFit_bounds (k l : ℕ) : 1/3 ≤ rayFit k l ∧ rayFit k l ≤ 1 := by
  sorry

/-- Theorem 3.2: exact tree-ray likelihood maximum. -/
theorem ray_maximum (k l : ℕ) (s : ℝ) (hs0 : 1/3 ≤ s) (hs1 : s ≤ 1) :
    rayLikelihood k l s ≤ rayEnvelope k l := by
  sorry

/-- Theorem 3.2: positive likelihood envelope. -/
theorem rayEnvelope_positive (k l : ℕ) : 0 < rayEnvelope k l := by
  sorry

/-- Theorem 3.2: all three quartet rays. -/
theorem tree_ray_envelope (c : Counts) (j : Fin 3) (s : ℝ)
    (hs0 : 1/3 ≤ s) (hs1 : s ≤ 1) :
    quartetLikelihood c (treeRay j s) ≤ treeEnvelope c := by
  sorry

/-- Theorem 3.3: rowwise envelopes give valid lower evidence. -/
theorem envelope_certificate {Ω Q Θ : Type} [Fintype Q]
    (Y : Q → Type) (g : (q : Q) → Ω → Y q)
    (w : Q → ℝ) (a : (q : Q) → Y q → ℝ)
    (p : Θ → (q : Q) → Y q → ℝ) (H : Set Θ)
    (U : (q : Q) → Y q → ℝ)
    (hw : ∀ q, 0 ≤ w q) (ha : ∀ q y, 0 ≤ a q y)
    (hU : ∀ q y, 0 < U q y)
    (hp : ∀ θ ∈ H, ∀ q y, 0 < p θ q y)
    (hbound : ∀ θ ∈ H, ∀ q y, p θ q y ≤ U q y) :
    LowerCertificate H (fun θ => evidence Y g w a (p θ)) (evidence Y g w a U) := by
  sorry

/-- Theorem 3.3: certificate lies below exact profile. -/
theorem lower_le_profile {Ω Θ : Type} (H : Set Θ) (hH : H.Nonempty)
    (E : Θ → Ω → ℝ) (C : Ω → ℝ) (hC : LowerCertificate H E C)
    (x : Ω) : C x ≤ profile H E x := by
  sorry

/-- Theorem 3.4: published two-tree mixture equals the contrast chart. -/
theorem cycle_formula (g x y : ℝ) :
    cycleCF g x y =
      ![((1-g)*x+g*y)/3,
        (1-g)*(1-2*x/3)+g*y/3,
        (1-g)*x/3+g*(1-2*y/3)] := by
  sorry

/-- Theorem 3.4: complete positive four-cycle stochastic image. -/
theorem cycle_image (p : Fin 3 → ℝ) :
    CycleInterior p ↔ ∃ g x y, StochasticCycle g x y ∧ cycleCF g x y = p := by
  sorry

/-- Theorem 3.4: complete inheritance fibre and finite parameter recovery. -/
theorem cycle_fibre (p : Fin 3 → ℝ) (hp : CycleInterior p) (g x y : ℝ) :
    (StochasticCycle g x y ∧ cycleCF g x y = p) ↔
      (p 2-p 0 < g ∧ g < 1-(p 1-p 0) ∧
        x = 1-(p 1-p 0)/(1-g) ∧ y = 1-(p 2-p 0)/g) := by
  sorry

/-- Theorem 3.5: each pooling branch is feasible in the closed wedge. -/
theorem cycle_fit_feasible (a b c : ℕ) (hbc : b ≤ c) :
    CycleWedge (cycleFit a b c) := by
  sorry

/-- Theorem 3.5: global likelihood maximum for every count triple. -/
theorem cycle_fit_maximum (a b c : ℕ) (hbc : b ≤ c)
    (p : Fin 3 → ℝ) (hp : CycleWedge p) :
    quartetLikelihood (a,b,c) p ≤ cycleEnvelope a b c := by
  sorry

/-- Theorem 3.5: positive continuous-model likelihood envelope. -/
theorem cycleEnvelope_positive (a b c : ℕ) (hbc : b ≤ c) :
    0 < cycleEnvelope a b c := by
  sorry

/-- Theorem 3.5: exact supremum over all finite positive cycle parameters. -/
theorem cycle_supremum (a b c : ℕ) (hbc : b ≤ c) :
    IsLUB {v : ℝ | ∃ g x y, StochasticCycle g x y ∧
      v = quartetLikelihood (a,b,c) (cycleCF g x y)} (cycleEnvelope a b c) := by
  sorry

/-- Proposition 3.6: freely varying cycle order saturates the quartet simplex. -/
theorem cycle_order_union (p : Fin 3 → ℝ) :
    (p 0 ≤ p 1 ∧ p 0 ≤ p 2) ∨ (p 1 ≤ p 0 ∧ p 1 ≤ p 2) ∨
      (p 2 ≤ p 0 ∧ p 2 ≤ p 1) := by
  sorry

/-- Proposition 4.1: model-size lower confidence bound. -/
theorem nested_size_valid {Ω : Type} [Fintype Ω] (μ : Law Ω)
    (C : ℕ → Ω → ℝ) (h0 : ℕ) (α : ℝ)
    (h : eventMass μ (fun x => 1 / α ≤ C h0 x) ≤ α) :
    eventMass μ (Overstates C (1 / α) h0) ≤ α := by
  sorry

/-- Proposition 4.2: dependent product counterexample. -/
theorem product_invalid {r : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    r * (1 / r) + (1-r) * 0 = 1 ∧
    r * (1 / r)^2 + (1-r) * 0 = productFailure r ∧
    1 < productFailure r := by
  sorry

/-- Proposition 4.2: unbounded row-relaxation gap. -/
theorem relaxation_gap {M : ℝ} (hM : 1 ≤ M) :
    min ((1 + M) / 2) ((M + 1) / 2) = (1 + M) / 2 ∧
    (min 1 M + min M 1) / 2 = 1 := by
  sorry

/-- Proposition 4.2: exact no-power certificate. -/
theorem saturated_no_power {Ω Q : Type} [Fintype Q]
    (Y : Q → Type) (g : (q : Q) → Ω → Y q)
    (w : Q → ℝ) (a U : (q : Q) → Y q → ℝ)
    (hw : ∀ q, 0 ≤ w q) (hw1 : ∑ q, w q = 1)
    (hU : ∀ q y, 0 < U q y) (haU : ∀ q y, a q y ≤ U q y)
    (x : Ω) : evidence Y g w a U x ≤ 1 := by
  sorry

/-- Proposition 4.2: finite-mixture envelope bound. -/
theorem mixture_dominated {I : Type} [Fintype I]
    (v : I → ℝ) (hv : ∀ i, 0 ≤ v i) (hv1 : ∑ i, v i = 1)
    (L : I → ℝ) (U : ℝ) (hL : ∀ i, L i ≤ U) :
    (∑ i, v i * L i) ≤ U := by
  sorry

/-- lem:gridrows, One grid point per topology retains the quantitative lower bound on all word probabilities. -/
theorem grid_rows {P I Q : Type} {Y : Q → Type} (T : Table P I Q Y)
    (i : I) (x : P → ℝ) (hx : cube x)
    (hv : ∀ q y, (T.candidate i q y).validAt x) (k : ℕ) :
    ∃ j : P → Fin (k+1), ∀ q y (d : ℕ), (T.candidate i q y).budget ≤ d →
      fraction k ^ d * T.mass (i, x) q y ≤ T.mass (i, point k j) q y := by
  sorry

/-- thm:grid, For a finite network family and finite coordinates the grid minimum is attained. -/
theorem grid_minimum {P I Q Ω : Type} {Y : Q → Type}
    [Fintype P] [Fintype I] [Nonempty I] [Fintype Q]
    (F : Fit P I Q Ω Y) (k : ℕ) (data : Ω) :
    ∃ (i : I) (j : P → Fin (k+1)), F.grid k data = F.value (i, point k j) data ∧
      ∀ a b, F.grid k data ≤ F.value (a, point k b) data := by
  sorry

/-- thm:grid, Discounting the fitted grid score gives a lower certificate against the entire continuous family. -/
theorem grid_certificate {P I Q Ω : Type} {Y : Q → Type}
    [Nonempty I] [Fintype Q] (F : Fit P I Q Ω Y)
    (D : Ω → ℕ) (hD : F.bounded D) (k : ℕ) :
    LowerCertificate F.null F.value (F.lower D k) := by
  sorry

/-- thm:grid, The discounted and ordinary grid minima bracket the continuous profile. -/
theorem grid_bracket {P I Q Ω : Type} {Y : Q → Type}
    [Fintype P] [Fintype I] [Nonempty I] [Fintype Q]
    (F : Fit P I Q Ω Y) (D : Ω → ℕ) (hD : F.bounded D) (k : ℕ) (d : Ω) :
    F.lower D k d ≤ F.target d ∧ F.target d ≤ F.grid k d := by
  sorry

/-- thm:grid, The lower bound controls type I error for any choice of precision based on the fixed data. -/
theorem grid_validity {P I Q Ω : Type} {Y : Q → Type}
    [Nonempty I] [Fintype Q] [Fintype Ω] [∀ q, Fintype (Y q)] [∀ q, DecidableEq (Y q)]
    (F : Fit P I Q Ω Y) (D : Ω → ℕ) (hD : F.bounded D) (steps : Ω → ℕ)
    (μ : Law Ω) (t : I × (P → ℝ)) (ht : t ∈ F.null)
    (hw : ∑ q, F.weight q = 1) (ha : ∀ q, ∑ y, F.predict q y = 1)
    (hp : ∀ q y, marginal μ (F.observe q) y = F.table.mass t q y)
    (α : ℝ) (hα : 0 < α) :
    eventMass μ (fun d => 1 / α ≤ F.lower D (steps d) d) ≤ α := by
  sorry

/-- thm:converge, Both grid endpoints tend to the full profile for each fixed observation. -/
theorem grid_convergence {P I Q Ω : Type} {Y : Q → Type}
    [Fintype P] [Fintype I] [Nonempty I] [Fintype Q]
    (F : Fit P I Q Ω Y) (D : Ω → ℕ) (hD : F.bounded D) (d : Ω) :
    Filter.Tendsto (fun k => F.lower D k d) Filter.atTop (nhds (F.target d)) ∧
    Filter.Tendsto (fun k => F.grid k d) Filter.atTop (nhds (F.target d)) := by
  sorry

end NetworkFitChallenge
