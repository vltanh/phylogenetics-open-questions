import Mathlib

-- Independent definitions: no project proof import.
noncomputable section

namespace NetworkFit

open scoped BigOperators

structure Law (Ω : Type) [Fintype Ω] where
  mass : Ω → ℝ
  nonneg : ∀ x, 0 ≤ mass x
  total : ∑ x, mass x = 1

def mean {Ω : Type} [Fintype Ω] (μ : Law Ω) (f : Ω → ℝ) : ℝ :=
  ∑ x, μ.mass x * f x

noncomputable def eventMass {Ω : Type} [Fintype Ω] (μ : Law Ω)
    (A : Ω → Prop) : ℝ := by
  classical
  exact ∑ x, if A x then μ.mass x else 0

noncomputable def marginal {Ω Y : Type} [Fintype Ω] [DecidableEq Y]
    (μ : Law Ω) (g : Ω → Y) (y : Y) : ℝ :=
  ∑ x, if g x = y then μ.mass x else 0

def evidence {Ω Q : Type} [Fintype Q] (Y : Q → Type)
    (g : (q : Q) → Ω → Y q) (w : Q → ℝ)
    (a p : (q : Q) → Y q → ℝ) (x : Ω) : ℝ :=
  ∑ q, w q * (a q (g q x) / p q (g q x))

noncomputable def profile {Ω Θ : Type} (H : Set Θ)
    (E : Θ → Ω → ℝ) (x : Ω) : ℝ :=
  sInf ((fun θ => E θ x) '' H)

/-- A rejection lower bound must be below every null score, not above a fitted score. -/
def LowerCertificate {Ω Θ : Type} (H : Set Θ)
    (E : Θ → Ω → ℝ) (C : Ω → ℝ) : Prop :=
  (∀ x, 0 ≤ C x) ∧ ∀ θ ∈ H, ∀ x, C x ≤ E θ x

/-- No nonrejected model of size at most h0 was found by exhaustive nested testing. -/
def Overstates {Ω : Type} (C : ℕ → Ω → ℝ) (threshold : ℝ)
    (h0 : ℕ) (x : Ω) : Prop :=
  ∀ h ≤ h0, threshold ≤ C h x

/-- Fixed-length words represented recursively, avoiding any infinite probability space. -/
def Word (A : Type) : ℕ → Type
  | 0 => Unit
  | n + 1 => A × Word A n

instance wordFintype (A : Type) [Fintype A] : (n : ℕ) → Fintype (Word A n)
  | 0 => inferInstanceAs (Fintype Unit)
  | n + 1 => by
      letI := wordFintype A n
      exact inferInstanceAs (Fintype (A × Word A n))

instance wordDecidableEq (A : Type) [DecidableEq A] : (n : ℕ) → DecidableEq (Word A n)
  | 0 => inferInstanceAs (DecidableEq Unit)
  | n + 1 => by
      letI := wordDecidableEq A n
      exact inferInstanceAs (DecidableEq (A × Word A n))

def iid {A : Type} (p : A → ℝ) : (n : ℕ) → Word A n → ℝ
  | 0, _ => 1
  | n + 1, x => p x.1 * iid p n x.2

def mapWord {A B : Type} (g : A → B) : (n : ℕ) → Word A n → Word B n
  | 0, _ => ()
  | n + 1, x => (g x.1, mapWord g n x.2)

abbrev Counts := ℕ × ℕ × ℕ

def countTotal (c : Counts) : ℕ := c.1 + c.2.1 + c.2.2

def increment (c : Counts) (j : Fin 3) : Counts :=
  if j = 0 then (c.1 + 1, c.2.1, c.2.2)
  else if j = 1 then (c.1, c.2.1 + 1, c.2.2)
  else (c.1, c.2.1, c.2.2 + 1)

def predictive (c : Counts) (j : Fin 3) : ℝ :=
  (if j = 0 then (c.1 : ℝ) + 1
   else if j = 1 then (c.2.1 : ℝ) + 1
   else (c.2.2 : ℝ) + 1) / ((countTotal c : ℝ) + 3)

def polya (c : Counts) : (n : ℕ) → Word (Fin 3) n → ℝ
  | 0, _ => 1
  | n + 1, x => predictive c x.1 * polya (increment c x.1) n x.2

def finalCounts (c : Counts) : (n : ℕ) → Word (Fin 3) n → Counts
  | 0, _ => c
  | n + 1, x => finalCounts (increment c x.1) n x.2

def dirichletMass (c : Counts) : ℝ :=
  2 * (c.1.factorial : ℝ) * (c.2.1.factorial : ℝ) * (c.2.2.factorial : ℝ) /
    ((countTotal c + 2).factorial : ℝ)

def rayLikelihood (k l : ℕ) (s : ℝ) : ℝ :=
  s ^ k * ((1 - s) / 2) ^ l

def rayFit (k l : ℕ) : ℝ :=
  max (1 / 3 : ℝ) ((k : ℝ) / ((k : ℝ) + (l : ℝ)))

def rayEnvelope (k l : ℕ) : ℝ := rayLikelihood k l (rayFit k l)

def quartetLikelihood (c : Counts) (p : Fin 3 → ℝ) : ℝ :=
  p 0 ^ c.1 * p 1 ^ c.2.1 * p 2 ^ c.2.2

def treeRay (j : Fin 3) (s : ℝ) (i : Fin 3) : ℝ :=
  if i = j then s else (1 - s) / 2

def treeEnvelope (c : Counts) : ℝ :=
  max (rayEnvelope c.1 (c.2.1 + c.2.2))
    (max (rayEnvelope c.2.1 (c.1 + c.2.2))
      (rayEnvelope c.2.2 (c.1 + c.2.1)))

def productFailure (r : ℝ) : ℝ := 1 / r

/-- The first category is the nondisplayed quartet of a prescribed four-cycle. -/
def CycleWedge (p : Fin 3 → ℝ) : Prop :=
  (∀ i, 0 ≤ p i) ∧ p 0 + p 1 + p 2 = 1 ∧ p 0 ≤ p 1 ∧ p 0 ≤ p 2

def CycleInterior (p : Fin 3 → ℝ) : Prop :=
  0 < p 0 ∧ p 0 < p 1 ∧ p 0 < p 2 ∧ p 0 + p 1 + p 2 = 1

def StochasticCycle (g x y : ℝ) : Prop :=
  0 < g ∧ g < 1 ∧ 0 < x ∧ x < 1 ∧ 0 < y ∧ y < 1

/-- Published four-cycle CF map, written using its two positive contrasts. -/
def cycleCF (g x y : ℝ) : Fin 3 → ℝ :=
  let a := (1-g)*(1-x)
  let b := g*(1-y)
  let q := (1-a-b)/3
  ![q, q+a, q+b]

/-- Counts are ordered with b ≤ c only for the formula; category 0 stays fixed. -/
def cycleFit (a b c : ℕ) : Fin 3 → ℝ :=
  let n : ℝ := (a : ℝ)+(b : ℝ)+(c : ℝ)
  if a+b+c=0 then ![1/3, 1/3, 1/3]
  else if a ≤ b then ![(a : ℝ)/n, (b : ℝ)/n, (c : ℝ)/n]
  else if a+b ≤ 2*c then
    ![((a : ℝ)+(b : ℝ))/(2*n), ((a : ℝ)+(b : ℝ))/(2*n), (c : ℝ)/n]
  else ![1/3, 1/3, 1/3]

def cycleEnvelope (a b c : ℕ) : ℝ :=
  quartetLikelihood (a,b,c) (cycleFit a b c)

def cyclePerturb (p : Fin 3 → ℝ) (t : ℝ) : Fin 3 → ℝ :=
  fun i => (1-t)*p i + t*(![(1/6 : ℝ), 5/12, 5/12] i)

end NetworkFit

end

namespace NetworkFitChallenge

open NetworkFit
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

end NetworkFitChallenge
