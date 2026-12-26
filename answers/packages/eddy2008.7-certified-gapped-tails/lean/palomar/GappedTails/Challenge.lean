import Mathlib

set_option autoImplicit false

namespace GappedTails

open scoped BigOperators

structure PathLaw (W P : Type) [Fintype W] [Fintype P] where
  null : W → ℝ
  joint : W → P → ℝ
  null_positive : ∀ w, 0 < null w
  null_total : ∑ w, null w = 1
  joint_nonnegative : ∀ w j, 0 ≤ joint w j
  joint_total : ∑ w, ∑ j, joint w j = 1

noncomputable def odds {W P : Type} [Fintype W] [Fintype P] (H : PathLaw W P)
    (w : W) (j : P) : ℝ := H.joint w j / H.null w

noncomputable def forward {W P : Type} [Fintype W] [Fintype P] (H : PathLaw W P)
    (w : W) : ℝ := ∑ j, odds H w j

noncomputable def witnessCount {W P : Type} [Fintype W] [Fintype P] (H : PathLaw W P)
    (θ : ℝ) (w : W) : ℕ := by
  classical
  exact (Finset.univ.filter (fun j => θ ≤ odds H w j)).card

noncomputable def nullMass {W P : Type} [Fintype W] [Fintype P] (H : PathLaw W P)
    (event : W → Prop) : ℝ := by
  classical
  exact ∑ w, if event w then H.null w else 0

noncomputable def tail {W P : Type} [Fintype W] [Fintype P] (H : PathLaw W P)
    (θ : ℝ) : ℝ := nullMass H (fun w => ∃ j, θ ≤ odds H w j)

noncomputable def incidences {W P : Type} [Fintype W] [Fintype P] (H : PathLaw W P)
    (θ : ℝ) : ℝ := ∑ w, H.null w * (witnessCount H θ w : ℝ)

noncomputable def proposal {W P : Type} [Fintype W] [Fintype P] (H : PathLaw W P)
    (θ : ℝ) (w : W) : ℝ := H.null w * (witnessCount H θ w : ℝ) / incidences H θ

noncomputable def estimate {W P : Type} [Fintype W] [Fintype P] (H : PathLaw W P)
    (θ : ℝ) (w : W) : ℝ := incidences H θ / (witnessCount H θ w : ℝ)

noncomputable def log₂ (x : ℝ) : ℝ := Real.log x / Real.log 2

noncomputable def lowerSum (q : ℕ) (xs : List ℝ) : ℝ :=
  (((xs.map (fun x => (⌊q * log₂ x⌋ : ℤ))).sum : ℤ) : ℝ) / q

noncomputable def upperSum (q : ℕ) (xs : List ℝ) : ℝ :=
  (((xs.map (fun x => (⌈q * log₂ x⌉ : ℤ))).sum : ℤ) : ℝ) / q

noncomputable def exactSum (xs : List ℝ) : ℝ := (xs.map log₂).sum

noncomputable def wordMass {W : Type} [Fintype W] (r : W → ℝ)
    (event : W → Prop) : ℝ := by
  classical
  exact ∑ w, if event w then r w else 0

abbrev Local := Fin 3 → Bool
abbrev Assignment (n : ℕ) := Fin n → Bool

structure Clause (n : ℕ) where
  positions : Fin 3 → Fin n
  distinct : Function.Injective positions
  forbidden : Local

def satisfies {n : ℕ} (x : Assignment n) (c : Clause n) : Prop :=
  (fun i => x (c.positions i)) ≠ c.forbidden

def modelTrue {n m : ℕ} (F : Fin m → Clause n) (x : Assignment n) : Prop :=
  ∀ c, satisfies x (F c)

noncomputable def channel (η : ℚ) (observed expected : Bool) : ℚ :=
  if observed = expected then 1-η else η

noncomputable def localWeight {n : ℕ} (η : ℚ) (c : Clause n)
    (x : Assignment n) (l : Local) : ℚ :=
  ∏ i : Fin 3, channel η (x (c.positions i)) (l i)

noncomputable def retention (b : ℕ) : ℚ := 1 / (b : ℚ)

noncomputable def noneLength (b : ℕ) : ℚ := (1-retention b)^b

noncomputable def oneLength (b : ℕ) : ℚ := b * retention b * (1-retention b)^(b-1)

noncomputable def coreRaw {n m : ℕ} (F : Fin m → Clause n) (η : ℚ)
    (x : Assignment n) : ℚ := by
  classical
  exact retention (7*m) * (1-retention (7*m))^(7*m-1) / 2^(n+1) *
    ∑ c : Fin m, ∑ t : Local,
      if t = (F c).forbidden then 0 else 8 * localWeight η (F c) x t

noncomputable def coreOdds {n m : ℕ} (F : Fin m → Clause n) (η : ℚ)
    (x : Assignment n) : ℚ := (2 : ℚ)^(n+1) * coreRaw F η x / oneLength (7*m)

noncomputable def displayedOdds {n m : ℕ} (F : Fin m → Clause n) (η : ℚ)
    (x : Assignment n) : ℚ :=
  (8/7 : ℚ) * (1 - (∑ c : Fin m, localWeight η (F c) x (F c).forbidden) / m)

noncomputable def noise (m : ℕ) : ℚ := 1 / (8*m : ℚ)

noncomputable def cutoff (m : ℕ) : ℚ := (8/7 : ℚ) * (1 - 1/(2*m : ℚ))

noncomputable def flankZero (m L : ℕ) (p : ℚ) : ℚ :=
  (1-p)^2 * L * p^(L-1) * noneLength (7*m)

noncomputable def flankOne (m : ℕ) (p : ℚ) : ℚ :=
  (1-p)^2 * oneLength (7*m)

noncomputable def glocalTransform (m L : ℕ) (p z : ℚ) : ℚ :=
  (flankZero m L p + flankOne m p * z) / (flankZero m L p + flankOne m p)

noncomputable def acceptingCount {W : Type} [Fintype W] (event : W → Prop) : ℕ := by
  classical
  exact (Finset.univ.filter event).card

end GappedTails

namespace GappedTailsChallenge

open GappedTails
open scoped BigOperators

theorem lattice_language {b : ℚ} (hb : 1 < b) (k : List ℤ) (C θ : ℚ)
    (hC : 0 < C) :
    ((k.map (fun e => b ^ e)).prod / C ≥ θ) ↔ b ^ k.sum ≥ C * θ := by
  sorry

theorem binary_null_encoding {A : Type} [Fintype A] {B L : ℕ}
    (decode : Fin B → A) (event : (Fin L → A) → Prop) :
    (acceptingCount (fun w : Fin L → Fin B => event (decode ∘ w)) : ℝ) =
      wordMass (fun w : Fin L → A => ∏ i : Fin L,
        (acceptingCount (fun c : Fin B => decode c = w i) : ℝ)) event := by
  sorry

theorem rounding_path {q : ℕ} (hq : 0 < q) (xs : List ℝ) (positive : ∀ x ∈ xs, 0 < x) :
    exactSum xs - (xs.length : ℝ)/q ≤ lowerSum q xs ∧ lowerSum q xs ≤ exactSum xs ∧
    exactSum xs ≤ upperSum q xs ∧ upperSum q xs ≤ exactSum xs + (xs.length : ℝ)/q := by
  sorry

theorem rounding_tail {W P : Type} [Fintype W] [Fintype P] (r : W → ℝ)
    (q D : ℕ) (hq : 0 < q) (hr : ∀ w, 0 ≤ r w)
    (eligible : W → P → Prop) (factors : W → P → List ℝ) (s : ℝ)
    (h : ∀ w p, eligible w p → (factors w p).length ≤ D ∧ ∀ x ∈ factors w p, 0 < x) :
    let p (f : List ℝ → ℝ) (t : ℝ) :=
      wordMass r (fun w => ∃ j, eligible w j ∧ t ≤ f (factors w j))
    p exactSum (s+(D : ℝ)/q) ≤ p (lowerSum q) s ∧ p (lowerSum q) s ≤ p exactSum s ∧
      p exactSum s ≤ p (upperSum q) s ∧ p (upperSum q) s ≤ p exactSum (s-(D : ℝ)/q) := by
  sorry

theorem normalized_incidence {W P : Type} [Fintype W] [Fintype P] (H : PathLaw W P)
    {θ Zmax : ℝ} (hθ : 0 < θ) (envelope : ∀ w, forward H w ≤ Zmax) :
    incidences H θ ≤ 1/θ ∧
    (incidences H θ = 0 ↔ tail H θ = 0) ∧
    ∀ w, (witnessCount H θ w : ℝ) ≤ Zmax/θ := by
  sorry

theorem importance_identity {W P : Type} [Fintype W] [Fintype P] (H : PathLaw W P)
    {θ : ℝ} (hθ : 0 < θ) (nonzero : 0 < incidences H θ) :
    (∑ w, proposal H θ w) = 1 ∧
    (∑ w, proposal H θ w * estimate H θ w) = tail H θ ∧
    (∑ w, proposal H θ w * estimate H θ w ^ 2) ≤ incidences H θ * tail H θ := by
  sorry

theorem exact_thinning {W P : Type} [Fintype W] [Fintype P] (H : PathLaw W P)
    {θ : ℝ} (hθ : 0 < θ) (nonzero : 0 < incidences H θ) (event : W → Prop)
    (subevent : ∀ w, event w → 0 < witnessCount H θ w) :
    wordMass (fun w => proposal H θ w / (witnessCount H θ w : ℝ)) event =
      nullMass H event / incidences H θ := by
  sorry

theorem clause_forward_identity {n m : ℕ} (hm : 0 < m) (F : Fin m → Clause n)
    (η : ℚ) (x : Assignment n) :
    coreOdds F η x = displayedOdds F η x := by
  sorry

theorem global_reduction {n m : ℕ} (hm : 0 < m) (F : Fin m → Clause n)
    (x : Assignment n) :
    (cutoff m ≤ coreOdds F (noise m) x ↔ modelTrue F x) ∧
    (1/(7*m : ℚ) ≤ |coreOdds F (noise m) x - cutoff m|) := by
  sorry

theorem glocal_reduction {n m : ℕ} (hm : 0 < m) (F : Fin m → Clause n)
    {p : ℚ} (h₀ : 0 < p) (h₁ : p < 1) (x : Assignment n) :
    let transformed := glocalTransform m (n+1) p
    (transformed (cutoff m) ≤ transformed (coreOdds F (noise m) x) ↔ modelTrue F x) ∧
    (1/(7*m*(n+2) : ℚ) ≤ |transformed (coreOdds F (noise m) x) - transformed (cutoff m)|) := by
  sorry

theorem conditioning_perturbation {C A C' A' e : ℝ}
    (cpos : 0 < C) (epos : 0 ≤ e) (small : e ≤ C/2)
    (a_nonneg : 0 ≤ A) (a_le : A ≤ C)
    (closeness : |C'-C| ≤ e) (closeness' : |A'-A| ≤ e) :
    |A'/C'-A/C| ≤ 4*e/C := by
  sorry

end GappedTailsChallenge
