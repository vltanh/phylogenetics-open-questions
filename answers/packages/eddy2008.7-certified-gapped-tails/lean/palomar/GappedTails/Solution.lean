import GappedTails.Defs

set_option autoImplicit false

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
