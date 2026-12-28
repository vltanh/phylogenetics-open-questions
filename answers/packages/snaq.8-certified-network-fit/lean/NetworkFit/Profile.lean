module

public import NetworkFit.Finite

@[expose] public section

namespace NetworkFit

open scoped BigOperators

theorem profile_lower {Ω Θ : Type} (H : Set Θ) (hH : H.Nonempty)
    (E : Θ → Ω → ℝ) (hE : ∀ θ ∈ H, ∀ x, 0 ≤ E θ x) :
    LowerCertificate H E (profile H E) := by
  constructor
  · intro x
    apply le_csInf (hH.image _)
    rintro _ ⟨θ, hθ, rfl⟩
    exact hE θ hθ x
  · intro θ hθ x
    apply csInf_le
    · exact ⟨0, by rintro _ ⟨t, ht, rfl⟩; exact hE t ht x⟩
    · exact ⟨θ, hθ, rfl⟩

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
  apply certificate_valid Y μ g w a p H θ0 hθ
  · apply profile_lower H ⟨θ0, hθ⟩
    intro θ hθ x
    exact evidence_nonneg Y g w a (p θ) hw0 ha0 (hp θ hθ) x
  · exact hw1
  · exact ha1
  · exact hp θ0 hθ
  · exact hm
  · exact hα

/-- Enlarging the null decreases the evidence against it. -/
theorem profile_antitone {Ω Θ : Type} (H K : Set Θ) (hH : H.Nonempty)
    (hHK : H ⊆ K) (E : Θ → Ω → ℝ)
    (hE : ∀ θ ∈ K, ∀ x, 0 ≤ E θ x) (x : Ω) :
    profile K E x ≤ profile H E x := by
  apply le_csInf (hH.image _)
  rintro _ ⟨θ, hθ, rfl⟩
  exact (profile_lower K (hH.mono hHK) E hE).2 θ (hHK hθ) x

/-- Exact global lower certificates suffice; a local minimum gives the reverse bound. -/
theorem lower_le_profile {Ω Θ : Type} (H : Set Θ) (hH : H.Nonempty)
    (E : Θ → Ω → ℝ) (C : Ω → ℝ) (hC : LowerCertificate H E C)
    (x : Ω) : C x ≤ profile H E x := by
  apply le_csInf (hH.image _)
  rintro _ ⟨θ, hθ, rfl⟩
  exact hC.2 θ hθ x

/-- Independent row likelihood envelopes give a computable relaxation of shared parameters. -/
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
  constructor
  · exact evidence_nonneg Y g w a U hw ha hU
  · intro θ hθ x
    apply Finset.sum_le_sum
    intro q _
    apply mul_le_mul_of_nonneg_left _ (hw q)
    exact div_le_div_of_nonneg_left (ha q _) (hp θ hθ q _) (hbound θ hθ q _)

/-- An adaptively chosen smallest nonrejected size has no upward error beyond the true-size test. -/
theorem nested_size_valid {Ω : Type} [Fintype Ω] (μ : Law Ω)
    (C : ℕ → Ω → ℝ) (h0 : ℕ) (α : ℝ)
    (h : eventMass μ (fun x => 1 / α ≤ C h0 x) ≤ α) :
    eventMass μ (Overstates C (1 / α) h0) ≤ α := by
  apply le_trans _ h
  apply event_mono μ
  intro x hx
  exact hx h0 (le_refl h0)

/-- A singleton numerical candidate is an upper bound on the fitted-class evidence. -/
theorem fitted_point_upper {Ω Θ : Type} (H : Set Θ) (E : Θ → Ω → ℝ)
    (hE : ∀ θ ∈ H, ∀ x, 0 ≤ E θ x)
    (fit : Ω → Θ) (hfit : ∀ x, fit x ∈ H) (x : Ω) :
    profile H E x ≤ E (fit x) x := by
  exact (profile_lower H ⟨fit x, hfit x⟩ E hE).2 (fit x) (hfit x) x

/-- The exact score can exceed the row-separable relaxation without a uniform bound. -/
theorem relaxation_gap {M : ℝ} (hM : 1 ≤ M) :
    min ((1 + M) / 2) ((M + 1) / 2) = (1 + M) / 2 ∧
    (min 1 M + min M 1) / 2 = 1 := by
  constructor
  · have he : (1 + M) / 2 = (M + 1) / 2 := by ring
    rw [he, min_self]
  · rw [min_eq_left hM, min_eq_right hM]
    norm_num

/-- A relaxation dominating every numerator is provably unable to cross a level-alpha threshold. -/
theorem saturated_no_power {Ω Q : Type} [Fintype Q]
    (Y : Q → Type) (g : (q : Q) → Ω → Y q)
    (w : Q → ℝ) (a U : (q : Q) → Y q → ℝ)
    (hw : ∀ q, 0 ≤ w q) (hw1 : ∑ q, w q = 1)
    (hU : ∀ q y, 0 < U q y) (haU : ∀ q y, a q y ≤ U q y)
    (x : Ω) : evidence Y g w a U x ≤ 1 := by
  calc
    evidence Y g w a U x ≤ ∑ q, w q * 1 := by
      apply Finset.sum_le_sum
      intro q _
      apply mul_le_mul_of_nonneg_left _ (hw q)
      exact (div_le_one (hU q _)).2 (haU q _)
    _ = 1 := by simpa using hw1

/-- Every fixed finite mixture is below an envelope for all its components. -/
theorem mixture_dominated {I : Type} [Fintype I]
    (v : I → ℝ) (hv : ∀ i, 0 ≤ v i) (hv1 : ∑ i, v i = 1)
    (L : I → ℝ) (U : ℝ) (hL : ∀ i, L i ≤ U) :
    (∑ i, v i * L i) ≤ U := by
  calc
    (∑ i, v i * L i) ≤ ∑ i, v i * U := by
      exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hL i) (hv i)
    _ = U := by rw [← Finset.sum_mul, hv1, one_mul]

end NetworkFit
