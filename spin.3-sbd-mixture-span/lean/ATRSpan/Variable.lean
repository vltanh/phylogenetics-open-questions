import ATRSpan.Span
import SBDSpan.Variable

/-! Arbitrary positive compositions between ATR mixture components. -/
noncomputable section
open scoped BigOperators
namespace ATRSpan

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ]

def VariableConstraints (p : Tensor ι κ) : Prop :=
  SBDSpan.AcrossMarginals p ∧ PairSymmetric p

def variableATRSet : Set (Tensor ι κ) :=
  {p | ∃ π : κ → ℝ, (∀ a, 0 < π a) ∧ (∑ a, π a = 1) ∧
    p ∈ nonsingularPhyloSet π}

def variableATRSpan : Submodule ℝ (Tensor ι κ) :=
  Submodule.span ℝ (variableATRSet (ι := ι) (κ := κ))

def variableConstraintSubmodule : Submodule ℝ (Tensor ι κ) :=
  SBDSpan.acrossSubmodule ⊓ pairSubmodule

theorem fixed_span_le_variable (π : κ → ℝ) (hπ : ∀ a, 0 < π a)
    (hs : ∑ a, π a = 1) :
    nonsingularPhyloSpan (ι := ι) π ≤ variableATRSpan := by
  apply Submodule.span_le.mpr
  intro p hp
  exact Submodule.subset_span ⟨π, hπ, hs, hp⟩

theorem variableATRSpan_le :
    variableATRSpan (ι := ι) (κ := κ) ≤ variableConstraintSubmodule := by
  apply Submodule.span_le.mpr
  rintro p ⟨π, hπ, hs, T, labels, M, hM, hdet, rfl⟩
  have h := phyloSet_linearConstraints π hs _ ⟨T, labels, M, hM, rfl⟩
  refine ⟨?_, h.2⟩
  intro i j a
  rw [h.1 i a, h.1 j a]

theorem pairMarginal_diagonalPoint (c : κ) (i j : ι) (a b : κ) :
    pairMarginal (SBDSpan.diagonalPoint c) i j a b =
      if c = a ∧ c = b then 1 else 0 := by
  classical
  unfold pairMarginal SBDSpan.diagonalPoint
  have hh (x : ι → κ) :
      (if x i = a ∧ x j = b then (if x = (fun _ => c) then (1 : ℝ) else 0) else 0) =
      if x = (fun _ => c) then (if c = a ∧ c = b then 1 else 0) else 0 := by
    by_cases hx : x = (fun _ => c)
    · subst x
      simp
    · simp [hx]
  simp_rw [hh]
  simp

theorem diagonal_pair_symmetric (q : κ → ℝ) :
    PairSymmetric (SBDSpan.diagonal (ι := ι) q) := by
  have hd (c : κ) : SBDSpan.diagonalPoint (ι := ι) c ∈ pairSubmodule := by
    intro i j a b
    rw [pairMarginal_diagonalPoint, pairMarginal_diagonalPoint, and_comm]
  change (∑ c, q c • SBDSpan.diagonalPoint (ι := ι) c) ∈ pairSubmodule
  exact Submodule.sum_mem _ fun c _ => Submodule.smul_mem _ _ (hd c)

theorem diagonal_tilt_mem [Nonempty ι] (hk : 3 ≤ Fintype.card κ) (a : κ) :
    SBDSpan.diagonal (ι := ι) (SBDSpan.tilt a) ∈ variableATRSpan := by
  apply fixed_span_le_variable (SBDSpan.tilt a) (SBDSpan.tilt_positive a) (SBDSpan.tilt_sum a)
  apply (mem_nonsingularPhyloSpan_iff (SBDSpan.tilt a)
    (SBDSpan.tilt_positive a) (SBDSpan.tilt_sum a) hk _).mpr
  refine ⟨?_, diagonal_pair_symmetric _⟩
  intro i c
  rw [SBDSpan.marginal_diagonal, SBDSpan.mass_diagonal, SBDSpan.tilt_sum, one_mul]

theorem diagonalPoint_mem [Nonempty ι] (hk : 3 ≤ Fintype.card κ) (a : κ) :
    SBDSpan.diagonalPoint (ι := ι) a ∈ variableATRSpan := by
  rw [SBDSpan.diagonal_tilt_combination]
  apply Submodule.sub_mem
  · exact Submodule.smul_mem _ _ (diagonal_tilt_mem hk a)
  · exact Submodule.sum_mem _ fun b _ => diagonal_tilt_mem hk b

theorem diagonal_mem [Nonempty ι] (hk : 3 ≤ Fintype.card κ) (q : κ → ℝ) :
    SBDSpan.diagonal (ι := ι) q ∈ variableATRSpan := by
  unfold SBDSpan.diagonal
  exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (diagonalPoint_mem hk a)

/-- Varying stationary composition leaves exactly common singleton marginals
and symmetric pairwise marginals, with no additional linear conditions. -/
theorem variableATRSpan_eq [Nonempty ι] (hk : 3 ≤ Fintype.card κ) :
    variableATRSpan (ι := ι) (κ := κ) = variableConstraintSubmodule := by
  apply le_antisymm variableATRSpan_le
  intro p hp
  haveI : Nonempty κ := Fintype.card_pos_iff.mp (by omega)
  let i₀ : ι := Classical.arbitrary ι
  let a : κ := Classical.arbitrary κ
  let q : κ → ℝ := SBDSpan.marginal p i₀
  have hqmass : (∑ b, q b) = SBDSpan.mass p := SBDSpan.sum_marginal p i₀
  have hres : LinearConstraints (SBDSpan.tilt a) (p - SBDSpan.diagonal q) := by
    constructor
    · intro i c
      rw [SBDSpan.marginal_sub, SBDSpan.marginal_diagonal,
        SBDSpan.mass_sub, SBDSpan.mass_diagonal, hqmass]
      change SBDSpan.marginal p i c - SBDSpan.marginal p i₀ c =
        (SBDSpan.mass p - SBDSpan.mass p) * SBDSpan.tilt a c
      rw [hp.1 i i₀ c]
      ring
    · exact (pairSubmodule (ι := ι) (κ := κ)).sub_mem hp.2 (diagonal_pair_symmetric q)
  have hr : p - SBDSpan.diagonal q ∈ variableATRSpan :=
    fixed_span_le_variable (SBDSpan.tilt a) (SBDSpan.tilt_positive a) (SBDSpan.tilt_sum a)
      ((mem_nonsingularPhyloSpan_iff (SBDSpan.tilt a)
        (SBDSpan.tilt_positive a) (SBDSpan.tilt_sum a) hk _).mpr hres)
  have hd := diagonal_mem (ι := ι) hk q
  simpa only [sub_add_cancel] using Submodule.add_mem _ hr hd

theorem mem_variableATRSpan_iff [Nonempty ι] (hk : 3 ≤ Fintype.card κ)
    (p : Tensor ι κ) :
    p ∈ variableATRSpan ↔ VariableConstraints p := by
  rw [variableATRSpan_eq hk]
  rfl

def SignedVariableATRMixture (p : Tensor ι κ) : Prop :=
  ∃ (c : Tensor ι κ → ℝ) (t : Finset (Tensor ι κ)),
    (∀ q ∈ t, q ∈ variableATRSet) ∧ (∑ q ∈ t, c q) = 1 ∧
      (∑ q ∈ t, c q • q) = p

theorem variable_generator_mass (p : Tensor ι κ) (hp : p ∈ variableATRSet) :
    SBDSpan.mass p = 1 := by
  obtain ⟨π, hπ, hs, hp⟩ := hp
  exact nonsingular_generator_mass π hs p hp

theorem signedVariableATRMixture_iff [Nonempty ι] (hk : 3 ≤ Fintype.card κ)
    (p : Tensor ι κ) :
    SignedVariableATRMixture p ↔ SBDSpan.mass p = 1 ∧ VariableConstraints p := by
  classical
  constructor
  · rintro ⟨c, t, ht, hc, rfl⟩
    constructor
    · rw [SBDSpan.mass_sum]
      simp_rw [SBDSpan.mass_smul]
      calc
        (∑ q ∈ t, c q * SBDSpan.mass q) = ∑ q ∈ t, c q :=
          Finset.sum_congr rfl (fun q hq => by
            rw [variable_generator_mass q (ht q hq), mul_one])
        _ = 1 := hc
    · apply (mem_variableATRSpan_iff hk _).mp
      exact Submodule.sum_mem _ fun q hq =>
        Submodule.smul_mem _ _ (Submodule.subset_span (ht q hq))
  · rintro ⟨hmass, hp⟩
    have hspan := (mem_variableATRSpan_iff hk p).mpr hp
    obtain ⟨c, t, ht, _, he⟩ := Submodule.mem_span_iff_exists_finset_subset.mp hspan
    refine ⟨c, t, fun q hq => ht hq, ?_, he⟩
    have hh := congrArg SBDSpan.mass he
    rw [SBDSpan.mass_sum] at hh
    simp_rw [SBDSpan.mass_smul] at hh
    have hterm : ∀ q ∈ t, c q * SBDSpan.mass q = c q := by
      intro q hq
      rw [variable_generator_mass q (ht hq), mul_one]
    rw [Finset.sum_congr rfl hterm, hmass] at hh
    exact hh

theorem variable_linear_rule_complete [Nonempty ι] (hk : 3 ≤ Fintype.card κ)
    (L : Tensor ι κ →ₗ[ℝ] ℝ) :
    (∀ p ∈ variableATRSet, L p = 0) ↔ (∀ p, VariableConstraints p → L p = 0) := by
  constructor
  · intro h p hp
    have hle : variableATRSpan ≤ LinearMap.ker L :=
      Submodule.span_le.mpr (fun q hq => h q hq)
    exact hle ((mem_variableATRSpan_iff hk p).mpr hp)
  · intro h p hp
    exact h p (variableATRSpan_le (Submodule.subset_span hp))

end ATRSpan
