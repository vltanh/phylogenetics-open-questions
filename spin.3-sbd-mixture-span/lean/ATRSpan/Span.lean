import ATRSpan.Witnesses
import ATRSpan.TreeUpper
import ATRSpan.Nonsingular
import SBDSpan.Main

/-! Complete ATR spans.  The lower bound is instantiated with actual positive
tree witnesses, and the nonsingular-domain bridge is proved independently. -/
noncomputable section
open scoped BigOperators
namespace ATRSpan

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ]

/-- All constraints on the mixture span are the singleton and pair constraints. -/
theorem phyloSpan_eq [Nonempty ι] (π : κ → ℝ) (hπ : ∀ a, 0 < π a)
    (hs : ∑ a, π a = 1) (hk : 3 ≤ Fintype.card κ) :
    phyloSpan (ι := ι) π = constraintSubmodule π := by
  apply le_antisymm (phyloSpan_le π hs)
  intro p hp
  obtain ⟨a, hm, ho, hc, ht⟩ := exists_explicit_good_basis π hπ hs hk
  let f := explicitBasis π a
  have hm' : MeanZero π f := hm
  have ho' : Orthogonal π f := by
    intro i j hij
    simpa only [if_neg hij, mul_assoc] using ho i j
  have hq : ∀ j, squareMoment π f j ≠ 0 := by
    intro j
    have hj : squareMoment π f j = 1 := by
      simpa only [squareMoment, if_pos rfl] using ho j j
    rw [hj]
    norm_num
  have ht' : ∀ i j k, cubicMoment π f (some i) (some j) (some k) ≠ 0 := by
    intro i j k
    exact ht i j k
  exact tensor_mem_of_generators π hs f hc (phyloSpan π)
    (base_mem_phyloSpan π hπ hs)
    (fun S hS mode => highInteraction_mem π f hπ hs hm' ho' hq ht' S hS mode)
    (fun i j hij u hu => pair_square_mem π hπ hs i j hij u hu) p hp

theorem mem_phyloSpan_iff [Nonempty ι] (π : κ → ℝ) (hπ : ∀ a, 0 < π a)
    (hs : ∑ a, π a = 1) (hk : 3 ≤ Fintype.card κ) (p : Tensor ι κ) :
    p ∈ phyloSpan π ↔ LinearConstraints π p := by
  rw [phyloSpan_eq π hπ hs hk]
  rfl

/-- The same complete result in the original nonsingular parameter domain. -/
theorem mem_nonsingularPhyloSpan_iff [Nonempty ι] (π : κ → ℝ)
    (hπ : ∀ a, 0 < π a) (hs : ∑ a, π a = 1) (hk : 3 ≤ Fintype.card κ)
    (p : Tensor ι κ) :
    p ∈ nonsingularPhyloSpan π ↔ LinearConstraints π p := by
  rw [nonsingularPhyloSpan_eq π]
  exact mem_phyloSpan_iff π hπ hs hk p

/-- Finite signed normalized combinations of genuine nonsingular ATR laws. -/
def SignedATRMixture (π : κ → ℝ) (p : Tensor ι κ) : Prop :=
  ∃ (c : Tensor ι κ → ℝ) (t : Finset (Tensor ι κ)),
    (∀ q ∈ t, q ∈ nonsingularPhyloSet π) ∧ (∑ q ∈ t, c q) = 1 ∧
      (∑ q ∈ t, c q • q) = p

theorem nonsingular_generator_mass (π : κ → ℝ) (hs : ∑ a, π a = 1)
    (p : Tensor ι κ) (hp : p ∈ nonsingularPhyloSet π) : SBDSpan.mass p = 1 := by
  obtain ⟨t, labels, M, hM, hdet, rfl⟩ := hp
  exact phyloSet_mass π hs _ ⟨t, labels, M, hM, rfl⟩

theorem signedATRMixture_iff_span (π : κ → ℝ) (hs : ∑ a, π a = 1)
    (p : Tensor ι κ) :
    SignedATRMixture π p ↔ SBDSpan.mass p = 1 ∧ p ∈ nonsingularPhyloSpan π := by
  classical
  constructor
  · rintro ⟨c, t, ht, hc, rfl⟩
    constructor
    · rw [SBDSpan.mass_sum]
      simp_rw [SBDSpan.mass_smul]
      calc
        (∑ q ∈ t, c q * SBDSpan.mass q) = ∑ q ∈ t, c q :=
          Finset.sum_congr rfl (fun q hq => by
            rw [nonsingular_generator_mass π hs q (ht q hq), mul_one])
        _ = 1 := hc
    · exact Submodule.sum_mem _ fun q hq =>
        Submodule.smul_mem _ _ (Submodule.subset_span (ht q hq))
  · rintro ⟨hmass, hp⟩
    obtain ⟨c, t, ht, _, he⟩ := Submodule.mem_span_iff_exists_finset_subset.mp hp
    refine ⟨c, t, fun q hq => ht hq, ?_, he⟩
    have hh := congrArg SBDSpan.mass he
    rw [SBDSpan.mass_sum] at hh
    simp_rw [SBDSpan.mass_smul] at hh
    have hterm : ∀ q ∈ t, c q * SBDSpan.mass q = c q := by
      intro q hq
      rw [nonsingular_generator_mass π hs q (ht hq), mul_one]
    rw [Finset.sum_congr rfl hterm, hmass] at hh
    exact hh

/-- Complete signed affine hull; coefficients are not required to be positive. -/
theorem signedATRMixture_iff [Nonempty ι] (π : κ → ℝ) (hπ : ∀ a, 0 < π a)
    (hs : ∑ a, π a = 1) (hk : 3 ≤ Fintype.card κ) (p : Tensor ι κ) :
    SignedATRMixture π p ↔ SBDSpan.mass p = 1 ∧ LinearConstraints π p := by
  rw [signedATRMixture_iff_span π hs, mem_nonsingularPhyloSpan_iff π hπ hs hk]

/-- Every linear invariant of actual ATR tree laws follows from these constraints. -/
theorem linear_rule_complete [Nonempty ι] (π : κ → ℝ) (hπ : ∀ a, 0 < π a)
    (hs : ∑ a, π a = 1) (hk : 3 ≤ Fintype.card κ)
    (L : Tensor ι κ →ₗ[ℝ] ℝ) :
    (∀ p ∈ nonsingularPhyloSet π, L p = 0) ↔
      (∀ p, LinearConstraints π p → L p = 0) := by
  constructor
  · intro h p hp
    have hle : nonsingularPhyloSpan π ≤ LinearMap.ker L :=
      Submodule.span_le.mpr (fun q hq => h q hq)
    exact hle ((mem_nonsingularPhyloSpan_iff π hπ hs hk p).mpr hp)
  · intro h p hp
    exact h p ((mem_nonsingularPhyloSpan_iff π hπ hs hk p).mp
      (Submodule.subset_span hp))

end ATRSpan
