import SBDSpan.Main

/-! Stationary distributions may differ between mixture components.
The model below still uses actual strictly positive stationary star kernels. -/
noncomputable section
open scoped BigOperators
namespace SBDSpan

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

def AcrossMarginals (p : Tensor ι κ) : Prop :=
  ∀ i j a, marginal p i a = marginal p j a

def variableStarSet : Set (Tensor ι κ) :=
  {p | ∃ π : κ → ℝ, (∀ a, 0 < π a) ∧ (∑ a, π a = 1) ∧ p ∈ starSet π}

def variableStarSpan : Submodule ℝ (Tensor ι κ) :=
  Submodule.span ℝ (variableStarSet (ι := ι) (κ := κ))

def acrossSubmodule : Submodule ℝ (Tensor ι κ) where
  carrier := {p | AcrossMarginals p}
  zero_mem' := by intro i j a; simp [marginal]
  add_mem' := by
    intro p q hp hq i j a
    rw [marginal_add, marginal_add, hp i j a, hq i j a]
  smul_mem' := by
    intro c p hp i j a
    rw [marginal_smul, marginal_smul, hp i j a]

def diagonalPoint (a : κ) : Tensor ι κ :=
  fun x => if x = (fun _ => a) then 1 else 0

def diagonal (q : κ → ℝ) : Tensor ι κ :=
  ∑ a, q a • diagonalPoint a

def tilt (a : κ) (b : κ) : ℝ :=
  (1 + if b = a then 1 else 0) / ((Fintype.card κ : ℝ) + 1)

theorem mass_sub (p q : Tensor ι κ) : mass (p - q) = mass p - mass q := by
  simp [mass, Finset.sum_sub_distrib]

theorem marginal_sub (p q : Tensor ι κ) (i : ι) (a : κ) :
    marginal (p - q) i a = marginal p i a - marginal q i a := by
  unfold marginal
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro x _
  by_cases h : x i = a <;> simp [h]

theorem sum_marginal (p : Tensor ι κ) (i : ι) : (∑ a, marginal p i a) = mass p := by
  unfold marginal mass
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  simp

theorem mass_diagonalPoint (a : κ) : mass (diagonalPoint (ι := ι) a) = 1 := by
  simp [mass, diagonalPoint]

theorem marginal_diagonalPoint (a b : κ) (i : ι) :
    marginal (diagonalPoint a) i b = if a = b then 1 else 0 := by
  classical
  unfold marginal diagonalPoint
  have hh (x : ι → κ) :
      (if x i = b then (if x = (fun _ => a) then (1 : ℝ) else 0) else 0) =
      if x = (fun _ => a) then (if a = b then 1 else 0) else 0 := by
    by_cases h : x = (fun _ => a)
    · subst x
      simp
    · simp [h]
  simp_rw [hh]
  simp

theorem mass_diagonal (q : κ → ℝ) : mass (diagonal (ι := ι) q) = ∑ a, q a := by
  rw [diagonal, mass_sum]
  simp [mass_smul, mass_diagonalPoint]

theorem marginal_diagonal (q : κ → ℝ) (i : ι) (a : κ) :
    marginal (diagonal q) i a = q a := by
  rw [diagonal, marginal_sum]
  simp [marginal_smul, marginal_diagonalPoint, mul_ite]

theorem diagonal_sub (q r : κ → ℝ) :
    diagonal (ι := ι) (q - r) = diagonal q - diagonal r := by
  ext x
  simp [diagonal, sub_mul, Finset.sum_sub_distrib]

theorem diagonal_smul (c : ℝ) (q : κ → ℝ) :
    diagonal (ι := ι) (c • q) = c • diagonal q := by
  ext x
  simp [diagonal, Finset.mul_sum, mul_assoc]

theorem diagonal_sum (q : κ → κ → ℝ) :
    diagonal (ι := ι) (∑ b, q b) = ∑ b, diagonal (q b) := by
  ext x
  simp only [diagonal, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  simp_rw [Finset.sum_mul]
  exact Finset.sum_comm

theorem diagonal_indicator (a : κ) :
    diagonal (ι := ι) (fun b => if b = a then 1 else 0) = diagonalPoint a := by
  classical
  simp [diagonal, ite_smul]

theorem tilt_positive (a b : κ) : 0 < tilt a b := by
  unfold tilt
  split_ifs <;> positivity

theorem tilt_sum (a : κ) : (∑ b, tilt a b) = 1 := by
  have hd : (Fintype.card κ : ℝ) + 1 ≠ 0 := by positivity
  simp only [tilt, ← Finset.sum_div, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  simp [hd]

theorem tilt_column_sum (b : κ) : (∑ a, tilt a b) = 1 := by
  have hd : (Fintype.card κ : ℝ) + 1 ≠ 0 := by positivity
  simp only [tilt, ← Finset.sum_div, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  simp [hd]

theorem tilt_has_rare [Nontrivial κ] (a : κ) : ∃ b, tilt a b < 1 / 2 := by
  obtain ⟨b, hb⟩ := exists_ne a
  refine ⟨b, ?_⟩
  have hk : (1 : ℝ) < Fintype.card κ := by exact_mod_cast (Fintype.one_lt_card : 1 < Fintype.card κ)
  have hd : (0 : ℝ) < (Fintype.card κ : ℝ) + 1 := by positivity
  simp only [tilt, hb, if_false, add_zero]
  apply (div_lt_iff₀ hd).mpr
  linarith

theorem diagonal_tilt_combination (a : κ) :
    diagonalPoint (ι := ι) a =
      ((Fintype.card κ : ℝ) + 1) • diagonal (tilt a) -
        ∑ b : κ, diagonal (tilt b) := by
  have hd : (Fintype.card κ : ℝ) + 1 ≠ 0 := by positivity
  have hcoeff : (fun b : κ => if b = a then (1 : ℝ) else 0) =
      ((Fintype.card κ : ℝ) + 1) • tilt a - ∑ b : κ, tilt b := by
    funext b
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply,
      tilt_column_sum]
    unfold tilt
    field_simp [hd]
    <;> ring
  rw [← diagonal_indicator a, hcoeff, diagonal_sub, diagonal_smul, diagonal_sum]

theorem fixed_span_le_variable (π : κ → ℝ) (hπ : ∀ a, 0 < π a)
    (hs : ∑ a, π a = 1) :
    starSpan (ι := ι) π ≤ variableStarSpan := by
  apply Submodule.span_le.mpr
  intro p hp
  exact Submodule.subset_span ⟨π, hπ, hs, hp⟩

theorem variableSpan_le :
    variableStarSpan (ι := ι) (κ := κ) ≤ acrossSubmodule := by
  apply Submodule.span_le.mpr
  rintro p ⟨π, hπ, hs, M, hM, rfl⟩ i j a
  rw [marginal_star π M hM, marginal_star π M hM]

theorem diagonal_tilt_mem [Nontrivial κ] (a : κ) :
    diagonal (ι := ι) (tilt a) ∈ variableStarSpan := by
  obtain ⟨b, hb⟩ := tilt_has_rare a
  apply fixed_span_le_variable (tilt a) (tilt_positive a) (tilt_sum a)
  apply (mem_starSpan_iff (tilt a) (tilt_positive a) (tilt_sum a) b hb _).mpr
  intro i c
  rw [marginal_diagonal, mass_diagonal, tilt_sum, one_mul]

theorem diagonalPoint_mem [Nontrivial κ] (a : κ) :
    diagonalPoint (ι := ι) a ∈ variableStarSpan := by
  rw [diagonal_tilt_combination]
  apply Submodule.sub_mem
  · exact Submodule.smul_mem _ _ (diagonal_tilt_mem a)
  · exact Submodule.sum_mem _ fun b _ => diagonal_tilt_mem b

theorem diagonal_mem [Nontrivial κ] (q : κ → ℝ) :
    diagonal (ι := ι) q ∈ variableStarSpan := by
  unfold diagonal
  exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (diagonalPoint_mem a)

/-- Allowing positive stationary distributions to vary leaves exactly equality
of the singleton marginals, for every nonempty taxon set and every state count >= 2. -/
theorem variableSpan_eq [Nonempty ι] [Nontrivial κ] :
    variableStarSpan (ι := ι) (κ := κ) = acrossSubmodule := by
  apply le_antisymm variableSpan_le
  intro p hp
  let i₀ : ι := Classical.arbitrary ι
  let a : κ := Classical.arbitrary κ
  let q : κ → ℝ := marginal p i₀
  have hqmass : (∑ b, q b) = mass p := sum_marginal p i₀
  obtain ⟨b, hb⟩ := tilt_has_rare a
  have hres : CommonMarginals (tilt a) (p - diagonal q) := by
    intro i c
    rw [marginal_sub, marginal_diagonal, mass_sub, mass_diagonal, hqmass]
    change marginal p i c - marginal p i₀ c = (mass p - mass p) * tilt a c
    rw [hp i i₀ c]
    ring
  have hr : p - diagonal q ∈ variableStarSpan :=
    fixed_span_le_variable (tilt a) (tilt_positive a) (tilt_sum a)
      ((mem_starSpan_iff (tilt a) (tilt_positive a) (tilt_sum a) b hb _).mpr hres)
  have hd := diagonal_mem (ι := ι) q
  simpa only [sub_add_cancel] using Submodule.add_mem _ hr hd

theorem mem_variableSpan_iff [Nonempty ι] [Nontrivial κ] (p : Tensor ι κ) :
    p ∈ variableStarSpan ↔ AcrossMarginals p := by
  rw [variableSpan_eq]
  rfl

def SignedVariableMixture (p : Tensor ι κ) : Prop :=
  ∃ (c : Tensor ι κ → ℝ) (t : Finset (Tensor ι κ)),
    (∀ q ∈ t, q ∈ variableStarSet) ∧ (∑ q ∈ t, c q) = 1 ∧
      (∑ q ∈ t, c q • q) = p

theorem variable_generator_mass (p : Tensor ι κ) (hp : p ∈ variableStarSet) :
    mass p = 1 := by
  obtain ⟨π, hπ, hs, M, hM, rfl⟩ := hp
  exact mass_star π hs M hM

theorem signedVariableMixture_iff [Nonempty ι] [Nontrivial κ] (p : Tensor ι κ) :
    SignedVariableMixture p ↔ mass p = 1 ∧ AcrossMarginals p := by
  classical
  constructor
  · rintro ⟨c, t, ht, hc, rfl⟩
    constructor
    · rw [mass_sum]
      simp_rw [mass_smul]
      calc
        (∑ q ∈ t, c q * mass q) = ∑ q ∈ t, c q :=
          Finset.sum_congr rfl (fun q hq => by rw [variable_generator_mass q (ht q hq), mul_one])
        _ = 1 := hc
    · apply (mem_variableSpan_iff _).mp
      exact Submodule.sum_mem _ fun q hq =>
        Submodule.smul_mem _ _ (Submodule.subset_span (ht q hq))
  · rintro ⟨hmass, hp⟩
    have hspan := (mem_variableSpan_iff p).mpr hp
    obtain ⟨c, t, ht, _, he⟩ := Submodule.mem_span_iff_exists_finset_subset.mp hspan
    refine ⟨c, t, fun q hq => ht hq, ?_, he⟩
    have hh := congrArg mass he
    rw [mass_sum] at hh
    simp_rw [mass_smul] at hh
    have hterm : ∀ q ∈ t, c q * mass q = c q := by
      intro q hq
      rw [variable_generator_mass q (ht hq), mul_one]
    rw [Finset.sum_congr rfl hterm, hmass] at hh
    exact hh

theorem variable_linear_rule_complete [Nonempty ι] [Nontrivial κ]
    (L : Tensor ι κ →ₗ[ℝ] ℝ) :
    (∀ p ∈ variableStarSet, L p = 0) ↔ (∀ p, AcrossMarginals p → L p = 0) := by
  constructor
  · intro h p hp
    have hle : variableStarSpan ≤ LinearMap.ker L :=
      Submodule.span_le.mpr (fun q hq => h q hq)
    exact hle ((mem_variableSpan_iff p).mpr hp)
  · intro h p hp
    exact h p (variableSpan_le (Submodule.subset_span hp))

end SBDSpan
