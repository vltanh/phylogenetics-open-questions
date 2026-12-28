import SBDSpan.FiniteTensor
import SBDSpan.FiniteDifference

noncomputable section
open scoped BigOperators
namespace SBDSpan
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem mass_add (p q : Tensor ι κ) : mass (p + q) = mass p + mass q := by
  simp [mass, Finset.sum_add_distrib]

theorem mass_smul (c : ℝ) (p : Tensor ι κ) : mass (c • p) = c * mass p := by
  simp [mass, Finset.mul_sum]

theorem mass_sum {β : Type*} (s : Finset β) (p : β → Tensor ι κ) :
    mass (∑ b ∈ s, p b) = ∑ b ∈ s, mass (p b) := by
  simp only [mass, Finset.sum_apply]
  exact Finset.sum_comm

theorem marginal_add (p q : Tensor ι κ) (i : ι) (a : κ) :
    marginal (p + q) i a = marginal p i a + marginal q i a := by
  unfold marginal
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  by_cases h : x i = a <;> simp [h]

theorem marginal_smul (c : ℝ) (p : Tensor ι κ) (i : ι) (a : κ) :
    marginal (c • p) i a = c * marginal p i a := by
  simp [marginal, Finset.mul_sum, mul_ite]

theorem marginal_sum {β : Type*} (s : Finset β) (p : β → Tensor ι κ)
    (i : ι) (a : κ) :
    marginal (∑ b ∈ s, p b) i a = ∑ b ∈ s, marginal (p b) i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [marginal]
  | @insert b s hb ih => simp [Finset.sum_insert hb, marginal_add, ih]

theorem star_as_sum (π : κ → ℝ) (M : ι → κ → κ → ℝ) :
    star π M = ∑ r, π r • productLaw (fun i => M i r) := by
  ext x
  simp [star, productLaw]

theorem mass_star (π : κ → ℝ) (hs : ∑ a, π a = 1)
    (M : ι → κ → κ → ℝ) (hM : PositiveStationary π M) :
    mass (star π M) = 1 := by
  rw [star_as_sum, mass_sum]
  simp_rw [mass_smul, mass_productLaw_one _ (fun i => hM.2.1 i _)]
  simpa using hs

theorem marginal_star (π : κ → ℝ) (M : ι → κ → κ → ℝ)
    (hM : PositiveStationary π M) (i : ι) (a : κ) :
    marginal (star π M) i a = π a := by
  rw [star_as_sum, marginal_sum]
  simp_rw [marginal_smul, marginal_productLaw _ (fun j => hM.2.1 j _)]
  exact hM.2.2 i a

def marginalSubmodule (π : κ → ℝ) : Submodule ℝ (Tensor ι κ) where
  carrier := {p | CommonMarginals π p}
  zero_mem' := by intro i a; simp [marginal, mass]
  add_mem' := by
    intro p q hp hq i a
    rw [marginal_add, mass_add, hp i a, hq i a]
    ring
  smul_mem' := by
    intro c p hp i a
    rw [marginal_smul, mass_smul, hp i a]
    ring

theorem starSpan_le (π : κ → ℝ) (hs : ∑ a, π a = 1) :
    starSpan (ι := ι) π ≤ marginalSubmodule π := by
  apply Submodule.span_le.mpr
  rintro p ⟨M, hM, rfl⟩ i a
  rw [marginal_star π M hM, mass_star π hs M hM, one_mul]

theorem base_mem (π : κ → ℝ) (hπ : ∀ a, 0 < π a) (hs : ∑ a, π a = 1) :
    base (ι := ι) π ∈ starSpan π := by
  have hM : PositiveStationary π (fun (_ : ι) _ a => π a) := by
    refine ⟨fun _ _ a => hπ a, fun _ _ => hs, ?_⟩
    intro i a
    rw [← Finset.sum_mul, hs, one_mul]
  have hbase : star π (fun (_ : ι) (_ : κ) a => π a) = base π := by
    ext x
    simp [star, base, productLaw, ← Finset.sum_mul, hs]
  rw [← hbase]
  exact Submodule.subset_span ⟨_, hM, rfl⟩

theorem interaction_mem (π : κ → ℝ) (hπ : ∀ a, 0 < π a)
    (hs : ∑ a, π a = 1) (a : κ) (ha : π a < 1 / 2)
    (p : Tensor ι κ) (S : Finset ι) (hS : 2 ≤ S.card) :
    centeredInteraction π p S ∈ starSpan π := by
  have he : centeredInteraction π p S =
      ∑ x, p x • centeredMonomial π
        (fun i b => (if x i = b then 1 else 0) - π b) S := by
    ext y
    simp [centeredInteraction]
  rw [he]
  exact Submodule.sum_mem _ fun x _ => Submodule.smul_mem _ _
    (coordinate_monomial_mem π hπ hs a ha S hS x)

/-- Complete linear-span characterization, valid uniformly in the number of leaves. -/
theorem starSpan_eq (π : κ → ℝ) (hπ : ∀ a, 0 < π a)
    (hs : ∑ a, π a = 1) (a : κ) (ha : π a < 1 / 2) :
    starSpan (ι := ι) π = marginalSubmodule π := by
  apply le_antisymm (starSpan_le π hs)
  intro p hp
  rw [commonMarginals_decomposition π p hp]
  apply Submodule.add_mem
  · exact Submodule.smul_mem _ _ (base_mem π hπ hs)
  · exact Submodule.sum_mem _ fun S hS =>
      interaction_mem π hπ hs a ha p S (Finset.mem_filter.mp hS).2

theorem mem_starSpan_iff (π : κ → ℝ) (hπ : ∀ a, 0 < π a)
    (hs : ∑ a, π a = 1) (a : κ) (ha : π a < 1 / 2) (p : Tensor ι κ) :
    p ∈ starSpan π ↔ CommonMarginals π p := by
  rw [starSpan_eq π hπ hs a ha]
  rfl

/-- Signed, normalized finite mixtures: the usual affine hull, not a convex hull. -/
def SignedStarMixture (π : κ → ℝ) (p : Tensor ι κ) : Prop :=
  ∃ (c : Tensor ι κ → ℝ) (t : Finset (Tensor ι κ)),
    (∀ q ∈ t, q ∈ starSet π) ∧ (∑ q ∈ t, c q) = 1 ∧
    (∑ q ∈ t, c q • q) = p

/-- Normalization turns a finite linear combination into an affine combination. -/
theorem signedStarMixture_iff_span (π : κ → ℝ) (hs : ∑ a, π a = 1)
    (p : Tensor ι κ) :
    SignedStarMixture π p ↔ mass p = 1 ∧ p ∈ starSpan π := by
  classical
  constructor
  · rintro ⟨c, t, ht, hc, rfl⟩
    have hmass : ∀ q ∈ t, mass q = 1 := by
      intro q hq
      obtain ⟨M, hM, rfl⟩ := ht q hq
      exact mass_star π hs M hM
    constructor
    · rw [mass_sum]
      simp_rw [mass_smul]
      calc
        (∑ q ∈ t, c q * mass q) = ∑ q ∈ t, c q :=
          Finset.sum_congr rfl (fun q hq => by rw [hmass q hq, mul_one])
        _ = 1 := hc
    · exact Submodule.sum_mem _ fun q hq =>
        Submodule.smul_mem _ _ (Submodule.subset_span (ht q hq))
  · rintro ⟨hp, hspan⟩
    obtain ⟨c, t, ht, _, he⟩ := Submodule.mem_span_iff_exists_finset_subset.mp hspan
    refine ⟨c, t, fun q hq => ht hq, ?_, he⟩
    have hh := congrArg mass he
    rw [mass_sum] at hh
    simp_rw [mass_smul] at hh
    have hterm : ∀ q ∈ t, c q * mass q = c q := by
      intro q hq
      obtain ⟨M, hM, rfl⟩ := ht hq
      rw [mass_star π hs M hM, mul_one]
    rw [Finset.sum_congr rfl hterm, hp] at hh
    exact hh

/-- Complete affine-span characterization by fixed singleton marginals. -/
theorem signedStarMixture_iff (π : κ → ℝ) (hπ : ∀ a, 0 < π a)
    (hs : ∑ a, π a = 1) (a : κ) (ha : π a < 1 / 2) (p : Tensor ι κ) :
    SignedStarMixture π p ↔ mass p = 1 ∧ CommonMarginals π p := by
  rw [signedStarMixture_iff_span π hs, mem_starSpan_iff π hπ hs a ha]

/-- Every normalized distribution on at least three states has a rare state. -/
theorem exists_rare_of_card (π : κ → ℝ) (hs : ∑ a, π a = 1)
    (hk : 3 ≤ Fintype.card κ) : ∃ a, π a < 1 / 2 := by
  by_contra h
  push_neg at h
  have hsum : (Fintype.card κ : ℝ) * (1 / 2) ≤ 1 := by
    calc
      _ = ∑ _a : κ, (1 / 2 : ℝ) := by simp
      _ ≤ ∑ a, π a := Finset.sum_le_sum fun a _ => h a
      _ = 1 := hs
  have hk' : (3 : ℝ) ≤ Fintype.card κ := by exact_mod_cast hk
  linarith

theorem largeAlphabet_signedStarMixture_iff (π : κ → ℝ) (hπ : ∀ a, 0 < π a)
    (hs : ∑ a, π a = 1) (hk : 3 ≤ Fintype.card κ) (p : Tensor ι κ) :
    SignedStarMixture π p ↔ mass p = 1 ∧ CommonMarginals π p := by
  obtain ⟨a, ha⟩ := exists_rare_of_card π hs hk
  exact signedStarMixture_iff π hπ hs a ha p

/-- Every linear invariant of the star model is forced by the singleton constraints. -/
theorem linear_rule_complete (π : κ → ℝ) (hπ : ∀ a, 0 < π a)
    (hs : ∑ a, π a = 1) (a : κ) (ha : π a < 1 / 2)
    (L : Tensor ι κ →ₗ[ℝ] ℝ) :
    (∀ p ∈ starSet π, L p = 0) ↔ (∀ p, CommonMarginals π p → L p = 0) := by
  constructor
  · intro h p hp
    have hle : starSpan π ≤ LinearMap.ker L :=
      Submodule.span_le.mpr (fun q hq => h q hq)
    exact hle ((mem_starSpan_iff π hπ hs a ha p).mpr hp)
  · intro h p hp
    exact h p (starSpan_le π hs (Submodule.subset_span hp))

end SBDSpan
