import ReverseIndices.Defs

namespace ReverseIndices
noncomputable section
open scoped BigOperators

variable {X : Type*} [Fintype X] [DecidableEq X]

theorem mass_add_compl (A : Finset X) (g : X → ℝ) :
    mass A g + mass Aᶜ g = ∑ x, g x := by
  exact Finset.sum_add_sum_compl A g

theorem mass_nonneg (A : Finset X) (g : X → ℝ) (hg : ∀ x, 0 ≤ g x) :
    0 ≤ mass A g := by
  exact Finset.sum_nonneg (fun x _ => hg x)

theorem complete_mass_compl (A : Finset X) (g : X → ℝ) (hg : Complete g) :
    mass Aᶜ g = 1 - mass A g := by
  have h := mass_add_compl A g
  rw [hg] at h
  linarith

theorem supported_mass_compl (A : Finset X) (g : X → ℝ) (hg : Supported A g) :
    mass Aᶜ g = 0 := by
  apply Finset.sum_eq_zero
  intro x hx
  exact hg x (by simpa using hx)

theorem local_mass (A : Finset X) (g : X → ℝ) (hg : LocalRow A g) :
    mass A g = 1 := by
  have h := mass_add_compl A g
  rw [hg.1, supported_mass_compl A g hg.2, add_zero] at h
  exact h

theorem mass_mix (A : Finset X) (p : ℝ) (h k : X → ℝ) :
    mass A (mix p h k) = p * mass A h + (1 - p) * mass A k := by
  simp only [mass, mix, Finset.sum_add_distrib, ← Finset.mul_sum]

theorem mass_linear (A : Finset X) (g z : X → ℝ) (a b : ℝ) :
    mass A (fun x => a*g x+b*z x) = a*mass A g+b*mass A z := by
  simp only [mass, Finset.sum_add_distrib, ← Finset.mul_sum]

theorem mix_complete (p : ℝ) (h k : X → ℝ) (hh : Complete h) (hk : Complete k) :
    Complete (mix p h k) := by
  unfold Complete mix
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hh, hk]
  ring

theorem local_mix_mass (A : Finset X) (p : ℝ) (h k : X → ℝ)
    (hh : LocalRow A h) (hk : LocalRow Aᶜ k) :
    mass A (mix p h k) = p := by
  have hk0 : mass A k = 0 := by
    simpa using supported_mass_compl Aᶜ k hk.2
  rw [mass_mix, local_mass A h hh, hk0]
  ring

theorem mix_nonneg (p : ℝ) (h k : X → ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (hh : ∀ x, 0 ≤ h x) (hk : ∀ x, 0 ≤ k x) : ∀ x, 0 ≤ mix p h k x := by
  intro x
  exact add_nonneg (mul_nonneg hp (hh x)) (mul_nonneg (sub_nonneg.mpr hp1) (hk x))

theorem uniform_local (A : Finset X) (hA : A.Nonempty) :
    LocalProbability A (uniformRow A) := by
  have hc : (A.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Finset.card_pos.mpr hA))
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · simp [Complete, uniformRow, hc, nsmul_eq_mul]
  · intro x hx
    simp [uniformRow, hx]
  · intro x
    unfold uniformRow
    split_ifs <;> positivity

theorem normalized_local (A : Finset X) (g : X → ℝ) (ha : mass A g ≠ 0) :
    LocalRow A (normalizedRow A g) := by
  constructor
  · have hsum : (∑ x ∈ A, g x) ≠ 0 := ha
    simp [Complete, normalizedRow, ← Finset.sum_div, mass, hsum]
  · intro x hx
    simp [normalizedRow, hx]

theorem normalized_nonneg (A : Finset X) (g : X → ℝ) (hg : ∀ x, 0 ≤ g x) :
    ∀ x, 0 ≤ normalizedRow A g x := by
  intro x
  unfold normalizedRow
  split_ifs
  · exact div_nonneg (hg x) (mass_nonneg A g hg)
  · exact le_rfl

theorem zero_mass_nonnegative (A : Finset X) (g : X → ℝ)
    (hg : ∀ x, 0 ≤ g x) (hz : mass A g = 0) : ∀ x ∈ A, g x = 0 := by
  exact (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => hg x)).mp hz

theorem reverse_local (A : Finset X) (hA : A.Nonempty) (g : X → ℝ) :
    LocalRow A (reverseRow A g) := by
  by_cases hz : mass A g = 0
  · simpa [reverseRow, hz] using (uniform_local A hA).1
  · simpa [reverseRow, hz] using normalized_local A g hz

theorem reverse_nonnegative (A : Finset X) (hA : A.Nonempty) (g : X → ℝ)
    (hg : ∀ x, 0 ≤ g x) : LocalProbability A (reverseRow A g) := by
  refine ⟨reverse_local A hA g, ?_⟩
  by_cases hz : mass A g = 0
  · simpa [reverseRow, hz] using (uniform_local A hA).2
  · simpa [reverseRow, hz] using normalized_nonneg A g hg

/-- Exact scalar reconstruction on one side, including a zero-mass side. -/
theorem reverse_scaled (A : Finset X) (g : X → ℝ)
    (hz : mass A g = 0 → ∀ x ∈ A, g x = 0) (x : X) :
    mass A g * reverseRow A g x = if x ∈ A then g x else 0 := by
  by_cases ha : mass A g = 0
  · by_cases hx : x ∈ A
    · simp [ha, hx, hz ha x hx]
    · simp [ha, hx]
  · by_cases hx : x ∈ A
    · simp only [reverseRow, if_neg ha, normalizedRow, if_pos hx]
      field_simp [ha] <;> ring
    · simp [reverseRow, normalizedRow, ha, hx]

theorem reverse_mix (A : Finset X) (g : X → ℝ) (hg : Complete g)
    (hzA : mass A g = 0 → ∀ x ∈ A, g x = 0)
    (hzB : mass Aᶜ g = 0 → ∀ x ∈ Aᶜ, g x = 0) :
    mix (mass A g) (reverseRow A g) (reverseRow Aᶜ g) = g := by
  funext x
  unfold mix
  rw [← complete_mass_compl A g hg, reverse_scaled A g hzA,
    reverse_scaled Aᶜ g hzB]
  by_cases hx : x ∈ A <;> simp [hx]

/-- Every nonnegative complete split row has an exact local disintegration. -/
theorem probability_disintegration (A : Finset X) (hA : A.Nonempty) (hB : Aᶜ.Nonempty)
    (g : X → ℝ) (hg : Probability g) :
    0 ≤ mass A g ∧ mass A g ≤ 1 ∧
      LocalProbability A (reverseRow A g) ∧ LocalProbability Aᶜ (reverseRow Aᶜ g) ∧
      mix (mass A g) (reverseRow A g) (reverseRow Aᶜ g) = g := by
  have hb := mass_nonneg Aᶜ g hg.2
  rw [complete_mass_compl A g hg.1] at hb
  refine ⟨mass_nonneg A g hg.2, by linarith, reverse_nonnegative A hA g hg.2,
    reverse_nonnegative Aᶜ hB g hg.2, ?_⟩
  exact reverse_mix A g hg.1 (zero_mass_nonnegative A g hg.2)
    (zero_mass_nonnegative Aᶜ g hg.2)

/-- A fixed lift's mixing parameter is forced by the original split row. -/
theorem lift_forces_mass (A : Finset X) (g h k : X → ℝ) (p : ℝ)
    (hh : LocalRow A h) (hk : LocalRow Aᶜ k) (he : mix p h k = g) : mass A g = p := by
  rw [← he]
  exact local_mix_mass A p h k hh hk

theorem lift_forces_side (A : Finset X) (g h k : X → ℝ) (p : ℝ)
    (hk : Supported Aᶜ k) (he : mix p h k = g) (x : X) (hx : x ∈ A) :
    p * h x = g x := by
  have he' := congrFun he x
  have hkx : k x = 0 := hk x (by simpa using hx)
  simpa [mix, hkx] using he'

theorem lift_unique_nonzero (A : Finset X) (g h k : X → ℝ) (p : ℝ)
    (hh : LocalRow A h) (hk : LocalRow Aᶜ k) (he : mix p h k = g) (hp : p ≠ 0) :
    h = normalizedRow A g := by
  have hm := lift_forces_mass A g h k p hh hk he
  funext x
  by_cases hx : x ∈ A
  · simp only [normalizedRow, if_pos hx, hm]
    apply (eq_div_iff hp).mpr
    simpa [mul_comm] using lift_forces_side A g h k p hk.2 he x hx
  · simp [normalizedRow, hx, hh.2 x hx]

theorem mix_swap (p : ℝ) (h k : X → ℝ) : mix (1 - p) k h = mix p h k := by
  funext x
  unfold mix
  ring

theorem lift_unique_compl_nonzero (A : Finset X) (g h k : X → ℝ) (p : ℝ)
    (hh : LocalRow A h) (hk : LocalRow Aᶜ k) (he : mix p h k = g) (hp : 1 - p ≠ 0) :
    k = normalizedRow Aᶜ g := by
  apply lift_unique_nonzero Aᶜ g k h (1 - p) hk (by simpa using hh) _ hp
  rw [mix_swap]
  exact he

/-- The only obstruction for signed rows is a nonzero restriction with zero side mass. -/
theorem signed_disintegration_iff (A : Finset X) (hA : A.Nonempty) (hB : Aᶜ.Nonempty)
    (g : X → ℝ) (hg : Complete g) :
    (∃ p h k, LocalRow A h ∧ LocalRow Aᶜ k ∧ mix p h k = g) ↔
      (mass A g = 0 → ∀ x ∈ A, g x = 0) ∧
      (mass Aᶜ g = 0 → ∀ x ∈ Aᶜ, g x = 0) := by
  constructor
  · rintro ⟨p,h,k,hh,hk,he⟩
    have hm := lift_forces_mass A g h k p hh hk he
    constructor
    · intro hz x hx
      have hp : p = 0 := hm.symm.trans hz
      have h := lift_forces_side A g h k p hk.2 he x hx
      simpa [hp] using h.symm
    · intro hz x hx
      have hp : 1 - p = 0 := by
        rw [complete_mass_compl A g hg, hm] at hz
        exact hz
      have hhx : h x = 0 := hh.2 x (by simpa using hx)
      have h := congrFun he x
      simpa [mix, hhx, hp] using h.symm
  · rintro ⟨hzA,hzB⟩
    exact ⟨mass A g, reverseRow A g, reverseRow Aᶜ g, reverse_local A hA g,
      reverse_local Aᶜ hB g, reverse_mix A g hg hzA hzB⟩

/-- At a zero mixing parameter the entire local row is invisible to the lift. -/
theorem zero_fiber (h h' k : X → ℝ) : mix 0 h k = mix 0 h' k := by
  funext x
  simp [mix]

theorem one_fiber (h k k' : X → ℝ) : mix 1 h k = mix 1 h k' := by
  funext x
  simp [mix]

/-- Exact range of the half-lift used in the source paper. -/
theorem half_lift_range (A : Finset X) (hA : A.Nonempty) (hB : Aᶜ.Nonempty)
    (g : X → ℝ) (hg : Complete g) :
    (∃ h k, LocalRow A h ∧ LocalRow Aᶜ k ∧ mix (1 / 2) h k = g) ↔ mass A g = 1 / 2 := by
  constructor
  · rintro ⟨h,k,hh,hk,he⟩
    exact lift_forces_mass A g h k (1/2) hh hk he
  · intro hm
    have hmb : mass Aᶜ g = 1/2 := by rw [complete_mass_compl A g hg, hm]; norm_num
    refine ⟨reverseRow A g, reverseRow Aᶜ g, reverse_local A hA g,
      reverse_local Aᶜ hB g, ?_⟩
    rw [← hm]
    exact reverse_mix A g hg (by rw [hm]; norm_num) (by rw [hmb]; norm_num)

theorem half_inverse_formula (A : Finset X) (g : X → ℝ) (hm : mass A g = 1 / 2)
    (x : X) : reverseRow A g x = if x ∈ A then 2 * g x else 0 := by
  by_cases hx : x ∈ A <;> simp [reverseRow, normalizedRow, hm, hx] <;> ring

/-- Uniform affine correction handles every signed row; no exact-lift claim is made here. -/
theorem affine_local (A : Finset X) (hA : A.Nonempty) (g : X → ℝ) :
    LocalRow A (affineRow A g) := by
  have hc : (A.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Finset.card_pos.mpr hA))
  constructor
  · unfold Complete affineRow
    simp [Finset.sum_add_distrib, ← Finset.mul_sum, mass, nsmul_eq_mul]
    field_simp [hc]
    <;> ring
  · intro x hx
    simp [affineRow, hx]

/-- The mass parameter exactly restores the information discarded by affine correction. -/
theorem affine_reconstruction (A : Finset X) (hA : A.Nonempty) (g : X → ℝ)
    (x : X) (hx : x ∈ A) :
    g x = affineRow A g x / 2 + (mass A g - 1/2) * uniformRow A x := by
  simp only [affineRow, uniformRow, if_pos hx]
  ring

theorem affine_combination (A : Finset X) (g z : X → ℝ) (a b : ℝ)
    (hab : a+b = 1) (x : X) :
    affineRow A (fun y => a*g y+b*z y) x = a*affineRow A g x+b*affineRow A z x := by
  by_cases hx : x ∈ A
  · simp only [affineRow, if_pos hx, mass_linear, div_eq_mul_inv]
    calc
      2*(a*g x+b*z x)+(1-2*(a*mass A g+b*mass A z))*(A.card : ℝ)⁻¹ =
          a*(2*g x+(1-2*mass A g)*(A.card : ℝ)⁻¹) +
          b*(2*z x+(1-2*mass A z)*(A.card : ℝ)⁻¹) +
          (1-(a+b))*(A.card : ℝ)⁻¹ := by ring
      _ = _ := by rw [hab]; ring
  · simp [affineRow, hx]

theorem affine_balanced (A : Finset X) (g : X → ℝ) (hm : mass A g = 1/2) :
    affineRow A g = reverseRow A g := by
  funext x
  rw [half_inverse_formula A g hm]
  by_cases hx : x ∈ A <;> simp [affineRow, hm, hx]

/-- Complete rows induce complete scores for every real weighting. -/
theorem score_complete {I : Type*} [Fintype I] (K : I → X → ℝ)
    (hK : ∀ i, Complete (K i)) (w : I → ℝ) :
    (∑ x, score K w x) = ∑ i, w i := by
  unfold score
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  rw [← Finset.mul_sum, hK i, mul_one]

theorem score_linear {I : Type*} [Fintype I] (K : I → X → ℝ)
    (w z : I → ℝ) (a b : ℝ) (x : X) :
    score K (fun i => a*w i+b*z i) x = a*score K w x+b*score K z x := by
  simp [score, add_mul, mul_assoc, Finset.sum_add_distrib, Finset.mul_sum]

theorem reverse_kernel_complete {I : Type*} [Fintype I] (A : I → Finset X)
    (hA : ∀ i, (A i).Nonempty) (G : I → X → ℝ) (w : I → ℝ) :
    (∑ x, score (fun i => reverseRow (A i) (G i)) w x) = ∑ i, w i := by
  exact score_complete _ (fun i => (reverse_local (A i) (hA i) (G i)).1) w

theorem cluster_local (C : Finset X) (hC : C.Nonempty) (g : X → ℝ) :
    LocalRow C (clusterRow C g) := by
  by_cases hc : C = Finset.univ
  · simpa [clusterRow, hc] using (uniform_local C hC).1
  · simpa [clusterRow, hc] using reverse_local C hC g

theorem cluster_nonnegative (C : Finset X) (hC : C.Nonempty) (g : X → ℝ)
    (hg : ∀ x, 0 ≤ g x) : LocalProbability C (clusterRow C g) := by
  by_cases hc : C = Finset.univ
  · simpa [clusterRow, hc] using uniform_local C hC
  · simpa [clusterRow, hc] using reverse_nonnegative C hC g hg

theorem cluster_kernel_complete {I : Type*} [Fintype I] (C : I → Finset X)
    (hC : ∀ i, (C i).Nonempty) (G : I → X → ℝ) (w : I → ℝ) :
    (∑ x, score (fun i => clusterRow (C i) (G i)) w x) = ∑ i, w i := by
  exact score_complete _ (fun i => (cluster_local (C i) (hC i) (G i)).1) w

theorem cluster_kernel_linear {I : Type*} [Fintype I] (C : I → Finset X)
    (G : I → X → ℝ) (w z : I → ℝ) (a b : ℝ) (x : X) :
    score (fun i => clusterRow (C i) (G i)) (fun i => a*w i+b*z i) x =
      a*score (fun i => clusterRow (C i) (G i)) w x +
      b*score (fun i => clusterRow (C i) (G i)) z x := by
  exact score_linear _ w z a b x

theorem point_local (A : Finset X) (a : X) (ha : a ∈ A) :
    LocalProbability A (pointRow a) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · simp [Complete, pointRow]
  · intro x hx
    have hxa : x ≠ a := by intro h; exact hx (h.symm ▸ ha)
    simp [pointRow, hxa]
  · intro x
    unfold pointRow
    split_ifs <;> norm_num

/-- Any linear transformation preserves the half-lift's midpoints. -/
theorem linear_map_midpoint (F : (X → ℝ) →ₗ[ℝ] (X → ℝ)) (h k : X → ℝ) :
    F (mix (1/2) h k) = mix (1/2) (F h) (F k) := by
  have hm : mix (1/2) h k = (1/2 : ℝ) • h + (1/2 : ℝ) • k := by
    funext x
    change (1/2 : ℝ) * h x + (1 - 1/2) * k x = (1/2) * h x + (1/2) * k x
    ring
  rw [hm, map_add, map_smul, map_smul]
  funext x
  change (1/2 : ℝ) * F h x + (1/2) * F k x = (1/2) * F h x + (1 - 1/2) * F k x
  ring

/-- No midpoint-preserving positive extension of the exact half-inverse exists when
the selected side has two taxa and the other side is nonempty. -/
theorem no_positive_midpoint_inverse (A : Finset X) (a a' b : X)
    (ha : a ∈ A) (ha' : a' ∈ A) (haa' : a ≠ a') (hb : b ∉ A)
    (F : (X → ℝ) → (X → ℝ))
    (hmid : ∀ x y, F (mix (1/2) (pointRow x) (pointRow y)) =
      mix (1/2) (F (pointRow x)) (F (pointRow y)))
    (hprob : ∀ x, Probability (F (pointRow x)))
    (hinv : ∀ h k, LocalProbability A h → LocalProbability Aᶜ k →
      F (mix (1/2) h k) = h) : False := by
  have hbk := point_local Aᶜ b (by simpa using hb)
  have h1 := hinv (pointRow a) (pointRow b) (point_local A a ha) hbk
  have h2 := hinv (pointRow a') (pointRow b) (point_local A a' ha') hbk
  rw [hmid] at h1 h2
  have hz : ∀ x, F (pointRow b) x = 0 := by
    intro x
    by_cases hx : x = a
    · subst x
      have he := congrFun h2 a
      simp [mix, pointRow, haa'] at he
      have hn := (hprob a').2 a
      have hb0 := (hprob b).2 a
      linarith
    · have he := congrFun h1 x
      simp [mix, pointRow, hx] at he
      have hn := (hprob a).2 x
      have hb0 := (hprob b).2 x
      linarith
  have hc := (hprob b).1
  simp [Complete, hz] at hc

end
end ReverseIndices
