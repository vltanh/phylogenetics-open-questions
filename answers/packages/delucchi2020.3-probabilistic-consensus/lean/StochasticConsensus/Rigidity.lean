import StochasticConsensus.Projections

namespace StochasticConsensus
open scoped BigOperators
noncomputable section
variable {S : Type*} [Fintype S] [DecidableEq S]

@[simp] theorem left_apply (K : Kernel S) (x : S) (v : S → ℝ) (w : S) :
    left K x v w = ∑ y, K.prob x y w * v y := rfl

@[simp] theorem left_point (K : Kernel S) (x y : S) :
    left K x (point y) = K.prob x y := by
  ext w
  simp [left_apply, point, mul_ite]

theorem point_injective : Function.Injective (point : S → S → ℝ) := by
  intro x y h
  by_contra hxy
  have hcoord := congrFun h x
  simp [point, hxy] at hcoord

theorem left_product (K : Kernel S) (x y : S) :
    (left K x).comp (left K y) = ∑ z, K.prob x y z • left K z := by
  apply LinearMap.ext
  intro v
  funext w
  simp only [LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.smul_apply,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, left_apply]
  calc
    (∑ t, K.prob x t w * (∑ u, K.prob y u t * v u)) =
        ∑ u, (∑ t, K.prob y u t * K.prob x t w) * v u := by
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro u hu
      apply Finset.sum_congr rfl
      intro t ht
      ring
    _ = ∑ u, (∑ z, K.prob x y z * K.prob z u w) * v u := by
      apply Finset.sum_congr rfl
      intro u hu
      rw [← K.assoc x y u w]
    _ = ∑ z, K.prob x y z * (∑ u, K.prob z u w * v u) := by
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro z hz
      apply Finset.sum_congr rfl
      intro u hu
      ring

theorem left_idempotent (K : Kernel S) (x : S) (v : S → ℝ) :
    left K x (left K x v) = left K x v := by
  have h := congrArg (fun f : (S → ℝ) →ₗ[ℝ] (S → ℝ) => f v)
    (left_product K x x)
  simpa [K.diag, point, ite_smul] using h

theorem left_commute (K : Kernel S) (x y : S) (v : S → ℝ) :
    left K x (left K y v) = left K y (left K x v) := by
  have h : (left K x).comp (left K y) = (left K y).comp (left K x) := by
    rw [left_product, left_product]
    apply Finset.sum_congr rfl
    intro z hz
    rw [K.comm x y z]
  exact congrArg (fun f : (S → ℝ) →ₗ[ℝ] (S → ℝ) => f v) h

theorem left_injective (K : Kernel S) : Function.Injective (left K) := by
  intro x y h
  apply point_injective
  calc
    point x = K.prob x x := by ext w; exact (K.diag x w).symm
    _ = left K x (point x) := (left_point K x x).symm
    _ = left K y (point x) := by rw [h]
    _ = K.prob y x := left_point K y x
    _ = K.prob x y := by ext w; exact K.comm y x w
    _ = left K x (point y) := (left_point K x y).symm
    _ = left K y (point y) := by rw [h]
    _ = K.prob y y := left_point K y y
    _ = point y := by ext w; exact K.diag y w

theorem support_left_product (K : Kernel S) (x y z : S)
    (hz : 0 < K.prob x y z) :
    left K z = (left K x).comp (left K y) :=
  projection_mixture_support (left K) (left_idempotent K) (left_commute K)
    (K.prob x y) (K.nonneg x y) (K.total x y) x y (left_product K x y) z hz

/-- The main theorem: no genuinely randomized finite commutative unanimous
    operation can be associative under independent stochastic composition. -/
theorem kernel_is_deterministic (K : Kernel S) (x y : S) :
    ∃ z, K.prob x y = point z := by
  have hpos : ∃ z, 0 < K.prob x y z := by
    by_contra h
    push_neg at h
    have hle : (∑ z, K.prob x y z) ≤ 0 := Finset.sum_nonpos (fun z _ => h z)
    rw [K.total x y] at hle
    norm_num at hle
  obtain ⟨z, hz⟩ := hpos
  have only : ∀ w, 0 < K.prob x y w → w = z := by
    intro w hw
    apply left_injective K
    exact (support_left_product K x y w hw).trans
      (support_left_product K x y z hz).symm
  have off : ∀ w, w ≠ z → K.prob x y w = 0 := by
    intro w hw
    apply le_antisymm
    · by_contra hn
      exact hw (only w (lt_of_not_ge hn))
    · exact K.nonneg x y w
  have hsum : ∑ w, K.prob x y w = K.prob x y z := by
    apply Finset.sum_eq_single z
    · intro w hw hwz
      exact off w hwz
    · simp
  have hz₁ : K.prob x y z = 1 := hsum.symm.trans (K.total x y)
  refine ⟨z, ?_⟩
  ext w
  by_cases hw : w = z
  · subst w
    simp [point, hz₁]
  · simp [point, hw, off w hw]

def meet (K : Kernel S) (x y : S) : S :=
  Classical.choose (kernel_is_deterministic K x y)

theorem kernel_unique_output (K : Kernel S) (x y : S) :
    ∃! z, K.prob x y = point z := by
  obtain ⟨z, hz⟩ := kernel_is_deterministic K x y
  refine ⟨z, hz, ?_⟩
  intro w hw
  exact point_injective (hw.symm.trans hz)

theorem prob_eq_point (K : Kernel S) (x y : S) :
    K.prob x y = point (meet K x y) :=
  Classical.choose_spec (kernel_is_deterministic K x y)

theorem meet_comm (K : Kernel S) (x y : S) : meet K x y = meet K y x := by
  apply point_injective
  rw [← prob_eq_point, ← prob_eq_point]
  ext w
  exact K.comm x y w

theorem meet_idem (K : Kernel S) (x : S) : meet K x x = x := by
  apply point_injective
  rw [← prob_eq_point]
  ext w
  exact K.diag x w

theorem meet_assoc (K : Kernel S) (x y z : S) :
    meet K (meet K x y) z = meet K x (meet K y z) := by
  apply point_injective
  ext w
  have h := K.assoc x y z w
  rw [prob_eq_point K x y, prob_eq_point K y z] at h
  simp only [point, ite_mul, one_mul, zero_mul] at h
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true] at h
  simpa only [prob_eq_point] using h

def deterministicKernel (m : S → S → S)
    (hc : ∀ x y, m x y = m y x) (hi : ∀ x, m x x = x)
    (ha : ∀ x y z, m (m x y) z = m x (m y z)) : Kernel S where
  prob x y := point (m x y)
  nonneg := by
    intro x y z
    unfold point
    split_ifs <;> norm_num
  total := by
    intro x y
    simp [point]
  comm := by
    intro x y z
    rw [hc x y]
  diag := by
    intro x z
    rw [hi x]
  assoc := by
    intro x y z w
    simp only [point, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true, ha]

theorem semilattice_kernel_exists (m : S → S → S)
    (hc : ∀ x y, m x y = m y x) (hi : ∀ x, m x x = x)
    (ha : ∀ x y z, m (m x y) z = m x (m y z)) :
    ∃ K : Kernel S, ∀ x y, K.prob x y = point (m x y) :=
  ⟨deterministicKernel m hc hi ha, fun _ _ => rfl⟩

end
end StochasticConsensus
