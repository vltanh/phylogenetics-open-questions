module

public import FrequencyUniqueness.Conditional

public section
noncomputable section
namespace FrequencyUniqueness
open Finset MeasureTheory
attribute [local instance] Classical.propDecidable

variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {T : Ω → Lengths n}

private theorem short_nonneg (x u : ℝ) : 0 ≤ short x u := by
  unfold short
  split <;> norm_num

private theorem meas_delay (h : KingmanMarginals μ T) (x y : Copy n) :
    Measurable fun ω => delay (T ω) x y := by
  apply Finset.measurable_sum
  intro A _
  by_cases hp : separates x y A
  · simpa only [ite_eq_left hp] using h.measurable A
  · simp only [ite_eq_right hp]
    exact measurable_const

variable [IsProbabilityMeasure μ]

private theorem int_short {f : Ω → ℝ} (hf : Measurable f) (δ : ℝ) :
    Integrable (fun ω => short (f ω) δ) μ := by
  have meas : Measurable (fun ω => short (f ω) δ) :=
    Measurable.ite (measurableSet_lt hf measurable_const) measurable_const measurable_const
  apply (integrable_const (1:ℝ)).mono_nonneg meas.aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun _ => short_nonneg _ _
  · apply Filter.Eventually.of_forall
    intro ω
    unfold short
    split <;> norm_num

omit [IsProbabilityMeasure μ] in
theorem pair_short (h : KingmanMarginals μ T) (x y : Copy n) (hne : x ≠ y)
    (δ : ℝ) (hδ : 0 < δ) :
    (∫ ω, short (delay (T ω) x y) δ ∂μ) ≤ δ := by
  rw [h.pair x y hne δ hδ]
  linarith [Real.add_one_le_exp (-δ)]

theorem external_short (h : KingmanMarginals μ T) (i : Fin n) (δ : ℝ) (hδ : 0 < δ) :
    (∫ ω, short (T ω {(i,false)}) (δ/(2*n)) ∂μ) ≤ δ := by
  let x : Copy n := (i,false)
  let F := univ.erase x
  let u := δ / (2*n)
  have hn : 0 < n := Nat.zero_lt_of_lt i.isLt
  have hu : 0 < u := by unfold u; positivity
  let f := fun y ω => short (delay (T ω) x y) u
  have int (y) (_ : y ∈ F) : Integrable (f y) μ :=
    int_short (meas_delay h x y) u
  have row (ω : Ω) : short (T ω {x}) u ≤ ∑ y ∈ F, f y ω := by
    obtain ⟨y,ne,eq⟩ := pendant_delay (h.tree ω) i
    have mem : y ∈ F := mem_erase.mpr ⟨ne.symm,mem_univ _⟩
    apply le_trans _ (single_le_sum (f := fun y => f y ω) (fun _ _ => short_nonneg _ _) mem)
    simp [f,x,eq]
  apply le_trans (integral_mono (int_short (h.measurable {x}) u)
    (integrable_finsetSum F int) row)
  rw [integral_finsetSum F int]
  have bound := sum_le_sum (s := F) (fun y hy => pair_short h x y
    (mem_erase.mp hy).1.symm u hu)
  apply bound.trans
  rw [sum_const,nsmul_eq_mul]
  have size : (F.card : ℝ) ≤ 2*n := by
    exact_mod_cast ((card_le_univ F).trans_eq (by simp [Fintype.card_prod,Nat.mul_comm]))
  apply (mul_le_mul_of_nonneg_right size hu.le).trans
  exact (mul_div_cancel₀ _ (by positivity : (2:ℝ)*n ≠ 0)).le

private theorem int_penalty (h : KingmanMarginals μ T) (δ : ℝ) (i : Fin n) :
    Integrable (fun ω => penalty (T ω) δ i) μ :=
  (int_short (h.measurable {(i,false)}) _).add
    (int_short (meas_delay h (i,false) (i,true)) _)

theorem mean_penalty (h : KingmanMarginals μ T) (i : Fin n) (δ : ℝ) (hδ : 0 < δ) :
    (∫ ω, penalty (T ω) δ i ∂μ) ≤ 2*δ := by
  unfold penalty
  rw [integral_add (int_short (h.measurable {(i,false)}) _)
    (int_short (meas_delay h (i,false) (i,true)) _),two_mul δ]
  exact add_le_add (external_short h i δ hδ) (pair_short h (i,false) (i,true) (by simp) δ hδ)

private theorem integrable_success (h : KingmanMarginals μ T) (a b : ℕ) :
    Integrable (fun ω => success (T ω) a b) μ := by
  have total : Measurable (fun ω => treeLength (T ω)) :=
    Finset.measurable_sum univ (fun A _ => h.measurable A)
  have meas {k : ℕ} (w : Sites n k) : Measurable (fun ω => weight (T ω) w) :=
    Finset.measurable_prod univ fun j _ => (h.measurable (w j)).div total
  have ok : Measurable (fun ω => success (T ω) a b) := by
    apply Finset.measurable_sum
    intro u _
    apply (meas u).mul
    apply Finset.measurable_sum
    intro v _
    by_cases hu : RootUnique (hap (Fin.append u v))
    · simpa only [ite_eq_left hu] using meas v
    · simp only [ite_eq_right hu]
      exact measurable_const
  exact (integrable_const (1:ℝ)).mono_nonneg ok.aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω => (success_range (h.tree ω) a b).1)
    (Filter.Eventually.of_forall fun ω => (success_range (h.tree ω) a b).2)

theorem kingman_bound (h : KingmanMarginals μ T) (hn : 0 < n) (a b : ℕ)
    (ha : 0 < a) (hab : a ≤ b) (δ : ℝ) (hδ : 0 < δ) :
    0 ≤ uniqueness μ T a b ∧
    uniqueness μ T a b ≤ 2*δ + 6 * (harmonic (2*n-1) : ℝ) / (a*δ) := by
  constructor
  · exact integral_nonneg (fun ω => (success_range (h.tree ω) a b).1)
  let p : Fin n → Ω → ℝ := fun i ω => penalty (T ω) δ i
  have fint (i : Fin n) (_ : i ∈ univ) : Integrable (p i) μ := int_penalty h δ _
  have lhs := (integrable_finsetSum univ fint).div_const (n : ℝ)
  have rhs := (h.finite.const_mul 3).div_const (a * δ)
  apply le_trans (integral_mono (integrable_success h a b) (lhs.add rhs)
    (fun ω => tree_bound (h.tree ω) hn a b ha hab δ hδ))
  simp only [Pi.add_apply]
  rw [integral_add lhs rhs,integral_div,integral_div,integral_const_mul,
    integral_finsetSum univ fint,h.total]
  apply add_le_add
  · apply (div_le_iff₀ (by positivity : 0 < (n : ℝ))).mpr
    apply (sum_le_sum (s := univ) fun i _ => mean_penalty h i δ hδ).trans
    simp [mul_comm]
  · exact le_of_eq (by ring)

theorem kingman_sqrt (h : KingmanMarginals μ T) (hn : 0 < n) (a b : ℕ)
    (ha : 0 < a) (hab : a ≤ b) :
    0 ≤ uniqueness μ T a b ∧
    uniqueness μ T a b ≤ 4 * Real.sqrt (3*(1 + Real.log (2*n-1 : ℕ)) / a) := by
  let z := 1 + Real.log (2*n-1 : ℕ)
  have hz : 0 < z := add_pos_of_pos_of_nonneg one_pos (Real.log_natCast_nonneg _)
  let δ := Real.sqrt (3*z / a)
  have hd : 0 < δ := Real.sqrt_pos.mpr (by positivity)
  have sq : δ^2 = 3*z / a := Real.sq_sqrt (by positivity)
  obtain ⟨lo,hi⟩ := kingman_bound h hn a b ha hab δ hd
  refine ⟨lo,hi.trans ?_⟩
  change _ ≤ 4*δ
  have upper : (harmonic (2*n-1) : ℝ) ≤ z := harmonic_le_one_add_log _
  calc
    _ ≤ 2*δ + 6*z/(a*δ) := by gcongr
    _ = 4*δ := by
      have hsq := (eq_div_iff (by positivity : (a:ℝ) ≠ 0)).mp sq
      field_simp
      linarith


end FrequencyUniqueness
