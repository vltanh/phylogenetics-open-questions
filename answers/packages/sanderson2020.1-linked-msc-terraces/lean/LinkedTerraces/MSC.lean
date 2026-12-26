import LinkedTerraces.Trees

noncomputable section
open Set Filter
open scoped BigOperators Topology
namespace LinkedTerraces

variable {R E F : Type*} [Fintype R] [Fintype E] [Fintype F]

/-- Failure to coalesce on the internal edge leaves three exchangeable first pairs. -/
theorem msc_history_formula (σ : Fin 3) (t : ℝ) (k : Fin 3) :
    mscProbability σ t k =
      (if k = σ then 1 - Real.exp (-t) else 0) + Real.exp (-t) / 3 := by
  by_cases h : k = σ <;> simp [mscProbability, h] <;> ring

theorem msc_probability_positive {t : ℝ} (ht : 0 ≤ t) (σ k : Fin 3) :
    0 < mscProbability σ t k := by
  have he := Real.exp_pos (-t)
  have hu : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  by_cases h : k = σ
  · simp only [mscProbability, if_pos h]
    linarith
  · simp only [mscProbability, if_neg h]
    positivity

theorem msc_probability_sum (σ : Fin 3) (t : ℝ) :
    ∑ k, mscProbability σ t k = 1 := by
  fin_cases σ <;> norm_num [Fin.sum_univ_succ, mscProbability] <;> ring

theorem msc_probability_le_one {t : ℝ} (ht : 0 ≤ t) (σ k : Fin 3) :
    mscProbability σ t k ≤ 1 := by
  have he := Real.exp_pos (-t)
  have hu : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  by_cases h : k = σ <;> simp only [mscProbability, h, ite_true, ite_false] <;> linarith

theorem likelihood_bounds (σ : R → Fin 3) {t : R → ℝ} (ht : Nonnegative t)
    (n : R → Fin 3 → ℕ) :
    0 ≤ likelihood n (lawVector σ t) ∧ likelihood n (lawVector σ t) ≤ 1 := by
  have h0 : ∀ i k, 0 ≤ (lawVector σ t i k)^(n i k) :=
    fun i k => pow_nonneg (msc_probability_positive (ht i) (σ i) k).le _
  have h1 : ∀ i k, (lawVector σ t i k)^(n i k) ≤ 1 :=
    fun i k => pow_le_one₀ (msc_probability_positive (ht i) (σ i) k).le
      (msc_probability_le_one (ht i) (σ i) k)
  constructor
  · exact Finset.prod_nonneg (fun i hi => Finset.prod_nonneg (fun k hk => h0 i k))
  · exact Finset.prod_le_one₀
      (fun i hi => Finset.prod_nonneg (fun k hk => h0 i k))
      (fun i hi => Finset.prod_le_one₀ (fun k hk => h0 i k) (fun k hk => h1 i k))

theorem visible_positive_length {A : Matrix R E ℝ} (hA : NonnegativeMatrix A)
    (hrow : ∀ i, ∃ j, A i j = 1) {x : E → ℝ} (hx : Positive x) :
    Positive (A.mulVec x) := by
  intro i
  obtain ⟨j, hj⟩ := hrow i
  have hs := Finset.single_le_sum
    (fun k hk => mul_nonneg (hA i k) (hx k).le) (Finset.mem_univ j)
  have hle : x j ≤ A.mulVec x i := by simpa only [Matrix.mulVec, dotProduct, hj, one_mul] using hs
  exact (hx j).trans_le hle

theorem positive_image_lengths {A : Matrix R E ℝ} (hA : NonnegativeMatrix A)
    (hrow : ∀ i, ∃ j, A i j = 1) {t : R → ℝ} (ht : t ∈ PositiveImage A) : Positive t := by
  obtain ⟨x, hx, rfl⟩ := ht
  exact visible_positive_length hA hrow hx

theorem msc_concordant_gt {t : ℝ} (ht : 0 < t) (σ : Fin 3) :
    1 / 3 < mscProbability σ t σ := by
  have he : Real.exp (-t) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  simp only [mscProbability, if_true]
  linarith

theorem msc_discordant_lt {t : ℝ} (ht : 0 < t) {σ k : Fin 3} (hk : k ≠ σ) :
    mscProbability σ t k < 1 / 3 := by
  have he : Real.exp (-t) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  simp only [mscProbability, if_neg hk]
  linarith

theorem msc_length_injective (σ : Fin 3) {t s : ℝ}
    (he : mscProbability σ t = mscProbability σ s) : t = s := by
  have h := congrFun he σ
  simp only [mscProbability, if_true] at h
  have hexp : Real.exp (-t) = Real.exp (-s) := by linarith
  have := Real.exp_injective hexp
  linarith

theorem msc_law_injective {σ τ : Fin 3} {t s : ℝ} (ht : 0 < t) (hs : 0 < s)
    (he : mscProbability σ t = mscProbability τ s) : σ = τ ∧ t = s := by
  have hστ : σ = τ := by
    by_contra hne
    have hleft := msc_concordant_gt ht σ
    have hright := msc_discordant_lt hs hne
    have hh := congrFun he σ
    linarith
  subst τ
  exact ⟨rfl, msc_length_injective σ he⟩

theorem law_vector_injective (σ : R → Fin 3) : Function.Injective (lawVector σ) := by
  intro t s he
  funext i
  exact msc_length_injective (σ i) (congrFun he i)

theorem fixed_labels_family_iff (σ : R → Fin 3) (A : Matrix R E ℝ) (B : Matrix R F ℝ) :
    ProbabilityFamily σ A = ProbabilityFamily σ B ↔ PositiveImage A = PositiveImage B := by
  constructor
  · intro h
    ext t
    constructor
    · intro ht
      have hm : lawVector σ t ∈ ProbabilityFamily σ B := h ▸ ⟨t, ht, rfl⟩
      obtain ⟨s, hs, he⟩ := hm
      exact (law_vector_injective σ he) ▸ hs
    · intro ht
      have hm : lawVector σ t ∈ ProbabilityFamily σ A := h.symm ▸ ⟨t, ht, rfl⟩
      obtain ⟨s, hs, he⟩ := hm
      exact (law_vector_injective σ he) ▸ hs
  · intro h
    unfold ProbabilityFamily
    rw [h]

theorem equal_families_labels {σ τ : R → Fin 3} {A : Matrix R E ℝ} {B : Matrix R F ℝ}
    (hA : NonnegativeMatrix A) (hB : NonnegativeMatrix B)
    (hrowA : ∀ i, ∃ j, A i j = 1) (hrowB : ∀ i, ∃ j, B i j = 1)
    (he : ProbabilityFamily σ A = ProbabilityFamily τ B) : σ = τ := by
  let x : E → ℝ := fun _ => 1
  have hx : Positive x := fun _ => by norm_num
  have hpA : Positive (A.mulVec x) := visible_positive_length hA hrowA hx
  have hm : lawVector σ (A.mulVec x) ∈ ProbabilityFamily τ B := by
    rw [← he]
    exact ⟨A.mulVec x, ⟨x, hx, rfl⟩, rfl⟩
  obtain ⟨t, ht, hlaw⟩ := hm
  have hpB := positive_image_lengths hB hrowB ht
  funext i
  exact (msc_law_injective (hpA i) (hpB i) (congrFun hlaw.symm i)).1

/-- Full criterion: observed rooted labels and the linked path-length cone must both agree. -/
theorem probability_families_iff {σ τ : R → Fin 3} {A : Matrix R E ℝ} {B : Matrix R F ℝ}
    (hA : Binary A) (hB : Binary B)
    (hrowA : ∀ i, ∃ j, A i j = 1) (hrowB : ∀ i, ∃ j, B i j = 1) :
    ProbabilityFamily σ A = ProbabilityFamily τ B ↔
      σ = τ ∧ ColumnCone A = ColumnCone B := by
  constructor
  · intro he
    have hστ := equal_families_labels (binary_nonnegative hA) (binary_nonnegative hB)
      hrowA hrowB he
    subst τ
    refine ⟨rfl, ?_⟩
    exact (positive_images_iff_cones hA hB).1 ((fixed_labels_family_iff σ A B).1 he)
  · rintro ⟨rfl, hc⟩
    exact (fixed_labels_family_iff σ A B).2 ((positive_images_iff_cones hA hB).2 hc)

theorem probability_families_iff_certificate
    {σ τ : R → Fin 3} {A : Matrix R E ℝ} {B : Matrix R F ℝ}
    (hA : Binary A) (hB : Binary B)
    (hrowA : ∀ i, ∃ j, A i j = 1) (hrowB : ∀ i, ∃ j, B i j = 1) :
    ProbabilityFamily σ A = ProbabilityFamily τ B ↔ σ = τ ∧ ConeCertificate A B := by
  rw [probability_families_iff hA hB hrowA hrowB, cones_iff_certificate]

theorem likelihood_values_equal {σ τ : R → Fin 3} {A : Matrix R E ℝ} {B : Matrix R F ℝ}
    (h : ProbabilityFamily σ A = ProbabilityFamily τ B) (n : R → Fin 3 → ℕ) :
    likelihood n '' ProbabilityFamily σ A = likelihood n '' ProbabilityFamily τ B := by
  rw [h]

theorem profiles_equal {σ τ : R → Fin 3} {A : Matrix R E ℝ} {B : Matrix R F ℝ}
    (h : ProbabilityFamily σ A = ProbabilityFamily τ B) (n : R → Fin 3 → ℕ) :
    profile n σ A = profile n τ B := by
  unfold profile
  rw [h]

theorem likelihood_attainment_equal {σ τ : R → Fin 3} {A : Matrix R E ℝ} {B : Matrix R F ℝ}
    (h : ProbabilityFamily σ A = ProbabilityFamily τ B) (n : R → Fin 3 → ℕ) :
    (∃ p ∈ ProbabilityFamily σ A, likelihood n p = profile n σ A) ↔
      ∃ p ∈ ProbabilityFamily τ B, likelihood n p = profile n τ B := by
  rw [h, profiles_equal h n]

/-- Transfer to a richer observation law with the stated common metric encoding and triple marginal.
The hypothesis is sampling consistency of the richer model, not terrace equality. -/
theorem richer_law_families_iff {Ω : Type*} (σ : R → Fin 3)
    (A : Matrix R E ℝ) (B : Matrix R F ℝ)
    (encode : (R → ℝ) → Ω) (marginal : Ω → R → Fin 3 → ℝ)
    (hm : ∀ t ∈ PositiveImage A ∪ PositiveImage B, marginal (encode t) = lawVector σ t) :
    encode '' PositiveImage A = encode '' PositiveImage B ↔ PositiveImage A = PositiveImage B := by
  have hinj : ∀ t ∈ PositiveImage A ∪ PositiveImage B,
      ∀ s ∈ PositiveImage A ∪ PositiveImage B, encode t = encode s → t = s := by
    intro t ht s hs he
    apply law_vector_injective σ
    rw [← hm t ht, ← hm s hs, he]
  constructor
  · intro h
    ext t
    constructor
    · intro ht
      have hmemb : encode t ∈ encode '' PositiveImage B := h ▸ ⟨t, ht, rfl⟩
      obtain ⟨s, hs, he⟩ := hmemb
      have hst := hinj s (Or.inr hs) t (Or.inl ht) he
      exact hst ▸ hs
    · intro ht
      have hmema : encode t ∈ encode '' PositiveImage A := h.symm ▸ ⟨t, ht, rfl⟩
      obtain ⟨s, hs, he⟩ := hmema
      have hst := hinj s (Or.inl hs) t (Or.inr ht) he
      exact hst ▸ hs
  · intro h
    rw [h]

end LinkedTerraces
