module

public import SparseClades.Moments
public import SparseClades.CompareDefs

public section
noncomputable section
namespace SparseClades
open SparseCladesChallenge Finset

variable {α Γ : Type*} [Fintype Γ] {S : Family α} {m : ℕ}

theorem sample_nonneg (L : GeneLaw S Γ) (ω : Profile m Γ) : 0 ≤ sampleWeight L ω :=
  prod_nonneg fun _ _ => L.nonneg _

theorem sample_unit (L : GeneLaw S Γ) (m : ℕ) :
    ∑ ω : Profile m Γ, sampleWeight L ω = 1 := by
  simpa only [L.unit, prod_const_one, sampleWeight] using
    (Fintype.prod_sum (fun _ : Fin m => L.w)).symm

theorem independent_product (L : GeneLaw S Γ) (f : Fin m → Γ → ℝ) :
    weightedMean (fun ω : Profile m Γ => sampleWeight L ω) (fun ω => ∏ i, f i (ω i)) =
    ∏ i, weightedMean L.w (f i) := by
  simp only [weightedMean, sampleWeight, Fintype.prod_sum (fun i a => L.w a * f i a),
    prod_mul_distrib]

private theorem marginal (L : GeneLaw S Γ) (f : Γ → ℝ) (i : Fin m) :
    weightedMean (fun ω : Profile m Γ => sampleWeight L ω) (fun ω => f (ω i)) =
      weightedMean L.w f := by
  let b : Fin m → Γ → ℝ := fun j x => if j = i then f x else 1
  have left (ω : Profile m Γ) : (∏ j, b j (ω j)) = f (ω i) := by
    simp [b, prod_ite_eq']
  have right : (∏ j, weightedMean L.w (b j)) = weightedMean L.w f := by
    rw [prod_eq_single i]
    · simp [b]
    · intro j _ hji
      simp [b,hji,weightedMean,L.unit]
    simp
  rw [← right, ← independent_product]
  simp_rw [left]

theorem centered_cross (L : GeneLaw S Γ) (f : Γ → ℝ) (h : weightedMean L.w f = 0)
    (i j : Fin m) (hne : i ≠ j) :
    weightedMean (fun ω : Profile m Γ => sampleWeight L ω)
      (fun ω => f (ω i) * f (ω j)) = 0 := by
  let b : Fin m → Γ → ℝ := fun k x =>
    (if k = i then f x else 1) * (if k = j then f x else 1)
  have left (ω : Profile m Γ) : (∏ k, b k (ω k)) = f (ω i) * f (ω j) := by
    simp only [b, prod_mul_distrib, prod_ite_eq', mem_univ, ite_true]
  have right : (∏ k, weightedMean L.w (b k)) = 0 := by
    apply prod_eq_zero (mem_univ i)
    simpa [b, hne] using h
  simpa only [left, right] using independent_product L b

variable [DecidableEq α]

theorem total_frequency (L : GeneLaw S Γ) : ∑ A ∈ S, population L A = meanSize L := by
  unfold population empirical meanSize
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  have eq : S.filter (fun A => A ∈ L.trees i) = L.trees i := by
    ext A
    exact mem_filter.trans ⟨fun h => h.2, fun h => ⟨L.subset i h,h⟩⟩
  rw [← mul_sum]
  rw [← sum_filter, eq]
  simp

theorem frequency_variance (L : GeneLaw S Γ) (A : Finset α) (m : ℕ) (hm : 0 < m) :
    weightedMean (fun ω : Profile m Γ => sampleWeight L ω)
      (fun ω => (observed L ω A - population L A)^2) =
        population L A * (1 - population L A) / m := by
  let X (i : Γ) : ℝ := if A ∈ L.trees i then 1 else 0
  let p := population L A
  let Y (i : Γ) := X i - p
  have mean : ∑ i, L.w i * X i = p := rfl
  have centered : weightedMean L.w Y = 0 := by
    unfold weightedMean Y
    simp_rw [mul_sub]
    rw [sum_sub_distrib, mean, ← sum_mul, L.unit]
    ring
  have second : weightedMean L.w (fun i => (Y i)^2) = p*(1-p) := by
    have fact (i : Γ) : L.w i * Y i ^ 2 = (L.w i * X i) * (1-2*p) + L.w i * p^2 := by
      unfold Y X
      split <;> ring
    unfold weightedMean
    simp_rw [fact]
    rw [sum_add_distrib, ← sum_mul, mean, ← sum_mul, L.unit]
    ring
  let w : Profile m Γ → ℝ := fun ω => sampleWeight L ω
  let x : Fin m → Profile m Γ → ℝ := fun i ω => Y (ω i)
  have sum : weightedMean w (fun ω => (∑ i, x i ω)^2) = m*(p*(1-p)) := by
    rw [sum_second_moment_identity]
    have diag (i : Fin m) : (∑ j, weightedMean w (fun ω => x i ω * x j ω)) = p*(1-p) := by
      rw [sum_eq_single i]
      · simp_rw [← pow_two]
        exact (marginal L (fun a => (Y a)^2) i).trans second
      · intro j _ h
        exact centered_cross L Y centered i j h.symm
      simp
    simp_rw [diag]
    simp
  have mpos : (0:ℝ) < m := by exact_mod_cast hm
  have eq (ω : Profile m Γ) :
      observed L ω A - population L A = (∑ i, x i ω) / (m:ℝ) := by
    change (∑ i, X (ω i)) / (m:ℝ) - p = (∑ i, (X (ω i) - p)) / (m:ℝ)
    rw [sum_sub_distrib]
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    field_simp
  simp_rw [eq, div_pow]
  unfold weightedMean at sum ⊢
  simp_rw [← mul_div_assoc]
  rw [← sum_div]
  change (∑ ω, w ω * (∑ i, x i ω)^2) / (m:ℝ)^2 = p*(1-p) / m
  rw [sum]
  field_simp

theorem table_second_moment (L : GeneLaw S Γ) (m : ℕ) (hm : 0 < m) :
    weightedMean (fun ω : Profile m Γ => sampleWeight L ω)
      (fun ω => (l1Error S (observed L ω) (population L))^2) ≤
      S.card * (meanSize L / m) := by
  let e : Profile m Γ → Finset α → ℝ := fun ω A => observed L ω A - population L A
  let w : Profile m Γ → ℝ := fun ω => sampleWeight L ω
  have point (ω : Profile m Γ) : w ω * (l1Error S (observed L ω) (population L))^2 ≤
      S.card * ∑ A ∈ S, w ω * (e ω A)^2 := by
    have cs := sq_sum_le_card_mul_sum_sq (s := S) (f := fun A => |e ω A|)
    simp only [sq_abs] at cs
    rw [← mul_sum, mul_left_comm]
    exact mul_le_mul_of_nonneg_left cs (sample_nonneg L ω)
  unfold weightedMean
  refine le_trans (sum_le_sum (fun ω _ => point ω)) ?_
  rw [← mul_sum, sum_comm]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  rw [← total_frequency, sum_div]
  apply sum_le_sum
  intro A _
  apply (frequency_variance L A m hm).le.trans
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  nlinarith [sq_nonneg (population L A)]

end SparseClades
