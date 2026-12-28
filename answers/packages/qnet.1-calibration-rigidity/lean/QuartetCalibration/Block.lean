module

public import QuartetCalibration.SiteDefs

@[expose] public section
namespace QuartetCalibration
open Finset

theorem productMass_total {X : Type*} [Fintype X] (p : X → ℝ) (n : ℕ) :
    (∑ x : Fin n → X, productMass p x) = (∑ i, p i)^n := by
  rw [← show (∏ _ : Fin n, ∑ i, p i) = (∑ i, p i)^n by simp]
  exact (Fintype.prod_sum (fun (_ : Fin n) i => p i)).symm

theorem productLaw {X : Type*} [Fintype X] (p : X → ℝ) (hp : IsLaw p) (n : ℕ) :
    IsLaw (fun x : Fin n → X => productMass p x) :=
  ⟨fun _ => prod_nonneg (fun _ _ => hp.1 _),by rw [productMass_total,hp.2,one_pow]⟩

theorem partial_product {X : Type*} [Fintype X] {m : ℕ} (p g : X → ℝ)
    (hp : IsLaw p) (A : Finset (Fin m)) :
    (∑ x : Fin m → X, productMass p x * ∏ i ∈ A, g (x i)) = (∑ x, p x * g x)^A.card := by
  let a (i : Fin m) (x : X) := p x * (if i ∈ A then g x else 1)
  have ev (i) : ∑ x, a i x = if i ∈ A then (∑ x, p x * g x) else 1 := by
    by_cases hi : i ∈ A <;> simp [a,hi,hp.2]
  have eq (x : Fin m → X) : (∏ i, a i (x i)) = productMass p x * ∏ i ∈ A, g (x i) := by
    simp only [a,productMass,prod_mul_distrib,← prod_filter,filter_mem_eq_inter,univ_inter]
  simp_rw [← eq]
  rw [← Fintype.prod_sum a]
  simp_rw [ev]
  simp only [← prod_filter,filter_mem_eq_inter,univ_inter,prod_const]

theorem block_mean {X : Type*} [Fintype X] (p g : X → ℝ) (hp : IsLaw p)
    (n : ℕ) (hn : 0 < n) :
    (∑ x : Fin n → X, productMass p x * blockMean g x) = ∑ x, p x * g x := by
  simp only [blockMean,← mul_div_assoc,← sum_div,mul_sum]
  rw [sum_comm]
  have val (i : Fin n) : (∑ x : Fin n → X, productMass p x * g (x i)) = ∑ x, p x * g x := by
    simpa using partial_product p g hp {i}
  simp only [val,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  field_simp

theorem centered_second_moment {X : Type*} [Fintype X]
    (p f : X → ℝ) (hp : IsLaw p) (hf : (∑ x, p x * f x) = 0) (m : ℕ) :
    (∑ w : Fin m → X, productMass p w * (∑ j, f (w j)) ^ 2) =
      m * ∑ x, p x * f x ^ 2 := by
  have step (t : ℝ) : (∑ x, p x * (f x + t)^2) =
      (∑ x, p x * f x ^ 2) + t^2 := by
    calc
      _ = ∑ x, (p x * f x ^ 2 + p x * f x * (2*t) + p x * t^2) :=
        sum_congr rfl (fun _ _ => by ring)
      _ = _ := by simp only [sum_add_distrib, ← sum_mul, hp.2, hf]; ring
  induction m with
  | zero => simp
  | succ m ih =>
    rw [← (Fin.consEquiv (n:=m) (fun _ => X)).sum_comp, Fintype.sum_prod_type, sum_comm]
    have cons (x : X) (w : Fin m → X) :
        (Fin.consEquiv (n:=m) (fun _ => X)) (x,w) = Fin.cons x w := rfl
    have each (w : Fin m → X) :
        (∑ x, productMass p (Fin.cons x w : Fin (m+1) → X) *
          (∑ j, f ((Fin.cons x w : Fin (m+1) → X) j)) ^ 2) =
        productMass p w * (∑ x, p x * f x ^ 2) + productMass p w * (∑ j, f (w j)) ^ 2 := by
      have eqm (x : X) : productMass p (Fin.cons x w : Fin (m+1) → X) =
          productMass p w * p x := by
        simp [productMass, Fin.prod_univ_succ, mul_comm]
      simp only [eqm, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, mul_assoc,
        ← mul_sum, step, mul_add]
    simp only [cons, each, sum_add_distrib, ← sum_mul, productMass_total, hp.2, one_pow, ih]
    push_cast
    ring


theorem block_variance {X : Type*} [Fintype X] (p g : X → ℝ) (hp : IsLaw p)
    (n : ℕ) (hn : 0 < n) (μ : ℝ) (eq : (∑ x, p x * g x) = μ) :
    (∑ x : Fin n → X, productMass p x * (blockMean g x - μ)^2) =
      ((∑ x, p x * (g x)^2) - μ^2) / n := by
  let f := fun x => g x - μ
  have z : (∑ x, p x * f x) = 0 := by
    simp only [f,mul_sub,sum_sub_distrib,← sum_mul,hp.2,eq,one_mul,sub_self]
  have v : (∑ x, p x * (f x)^2) = (∑ x, p x * (g x)^2) - μ^2 := by
    have d (x) : p x * (f x)^2 = p x * (g x)^2 - p x * g x * (2*μ) + p x * μ^2 := by
      unfold f
      ring
    simp only [d,sum_add_distrib,sum_sub_distrib,← sum_mul,eq,hp.2]
    ring
  have w (x : Fin n → X) : blockMean g x - μ = (∑ i, f (x i)) / n := by
    simp only [f,blockMean,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    field_simp
  simp only [w,div_pow,← mul_div_assoc,← sum_div]
  rw [centered_second_moment p f hp z,v]
  field_simp

theorem block_moment {X : Type*} [Fintype X] (p g : X → ℝ) (hp : IsLaw p)
    (n : ℕ) (hn : 0 < n) (μ q K : ℝ) (eq : (∑ x, p x * g x) = μ)
    (hg : ∀ x, g x ∈ Set.Icc 0 K) (upper : μ ≤ q) (size : K ≤ n * (1-q)) :
    (∑ x : Fin n → X, productMass p x * (blockMean g x)^2) ≤ q := by
  have e : 0 ≤ μ := eq ▸ sum_nonneg (fun x _ => mul_nonneg (hp.1 x) (hg x).1)
  have s : (∑ x, p x * (g x)^2) ≤ μ*K := by
    rw [← eq, sum_mul]
    exact sum_le_sum (fun x _ => by
      rw [sq,mul_assoc (p x) (g x)]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hg x).2 (hg x).1) (hp.1 x))
  have v := block_variance p g hp n hn μ eq
  have b : ((∑ x, p x * (g x)^2) - μ^2) / n ≤ μ * (1-q) := by
    rw [div_le_iff₀ (by positivity : 0 < (n:ℝ))]
    nlinarith [mul_le_mul_of_nonneg_left size e]
  have u := v.trans_le b
  have d (x : Fin n → X) : productMass p x * (blockMean g x - μ)^2 =
      productMass p x * (blockMean g x)^2 - productMass p x * blockMean g x * (2*μ)
      + productMass p x * μ^2 := by ring
  simp only [d,sum_add_distrib,sum_sub_distrib,← sum_mul,block_mean p g hp n hn,
    (productLaw p hp n).2,eq] at u
  nlinarith

end QuartetCalibration
