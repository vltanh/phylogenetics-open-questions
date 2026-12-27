import CriticalHeight.TensorDefs
import CriticalHeight.Moments

noncomputable section
open scoped BigOperators Classical

namespace CriticalHeight

theorem mean_map {Ω Ξ : Type*} [Fintype Ω] [Fintype Ξ]
    (p : Law Ω) (f : Ω → Ξ) (g : Ξ → ℝ) :
    mean (Law.map p f) g = mean p (fun x => g (f x)) := by
  classical
  unfold mean Law.map Law.weight
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  simp [ite_mul]

theorem mean_joint {Ω Ξ : Type*} [Fintype Ω] [Fintype Ξ]
    (p : Law Ω) (q : Ω → Law Ξ) (f : Ω × Ξ → ℝ) :
    mean (Law.joint p q) f = mean p (fun x => mean (q x) (fun y => f (x, y))) := by
  simp only [mean, Law.joint, Law.weight, Fintype.sum_prod_type]
  simp_rw [Finset.mul_sum, mul_assoc]

theorem mean_prod {Ω Ξ : Type*} [Fintype Ω] [Fintype Ξ]
    (p : Law Ω) (q : Law Ξ) (f : Ω → ℝ) (g : Ξ → ℝ) :
    mean (Law.prod p q) (fun z => f z.1 * g z.2) = mean p f * mean q g := by
  rw [Law.prod, mean_joint]
  have hi : ∀ x, mean q (fun y => f x * g y) = f x * mean q g := by
    intro x
    simpa [mul_comm] using mean_mul_const q g (f x)
  simp_rw [hi]
  exact mean_mul_const p f (mean q g)

theorem mean_prod_left {Ω Ξ : Type*} [Fintype Ω] [Fintype Ξ]
    (p : Law Ω) (q : Law Ξ) (f : Ω → ℝ) :
    mean (Law.prod p q) (fun z => f z.1) = mean p f := by
  simpa [mean_const] using mean_prod p q f (fun _ => 1)

theorem mean_prod_right {Ω Ξ : Type*} [Fintype Ω] [Fintype Ξ]
    (p : Law Ω) (q : Law Ξ) (g : Ξ → ℝ) :
    mean (Law.prod p q) (fun z => g z.2) = mean q g := by
  simpa [mean_const] using mean_prod p q (fun _ => 1) g

theorem mean_tensor_product {I : Type*} [Fintype I]
    {Ω : I → Type*} [∀ i, Fintype (Ω i)]
    (p : ∀ i, Law (Ω i)) (f : ∀ i, Ω i → ℝ) :
    mean (Law.tensor p) (fun z => ∏ i, f i (z i)) = ∏ i, mean (p i) (f i) := by
  classical
  unfold mean Law.tensor Law.weight
  simp only [← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun i x => (p i).weight x * f i x)).symm

theorem mean_tensor_coordinate {I : Type*} [Fintype I]
    {Ω : I → Type*} [∀ i, Fintype (Ω i)]
    (p : ∀ i, Law (Ω i)) (f : ∀ i, Ω i → ℝ) (j : I) :
    mean (Law.tensor p) (fun z => f j (z j)) = mean (p j) (f j) := by
  classical
  have h := mean_tensor_product p (fun i x => if i = j then f i x else 1)
  have hl : (fun z : ∀ i, Ω i => ∏ i, if i = j then f i (z i) else 1) =
      (fun z => f j (z j)) := by
    funext z
    simp
  rw [hl] at h
  have hr : (∏ i, mean (p i) (fun x => if i = j then f i x else 1)) = mean (p j) (f j) := by
    have he : ∀ i, mean (p i) (fun x => if i = j then f i x else 1) =
        if i = j then mean (p i) (f i) else 1 := by
      intro i
      by_cases hi : i = j <;> simp [hi, mean_const]
    simp_rw [he]
    simp
  exact h.trans hr

theorem tensor_centered_cross_zero {I : Type*} [Fintype I]
    {Ω : I → Type*} [∀ i, Fintype (Ω i)]
    (p : ∀ i, Law (Ω i)) (f : ∀ i, Ω i → ℝ) (m : I → ℝ)
    (hm : ∀ i, mean (p i) (f i) = m i) (i j : I) (hij : i ≠ j) :
    mean (Law.tensor p) (fun z => (f i (z i) - m i) * (f j (z j) - m j)) = 0 := by
  classical
  let a : ∀ k, Ω k → ℝ := fun k x => if k = i then f k x - m k else 1
  let b : ∀ k, Ω k → ℝ := fun k x => if k = j then f k x - m k else 1
  let g : ∀ k, Ω k → ℝ := fun k x => a k x * b k x
  have he : (fun z : ∀ k, Ω k => (f i (z i) - m i) * (f j (z j) - m j)) =
      (fun z => ∏ k, g k (z k)) := by
    funext z
    simp only [g, Finset.prod_mul_distrib]
    simp [a, b]
  rw [he, mean_tensor_product p g]
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  simp only [g, a, b, if_pos rfl, if_neg hij, ite_true, mul_one]
  rw [mean_sub, mean_const, hm, sub_self]

theorem mean_stationary_kernel {α : Type*} [Fintype α]
    (π : Law α) (kernel : α → Law α)
    (hstationary : ∀ b, (∑ a, π.weight a * (kernel a).weight b) = π.weight b)
    (f : α → ℝ) : mean π (fun a => mean (kernel a) f) = mean π f := by
  unfold mean
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  calc
    (∑ a, π.weight a * ((kernel a).weight b * f b)) =
        (∑ a, π.weight a * (kernel a).weight b) * f b := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro a _
      ring
    _ = π.weight b * f b := by rw [hstationary]

theorem markov_pair_left_marginal {α : Type*} [Fintype α]
    (π : Law α) (left right : α → Law α)
    (hstationary : ∀ b, (∑ a, π.weight a * (left a).weight b) = π.weight b)
    (f : α → ℝ) : mean (markovPairLaw π left right) (fun z => f z.2.1) = mean π f := by
  rw [markovPairLaw, mean_joint]
  simp_rw [mean_prod_left]
  exact mean_stationary_kernel π left hstationary f

theorem markov_pair_right_marginal {α : Type*} [Fintype α]
    (π : Law α) (left right : α → Law α)
    (hstationary : ∀ b, (∑ a, π.weight a * (right a).weight b) = π.weight b)
    (f : α → ℝ) : mean (markovPairLaw π left right) (fun z => f z.2.2) = mean π f := by
  rw [markovPairLaw, mean_joint]
  simp_rw [mean_prod_right]
  exact mean_stationary_kernel π right hstationary f

theorem markov_pair_cross_moment {α : Type*} [Fintype α]
    (π : Law α) (left right : α → Law α) (w : α → ℝ) (qa qb : ℝ)
    (heigenA : ∀ a, mean (left a) w = qa * w a)
    (heigenB : ∀ a, mean (right a) w = qb * w a)
    (hsecond : mean π (fun a => w a ^ 2) = 1) :
    mean (markovPairLaw π left right) (fun z => pairLeft w z * pairRight w z) = qa * qb := by
  rw [markovPairLaw, mean_joint]
  simp only [pairLeft, pairRight]
  simp_rw [mean_prod, heigenA, heigenB]
  have hf : (fun a => qa * w a * (qb * w a)) =
      (fun a => (w a ^ 2) * (qa * qb)) := by funext a; ring
  rw [hf, mean_mul_const, hsecond, one_mul]

theorem stationary_fresh_kernel {α : Type*} [Fintype α] (π : Law α) (b : α) :
    (∑ a, π.weight a * π.weight b) = π.weight b := by
  rw [← Finset.sum_mul, π.total, one_mul]

theorem site_left_marginal {α : Type*} [Fintype α]
    (π : Law α) (left right : α → Law α)
    (hstationary : ∀ b, (∑ a, π.weight a * (left a).weight b) = π.weight b)
    (paired : Bool) (f : α → ℝ) :
    mean (siteLaw π left right paired) (fun z => f z.2.1) = mean π f := by
  exact markov_pair_left_marginal π left _ hstationary f

theorem site_right_marginal {α : Type*} [Fintype α]
    (π : Law α) (left right : α → Law α)
    (hstationary : ∀ b, (∑ a, π.weight a * (right a).weight b) = π.weight b)
    (paired : Bool) (f : α → ℝ) :
    mean (siteLaw π left right paired) (fun z => f z.2.2) = mean π f := by
  cases paired
  · exact markov_pair_right_marginal π left (fun _ => π) (stationary_fresh_kernel π) f
  · exact markov_pair_right_marginal π left right hstationary f

theorem site_cross_moment {α : Type*} [Fintype α]
    (π : Law α) (left right : α → Law α) (w : α → ℝ) (qa qb : ℝ)
    (heigenA : ∀ a, mean (left a) w = qa * w a)
    (heigenB : ∀ a, mean (right a) w = qb * w a)
    (hmean : mean π w = 0) (hsecond : mean π (fun a => w a ^ 2) = 1)
    (paired : Bool) :
    mean (siteLaw π left right paired) (fun z => pairLeft w z * pairRight w z) =
      if paired then qa * qb else 0 := by
  cases paired
  · have he : ∀ a, mean π w = (0 : ℝ) * w a := by intro a; simp [hmean]
    simpa [siteLaw] using markov_pair_cross_moment π left (fun _ => π) w qa 0 heigenA he hsecond
  · exact markov_pair_cross_moment π left right w qa qb heigenA heigenB hsecond

end CriticalHeight
