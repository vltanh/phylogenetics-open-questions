module

public import SplitTest.SiteDefs

@[expose] public section

noncomputable section
namespace SplitTest
open Finset
open scoped Classical BigOperators

variable {A I : Type} [Fintype A] [Fintype I] {p : A → ℝ} {f g : A → ℝ}

theorem avg_mul (p f : A → ℝ) (c : ℝ) :
    avg p (fun x => c * f x) = c * avg p f := by
  simp [avg, mul_sum, mul_left_comm]

theorem avg_sum (p : A → ℝ) (f : I → A → ℝ) :
    avg p (fun x => ∑ i, f i x) = ∑ i, avg p (f i) := by
  simp only [avg,mul_sum]
  exact sum_comm

theorem avg_sub (p f g : A → ℝ) :
    avg p (fun x => f x - g x) = avg p f - avg p g := by
  simp [avg,mul_sub,sum_sub_distrib]

theorem avg_neg (p f : A → ℝ) :
    avg p (fun x => -f x) = -avg p f := by simp [avg,sum_neg_distrib]

theorem Law.const (h : Law p) (a : ℝ) : avg p (fun _ => a) = a := by
  rw [avg, ← sum_mul, h.2, one_mul]

theorem Law.mono (h : Law p) (sub : ∀ x, f x ≤ g x) : avg p f ≤ avg p g :=
  sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (sub x) (h.1 x)

theorem Law.nonneg (h : Law p) (b : ∀ x, 0 ≤ f x) : 0 ≤ avg p f :=
  sum_nonneg fun i _ => mul_nonneg (h.1 i) (b i)

theorem Law.subset (h : Law p) {B C : A → Prop} (sub : ∀ x, B x → C x) :
    chance p B ≤ chance p C := by
  apply h.mono
  intro x
  split_ifs with l m m
  · exact le_rfl
  · exact (m (sub _ l)).elim
  · exact zero_le_one
  · exact le_rfl

theorem Law.union (h : Law p) (f : I → A → Prop) :
    chance p (fun x => ∃ i, f i x) ≤ ∑ i, chance p (f i) := by
  unfold chance
  rw [← avg_sum p (fun i x => if f i x then 1 else 0)]
  apply h.mono
  intro x
  have nonneg (i : I) (_ : i ∈ univ) : 0 ≤ if f i x then (1:ℝ) else 0 := by split <;> norm_num
  split
  · rename_i yes
    obtain ⟨i,m⟩ := yes
    simpa [m] using single_le_sum nonneg (mem_univ i)
  · exact sum_nonneg nonneg

theorem Law.either (h : Law p) (f g : A → Prop) :
    chance p (fun x => f x ∨ g x) ≤ chance p f + chance p g := by
  unfold chance avg
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro x _
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (h.1 x)
  dsimp only
  split_ifs <;> first | linarith | tauto

theorem avg_factor [DecidableEq I] (p f : I → A → ℝ) :
    avg (fun x : I → A => ∏ i, p i (x i)) (fun x => ∏ i, f i (x i)) =
      ∏ i, avg (p i) (f i) := by
  unfold avg
  rw [Fintype.prod_sum (fun i a => p i a * f i a)]
  simp [prod_mul_distrib]

theorem Law.product [DecidableEq I] {q : I → A → ℝ} (h : ∀ i, Law (q i)) :
    Law (fun x : I → A => ∏ i, q i (x i)) := by
  refine ⟨fun x => prod_nonneg fun i _ => (h i).1 _,?_⟩
  rw [← Fintype.prod_sum q]
  exact prod_eq_one fun i _ => (h i).2

theorem Law.sample (h : Law p) (n : ℕ) : Law (iid n p) :=
  Law.product (q:=fun _ : Fin n => p) (fun _ => h)

theorem avg_iid (n : ℕ) (p f : A → ℝ) :
    avg (iid n p) (fun x => ∏ i, f (x i)) = (avg p f)^n := by
  unfold iid
  simpa using avg_factor (fun _ : Fin n => p) (fun _ => f)

theorem Law.cauchy (h : Law p) (f g : A → ℝ) :
    (avg p (fun x => f x * g x))^2 ≤ avg p (fun x => f x ^ 2) * avg p (fun x => g x ^ 2) := by
  have t := sum_mul_sq_le_sq_mul_sq univ (fun x => Real.sqrt (p x)*f x)
    (fun x => Real.sqrt (p x)*g x)
  have eq (x : A) : Real.sqrt (p x)*f x * (Real.sqrt (p x)*g x) =
      p x * (f x * g x) := by
    rw [mul_mul_mul_comm, Real.mul_self_sqrt (h.1 x)]
  simpa only [avg,eq,mul_pow,Real.sq_sqrt (h.1 _)] using t

end SplitTest
