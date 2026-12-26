module
public import SlowSites.Packing
@[expose] public noncomputable section
namespace SlowSites
open Finset Real
open scoped Classical

variable {Ω I : Type} [Fintype Ω] (μ : Law Ω)

lemma mono {X Y : Ω → ℝ} (le : ∀ x, X x ≤ Y x) : mean μ X ≤ mean μ Y :=
  sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (le x) (μ.nonneg x)

lemma const (c : ℝ) : mean μ (fun _ => c) = c := by
  rw [mean,← sum_mul,μ.unit,one_mul]

lemma lin (a b : ℝ) (X : Ω → ℝ) :
    mean μ (fun x => a * X x + b) = a * mean μ X + b := by
  simp only [mean,mul_add,sum_add_distrib,← sum_mul,μ.unit,one_mul,mul_sum]
  exact congrArg (· + b) (sum_congr rfl fun _ _ => by ring)

lemma union (E F G : Ω → Prop) (h : ∀ x, E x → F x ∨ G x) :
    risk μ E ≤ risk μ F + risk μ G := by
  unfold risk mean
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro x _
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (μ.nonneg x)
  by_cases e : E x
  · rcases h x e with f|g
    · simp only [e,f,↓reduceIte]; split <;> norm_num
    simp only [e,g,↓reduceIte]; split <;> norm_num
  simp only [e,↓reduceIte]
  split_ifs <;> norm_num

lemma many (E : Ω → Prop) (S : Finset I) (F : I → Ω → Prop)
    (cover : ∀ x, E x → ∃ i ∈ S, F i x) (b : ℝ) (bound : ∀ i ∈ S, risk μ (F i) ≤ b) :
    risk μ E ≤ S.card * b := by
  let g := fun i x => if F i x then (1:ℝ) else 0
  have pos (i : I) (x : Ω) : 0 ≤ g i x := by unfold g; split <;> norm_num
  calc
    _ ≤ mean μ (fun x => ∑ i ∈ S, g i x) := by
      apply mono
      intro x
      by_cases hx : E x
      · simp only [hx,↓reduceIte]
        obtain ⟨i,hi,u⟩ := cover x hx
        have m := single_le_sum (f := fun j => g j x) (fun j _ => pos j x) hi
        simpa [g,u] using m
      simpa [hx] using sum_nonneg (s := S) (fun i _ => pos i x)
    _ = ∑ i ∈ S, risk μ (F i) := by
      simp only [risk,mean,g,mul_sum]
      rw [sum_comm]
    _ ≤ ∑ _ ∈ S, b := sum_le_sum bound
    _ = _ := by rw [sum_const,nsmul_eq_mul]

lemma moment (X : Ω → ℝ) (a θ : ℝ) (avg : mean μ X = a)
    (low : ∀ x, |X x - a| ≤ 2) (t : |θ| ≤ 1/2) :
    mean μ (fun x => exp (θ * (X x - a))) ≤ exp (4*θ^2) := by
  have est (x : Ω) :
      exp (θ * (X x - a)) ≤ θ * X x + (4*θ^2+1-θ*a) := by
    have small : |θ * (X x - a)| ≤ 1 := by
      rw [abs_mul]
      exact (mul_le_mul t (low x) (abs_nonneg _) (by norm_num)).trans (by norm_num)
    have j : (X x - a)^2 ≤ 4 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (X x - a),low x]
    have w := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le small)).2
    rw [mul_pow] at w
    linarith [mul_le_mul_of_nonneg_left j (sq_nonneg θ)]
  apply le_trans (mono μ est)
  rw [lin,avg]
  linarith [Real.add_one_le_exp (4*θ^2)]

lemma markov (E : Ω → Prop) (Y : Ω → ℝ) (c b : ℝ) (non : ∀ x, 0 ≤ Y x)
    (large : ∀ x, E x → exp c ≤ Y x) (expect : mean μ Y ≤ exp b) :
    risk μ E ≤ exp (b-c) := by
  rw [exp_sub,le_div_iff₀ (exp_pos _)]
  unfold risk mean
  rw [sum_mul]
  apply le_trans _ expect
  apply sum_le_sum
  intro x _
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (μ.nonneg x)
  by_cases e : E x
  · simpa [e] using large x e
  simpa [e] using non x

end SlowSites
