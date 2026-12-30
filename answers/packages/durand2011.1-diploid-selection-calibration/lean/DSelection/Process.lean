module

public import DSelection.ProcessDefs
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

@[expose] public section
namespace DSelection
open Finset

theorem avg_reweight {S : Type*} [Fintype S] (p w f : S → ℝ) :
    avg (reweight p w) f = avg p (fun x => w x * f x) / avg p w := by
  simp only [avg,reweight]
  simp only [div_eq_mul_inv, sum_mul]
  apply sum_congr rfl
  intro x _
  ring

theorem reweight_law {S : Type*} [Fintype S] (p w : S → ℝ) (hp : Law p)
    (hw : ∀ x, 0 ≤ w x) (pos : 0 < avg p w) :
    Law (reweight p w) := by
  refine ⟨fun x => div_nonneg (mul_nonneg (hp.1 x) (hw x)) pos.le, ?_⟩
  simp only [reweight,div_eq_mul_inv, ← sum_mul]
  exact mul_inv_cancel₀ pos.ne'

theorem general_reweight {S : Type*} [Fintype S] (p q : S → ℝ) (hp : Law p) (hq : Law q)
    (supp : ∀ y, p y = 0 → q y = 0) :
    (∀ y, 0 ≤ q y / p y) ∧ avg p (fun y => q y / p y) = 1 ∧
      reweight p (fun y => q y / p y) = q := by
  have each (y) : p y * (q y / p y) = q y := by
    by_cases h : p y = 0
    · simp [h,supp y h]
    · exact mul_div_cancel₀ (q y) h
  have norm : avg p (fun y => q y / p y) = 1 := by
    simp only [avg,each,hq.2]
  refine ⟨fun y => div_nonneg (hq.1 y) (hp.1 y),norm,?_⟩
  funext y
  rw [reweight,norm,each,div_one]

theorem marginal_viability {H : Type*} [Fintype H] (p : H → ℝ) (W : H → H → ℝ) :
    diploidMarginal p W = reweight p (fun y => avg p (W y)) := by
  funext y
  simp only [diploidMarginal,paired,reweight,avg,mul_sum,mul_assoc]

theorem additive_viability {H : Type*} [Fintype H] (p u : H → ℝ) (hp : Law p)
    (mean : avg p u = 0) :
    diploidMarginal p (fun y t => 1 + u y + u t) = reweight p (fun y => 1 + u y) := by
  rw [marginal_viability]
  have h (y : H) : avg p (fun t => 1 + u y + u t) = 1 + u y := by
    unfold avg at *
    rw [show (fun t => p t * (1 + u y + u t)) = fun t =>
      p t * (1 + u y) + p t * u t by funext t; ring]
    rw [sum_add_distrib, ← sum_mul,hp.2,mean]
    ring
  rw [funext h]

theorem selected_change {S : Type*} [Fintype S] (p w f : S → ℝ) (h : 0 < avg p w) :
    avg (reweight p w) f - avg p f = covar p w f / avg p w := by
  rw [avg_reweight,covar]
  field_simp

lemma avg_center {S : Type*} [Fintype S] (p f g : S → ℝ) (c : ℝ) :
    avg p (fun x => f x - c * g x) = avg p f - c * avg p g := by
  simp only [avg,mul_sub,sum_sub_distrib,mul_sum]
  congr 1
  apply sum_congr rfl
  intro x _
  ring

lemma avg_mono {S : Type*} [Fintype S] (p f g : S → ℝ) (hp : ∀ x, 0 ≤ p x)
    (fg : ∀ x, f x ≤ g x) : avg p f ≤ avg p g := by
  exact sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (fg x) (hp x))

theorem transition_law {S : Type*} [Fintype S] (s : Stage S) (hs : s.valid) (x : S)
    (on : Bool) : Law (s.row on x) := by
  cases on
  · exact (hs x).1
  · exact reweight_law _ _ (hs x).1 (hs x).2.1 (hs x).2.2

theorem history_law {S : Type*} [Fintype S] (ss : List (Stage S)) (ok : ∀ s ∈ ss, s.valid)
    (on : Bool) (f : S → ℝ) (hf : ∀ x, 0 ≤ f x) (x : S) :
    0 ≤ value on ss f x ∧ value on ss (fun _ => 1) x = 1 := by
  induction ss generalizing x with
  | nil => exact ⟨hf x,rfl⟩
  | cons s ss ih =>
    have t := ih (fun u hu => ok u (by simp [hu]))
    have q := transition_law s (ok s (by simp)) x on
    refine ⟨sum_nonneg (fun y _ => mul_nonneg (q.1 y) (t y).1),?_⟩
    simp only [value,avg,fun y => (t y).2,mul_one,q.2]

theorem history_center {S : Type*} [Fintype S] (on : Bool) (ss : List (Stage S))
    (f g : S → ℝ) (c : ℝ) (x : S) :
    value on ss (fun y => f y - c * g y) x = value on ss f x - c * value on ss g x := by
  induction ss generalizing x with
  | nil => rfl
  | cons s ss ih =>
    rw [value,value,value,funext ih,avg_center]

theorem payoff_response {S : Type*} [Fintype S] (ss : List (Stage S))
    (ok : ∀ s ∈ ss, s.valid) (f : S → ℝ) (x : S) :
    value true ss f x - value false ss f x = response ss f x := by
  induction ss generalizing x with
  | nil => simp [value,response]
  | cons s ss ih =>
    have t := ih (fun u hu => ok u (by simp [hu]))
    have e := selected_change _ _ (value false ss f) (ok s (by simp) x).2.2
    have h := avg_center (s.row true x) (value true ss f) (value false ss f) 1
    simp only [one_mul,t] at h
    rw [value,value,response, ← e,h]
    simp only [Stage.row, Bool.false_eq_true, ↓reduceIte]
    ring

theorem ratio_response {S : Type*} [Fintype S] (ss : List (Stage S)) (ok : ∀ s ∈ ss, s.valid)
    (u v : S → ℝ) (x : S) (h0 : 0 < value false ss v x) (h1 : 0 < value true ss v x) :
    ratio true ss u v x - ratio false ss u v x =
      response ss (fun y => u y - ratio false ss u v x * v y) x / value true ss v x := by
  rw [← payoff_response ss ok,history_center,history_center,ratio,ratio]
  field_simp
  ring


theorem offspring_choices {H : Type*} [Fintype H] (n : ℕ) (p w : H → ℝ)
    (hp : Law p) (hw : ∀ x, 0 ≤ w x) (pos : 0 < avg p w) :
    let P := fun a : Fin n → H => ∏ i, p (a i)
    let W := fun a : Fin n → H => ∏ i, w (a i)
    Law P ∧ (∀ a, 0 ≤ W a) ∧ avg P W = (avg p w)^n ∧ 0 < avg P W ∧
      ∀ a, reweight P W a = ∏ i, reweight p w (a i) := by
  intro P W
  have total (v : H → ℝ) : (∑ a : Fin n → H, ∏ i, v (a i)) = (∑ y, v y)^n := by
    rw [← Fintype.prod_sum (fun (_ : Fin n) y => v y)]
    simp
  have mean : avg P W = (avg p w)^n := by
    simp only [avg,P,W, ← prod_mul_distrib]
    exact total (fun y => p y * w y)
  refine ⟨⟨fun a => prod_nonneg (fun i _ => hp.1 (a i)),?_⟩,
    fun a => prod_nonneg (fun i _ => hw (a i)),mean,by rw [mean]; positivity,?_⟩
  · simp only [P,total,hp.2,one_pow]
  · intro a
    rw [reweight,mean]
    simp only [reweight,prod_div_distrib,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin]
    rfl

end DSelection
