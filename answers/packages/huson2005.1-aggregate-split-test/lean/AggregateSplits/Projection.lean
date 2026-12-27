module

public import AggregateSplits.Site
public import AggregateSplits.ProjectionDefs

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Finset
open scoped BigOperators Classical ENNReal NNReal Topology
noncomputable section

namespace AggregateSplits

variable {E : Type*} [Fintype E] [DecidableEq E] {family : CompletionFamily E}

variable {t : ℕ}


def arcSide (a b i : Fin t) : ℝ := if a ≤ i ∧ i < b then 1 else 0

theorem previous_val (i : Fin t) :
    (previous i).val = if i.val = 0 then t - 1 else i.val - 1 := by
  unfold previous
  simp only
  split
  · next h => rw [h, zero_add, Nat.mod_eq_of_lt (by omega)]
  · next h =>
    rw [show i.val + t - 1 = (i.val - 1) + t by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]

theorem jumps {a b : Fin t} (ab : a < b) (i : Fin t) :
    arcSide a b i - arcSide a b (previous i) =
      if i = a then 1 else if i = b then -1 else 0 := by
  have hx := previous_val i
  split at hx <;> unfold arcSide <;> split_ifs <;> norm_num1
  all_goals omega

theorem column_formula (a b i j : Fin t) :
    splitColumn a b i j = arcSide a b i + arcSide a b j -
      2 * arcSide a b i * arcSide a b j := by
  unfold splitColumn arcSide
  by_cases h : a ≤ i ∧ i < b <;> by_cases g : a ≤ j ∧ j < b <;> norm_num [h,g]

theorem circular_column_inverse {t : ℕ} (i j a b : Fin t) (_size : 3 ≤ t)
    (ij : i < j) (ab : a < b) :
    circularCoefficient (splitColumn a b) i j = if i = a ∧ j = b then 1 else 0 := by
  have he : circularCoefficient (splitColumn a b) i j =
      -(arcSide a b i - arcSide a b (previous i)) *
       (arcSide a b j - arcSide a b (previous j)) := by
    simp only [circularCoefficient, column_formula]
    ring
  rw [he, jumps ab, jumps ab]
  split_ifs <;> first | omega | norm_num

/-- Left inversion for every linear combination, including zero weights. -/
theorem circular_linear_inverse {t : ℕ} (size : 3 ≤ t) (i j : Fin t) (ij : i < j)
    (r : Fin t → Fin t → ℝ) :
    circularCoefficient (fun u v => ∑ a, ∑ b, if a < b then r a b * splitColumn a b u v else 0)
      i j = r i j := by
  have h (a b : Fin t) : circularCoefficient
      (fun u v => if a < b then r a b * splitColumn a b u v else 0) i j =
      if i = a then if j = b then r a b else 0 else 0 := by
    by_cases ab : a < b
    · simp only [ab, ↓reduceIte]
      have he : circularCoefficient (fun u v => r a b * splitColumn a b u v) i j =
          r a b * circularCoefficient (splitColumn a b) i j := by unfold circularCoefficient; ring
      rw [he, circular_column_inverse i j a b size ij ab]
      split_ifs <;> simp
      all_goals omega
    · simp only [ab, ↓reduceIte, circularCoefficient]
      split_ifs <;> norm_num
      omega
  have hm : (∑ a, ∑ b, circularCoefficient
      (fun u v => if a < b then r a b * splitColumn a b u v else 0) i j) = r i j := by
    simp [h]
  rw [← hm]
  simp only [circularCoefficient, ← sum_div, sum_sub_distrib, sum_add_distrib]


theorem all_pairs {E Ω : Type*} [Fintype E] [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (l : ℕ) (hl : 0 < l)
    (X : Fin l → Ω → E → ℝ) (μ : E → ℝ) (h : siteModel P X μ)
    (t r : ℝ) (ht : 0 < t) :
    prob P {z | ∃ e, r < |average X z e - μ e|} ≤
      2*(Fintype.card E:ℝ) * Real.exp (t^2/(8*l)-t*r) := by
  let A := fun e => {z | r < |average X z e - μ e|}
  have h1 (e : E) : P.real (A e) ≤ 2 * Real.exp (t^2/(8*l) - t*r) := by
    let a := fun i : E => if i = e then (1:ℝ) else 0
    have ha : weightsOn a := ⟨fun _ => by unfold a;split <;> norm_num, by simp [a]⟩
    have hp := site_confidence P l hl X μ h a ha t (Real.exp (t*r)) (Real.exp_pos _)
    rw [Real.exp_sub, ← mul_div_assoc]
    refine le_trans (measureReal_mono ?_) hp
    intro z hz
    by_contra hh
    have hb : potential a t (average X z) μ ≤ Real.exp (t*r) :=
      le_of_not_gt (show ¬Real.exp (t*r) < _ from hh)
    have hd := adaptive_budget a a _ _ 1 t _ r ha zero_le_one ht
      (fun _ => by simp) hb (by simp)
    simp [discrepancy, a] at hd
    exact (show r < |average X z e - μ e| from hz).not_ge hd
  have he : {z | ∃ e, r < |average X z e - μ e|} = ⋃ e ∈ univ, A e := by ext; simp [A]
  rw [he]
  refine (measureReal_biUnion_finset_le univ A).trans ((sum_le_sum fun i _ => h1 i).trans_eq ?_)
  rw [sum_const, card_univ, nsmul_eq_mul]
  ring

theorem circle_transfer (n : ℕ) (hn : 3 ≤ n) (x μ : Fin n × Fin n → ℝ) (r : ℝ)
    (h : ∀ e, |x e - μ e| ≤ r) : simultaneousCircle x μ r := by
  intro π b hb i j hij
  have he : circularCoefficient (fun a c => μ (π a, π c)) i j = b i j := by
    simp_rw [hb]
    exact circular_linear_inverse hn i j hij b
  rw [← he, circularCoefficient, circularCoefficient]
  have h1 := abs_le.mp (h (π i, π j))
  have h2 := abs_le.mp (h (π (previous i), π (previous j)))
  have h3 := abs_le.mp (h (π i, π (previous j)))
  have h4 := abs_le.mp (h (π (previous i), π j))
  rw [abs_le]
  constructor <;> linarith

theorem circle_intervals {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (l : ℕ) (hl : 0 < l) (n : ℕ) (hn : 3 ≤ n)
    (X : Fin l → Ω → Fin n × Fin n → ℝ) (μ : Fin n × Fin n → ℝ) (h : siteModel P X μ)
    (r : ℝ) (hr : 0 < r) :
    prob P {z | ¬simultaneousCircle (average X z) μ r} ≤
      2*(n:ℝ)^2 * Real.exp (-2*l*r^2) := by
  have hx := all_pairs P l hl X μ h (4*l*r) r (by positivity)
  rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, ← sq,
    show (4*(l:ℝ)*r)^2/(8*l)-4*l*r*r = -2*l*r^2 by field_simp; ring] at hx
  refine le_trans (measureReal_mono ?_) hx
  intro z hz
  by_contra hd
  exact hz (circle_transfer n hn _ _ r (fun e => le_of_not_gt fun he => hd ⟨e,he⟩))

end AggregateSplits
