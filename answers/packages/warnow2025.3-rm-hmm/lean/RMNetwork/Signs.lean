module
public import RMNetwork.Means
import Mathlib.Tactic
@[expose] public noncomputable section
namespace RMNetwork
open Finset Filter
open scoped Classical

open MvPolynomial MeasureTheory ProbabilityTheory


theorem polynomial_bound {Ω : Type} (P : MvPolynomial Ω ℝ) (p : Ω → ℝ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ q : Ω → ℝ, ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1 →
      (∀ i, |q i - p i| ≤ ε) → |eval q P - eval p P| ≤ L * ε := by
  induction P using MvPolynomial.induction_on with
  | C a => exact ⟨0,le_rfl,fun _ _ _ _ _ => by simp⟩
  | add P Q h g =>
    obtain ⟨A,a,f⟩ := h
    obtain ⟨B,b,k⟩ := g
    refine ⟨A+B,add_nonneg a b,?_⟩
    intro q ε hε e hc
    rw [map_add, map_add, add_sub_add_comm, add_mul]
    exact (abs_add_le _ _).trans (add_le_add (f q ε hε e hc) (k q ε hε e hc))
  | mul_X P i h =>
    obtain ⟨A,a,f⟩ := h
    refine ⟨A*(1+|p i|) + |eval p P|,by positivity,?_⟩
    intro q ε hε e hc
    have qi : |q i| ≤ 1 + |p i| := by
      simpa using (abs_add_le (q i - p i) (p i)).trans (add_le_add_left ((hc i).trans e) _)
    rw [eval_mul,eval_mul,eval_X,eval_X]
    rw [show eval q P * q i - eval p P * p i =
      (eval q P - eval p P) * q i + eval p P * (q i - p i) by ring]
    apply le_trans (abs_add_le _ _)
    rw [abs_mul, abs_mul, add_mul, mul_right_comm A]
    exact add_le_add (mul_le_mul (f q ε hε e hc) qi (abs_nonneg _) (by positivity))
      (mul_le_mul_of_nonneg_left (hc i) (abs_nonneg _))

private lemma sign_ok (x y t : ℝ) (ht : 0 ≤ t) (h : |y-x| ≤ t)
    (gap : x = 0 ∨ 2*t < |x|) :
    guarded t y = guarded 0 x := by
  obtain ⟨lo,hi⟩ := abs_le.mp h
  rcases gap with g|g
  · subst x
    unfold guarded
    split_ifs <;> first | rfl | linarith
  · rcases abs_cases x with ⟨e,_⟩|⟨e,_⟩ <;> rw [e] at g <;>
      unfold guarded <;> split_ifs <;> first | rfl | linarith

lemma sign_stable {D I : Type} [Finite I] (P : I → MvPolynomial D ℝ) (s : D → ℝ) :
    ∀ᶠ r : ℕ in atTop, ∀ i, ∀ y : D → ℝ, (∀ j, |y j - s j| ≤ 2 / (r:ℝ)^2) →
      guarded (1/(r:ℝ)) (eval y (P i)) = guarded 0 (eval s (P i)) := by
  rw [eventually_all]
  intro i
  obtain ⟨L,_,lip⟩ := polynomial_bound (P i) s
  have t : Tendsto (fun r : ℕ => (r:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [t.eventually (eventually_ge_atTop 2),t.eventually (eventually_ge_atTop (2*L)),
    t.eventually (eventually_gt_atTop (2/|eval s (P i)|))] with r hr hl hg y h
  change (2:ℝ) ≤ r at hr
  have rp : 0 < (r:ℝ) := by linarith
  refine sign_ok _ _ _ (by positivity)
    ((lip y _ (by positivity) (by rw [div_le_iff₀ (by positivity)]; nlinarith) h).trans ?_) ?_
  · change 2*L ≤ (r:ℝ) at hl
    field_simp
    linarith
  · by_cases e : eval s (P i) = 0
    · exact Or.inl e
    right
    have z := (div_lt_iff₀ (abs_pos.mpr e)).mp hg
    rw [← mul_div_assoc, mul_one, div_lt_iff₀ rp, mul_comm]
    exact z

theorem signConsistent {Ω : Type*} [MeasurableSpace Ω] {D I Y : Type} [Fintype D] [Finite I]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : D → ℕ → Ω → ℝ)
    (s : D → ℝ) (B : ℝ) (bp : 0 < B)
    (meas : ∀ i j, Measurable (X i j)) (indep : ∀ i, iIndepFun (X i) μ)
    (bd : ∀ i j ω, X i j ω ∈ Set.Icc 0 B)
    (mean : ∀ i j, ∫ ω, X i j ω ∂μ = s i)
    (y : ℕ → Ω → D → ℝ)
    (readings : ∀ r : ℕ, 0 < r → ∀ ω i, |y r ω i - average X r ω i| ≤ 1/(r:ℝ)^2)
    (P : I → MvPolynomial D ℝ) (decode : (I → ℤ) → Y)
    (truth : Y) (key : decideSigns P decode 0 s = truth) :
    (∀ᶠ r : ℕ in atTop,
      μ.real {ω | decideSigns P decode (1/(r:ℝ)) (y r ω) ≠ truth} ≤
        2 * (Fintype.card D : ℝ) * Real.exp (-2 * (r:ℝ)^2 / B^2)) ∧
    ∀ᵐ ω ∂μ, ∀ᶠ r : ℕ in atTop, decideSigns P decode (1/(r:ℝ)) (y r ω) = truth := by
  obtain ⟨tail,good⟩ := means_control μ X s B bp meas indep bd mean
  have stable : ∀ᶠ r : ℕ in atTop, ∀ ω, (∀ i, |average X r ω i - s i| ≤ 1/(r:ℝ)^2) →
      decideSigns P decode (1/(r:ℝ)) (y r ω) = truth := by
    filter_upwards [sign_stable P s,eventually_gt_atTop 0] with r ok hr ω bound
    apply Eq.trans _ key
    unfold decideSigns
    congr 1
    funext i
    apply ok
    intro j
    calc
      _ ≤ _ := abs_sub_le (y r ω j) (average X r ω j) (s j)
      _ ≤ 1/(r:ℝ)^2 + 1/(r:ℝ)^2 := add_le_add (readings r hr ω j) (bound j)
      _ = _ := by ring
  constructor
  · filter_upwards [stable,eventually_gt_atTop 0] with r ok hr
    refine le_trans (measureReal_mono ?_) (tail r hr)
    intro ω h
    by_contra bad
    apply h
    exact ok ω fun i => le_of_not_gt fun hi => bad ⟨i,hi⟩
  · filter_upwards [good] with ω hw
    filter_upwards [stable,hw] with r ok close
    exact ok ω close

theorem orderedConsistent {Ω : Type*} [MeasurableSpace Ω] {D I Y : Type} [Fintype D] [Finite I]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : D → ℕ → Ω → ℝ)
    (s : D → ℝ) (B : ℝ) (bp : 0 < B)
    (meas : ∀ i j, Measurable (X i j)) (indep : ∀ i, iIndepFun (X i) μ)
    (bd : ∀ i j ω, X i j ω ∈ Set.Icc 0 B)
    (mean : ∀ i j, ∫ ω, X i j ω ∂μ = s i)
    (y : ℕ → Ω → D → ℝ)
    (readings : ∀ r : ℕ, 0 < r → ∀ ω i, |y r ω i - average X r ω i| ≤ 1/(r:ℝ)^2)
    (P : I → MvPolynomial D ℝ) (test : Y → (I → ℤ) → Bool)
    (order pre post : List Y) (truth : Y)
    (rank : order = pre ++ truth :: post)
    (hit : test truth (fun i => guarded 0 (eval s (P i))) = true)
    (exclude : ∀ c ∈ pre, test c (fun i => guarded 0 (eval s (P i))) ≠ true) :
    (∀ᶠ r : ℕ in atTop,
      μ.real {ω |
        decideSigns P (fun key => order.find? (fun c => test c key)) (1/(r:ℝ)) (y r ω) ≠ some truth} ≤
        2 * (Fintype.card D : ℝ) * Real.exp (-2 * (r:ℝ)^2 / B^2)) ∧
    ∀ᵐ ω ∂μ, ∀ᶠ r : ℕ in atTop,
      decideSigns P (fun key => order.find? (fun c => test c key)) (1/(r:ℝ)) (y r ω) = some truth := by
  apply signConsistent μ X s B bp meas indep bd mean y readings
  let f (c : Y) := test c (fun i => guarded 0 (eval s (P i)))
  have no : pre.find? f = none := List.find?_eq_none.mpr exclude
  have yes : f truth = true := hit
  change order.find? f = some truth
  rw [rank,List.find?_append,no]
  simp [yes]

end RMNetwork
