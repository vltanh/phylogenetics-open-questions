module

public import IndependentSwitching.Defs

@[expose] public section

open scoped BigOperators

noncomputable section

/- The finite-law interface fixes the same decision procedures throughout. -/
set_option linter.unusedSectionVars false

namespace IndependentSwitching

universe u v w z

section FiniteLaws

variable {A : Type u} [Fintype A]

theorem mean_const (P : FiniteLaw A) (c : ℝ) : mean P (fun _ => c) = c := by
  simp [mean, ← Finset.sum_mul, P.total]

theorem mean_bounds (P : FiniteLaw A) (f : A → ℝ)
    (hf : ∀ a, 0 ≤ f a ∧ f a ≤ 1) : 0 ≤ mean P f ∧ mean P f ≤ 1 := by
  constructor
  · exact Finset.sum_nonneg fun a _ => mul_nonneg (P.nonneg a) (hf a).1
  · calc
      mean P f ≤ ∑ a, P.mass a * 1 :=
        Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hf a).2 (P.nonneg a)
      _ = 1 := by simpa using P.total

theorem mean_center_div (P : FiniteLaw A) (f : A → ℝ) (c d : ℝ) :
    mean P (fun a => (f a - c) / d) = (mean P f - c) / d := by
  unfold mean
  calc
    (∑ a, P.mass a * ((f a - c) / d)) =
        (∑ a, (P.mass a * f a - P.mass a * c)) / d := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro a _
      simp only [div_eq_mul_inv]
      ring
    _ = _ := by rw [Finset.sum_sub_distrib, ← Finset.sum_mul, P.total, one_mul]

theorem mean_abs_bound (P : FiniteLaw A) (f : A → ℝ) (C : ℝ)
    (hf : ∀ a, |f a| ≤ C) : |mean P f| ≤ C := by
  calc
    |mean P f| ≤ ∑ a, |P.mass a * f a| :=
      Finset.abs_sum_le_sum_abs _ _
    _ = ∑ a, P.mass a * |f a| := by
      apply Finset.sum_congr rfl
      intro a _
      rw [abs_mul, abs_of_nonneg (P.nonneg a)]
    _ ≤ ∑ a, P.mass a * C :=
      Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hf a) (P.nonneg a)
    _ = C := by rw [← Finset.sum_mul, P.total, one_mul]

end FiniteLaws

section Products

variable {T : Type u} {I : Type v} {A : Type w}
  [Fintype I] [DecidableEq I] [Fintype A]

theorem product_moment (P : T → FiniteLaw A) (g : I → A → ℝ) (state : I → T) :
    (∑ x : I → A, emissionWeight P state x * productScore g x) =
      conditionalScore P g state := by
  unfold emissionWeight productScore conditionalScore mean
  simp_rw [← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun i a => (P (state i)).mass a * g i a)).symm

theorem product_score_bound (g : I → A → ℝ) (C : I → ℝ)
    (hg : ∀ i a, |g i a| ≤ C i) (x : I → A) :
    |productScore g x| ≤ ∏ i, C i := by
  rw [productScore, Finset.abs_prod]
  exact Finset.prod_le_prod₀ (fun i _ => abs_nonneg _) (fun i _ => hg i (x i))

theorem conditional_score_bound (P : T → FiniteLaw A) (g : I → A → ℝ)
    (C : I → ℝ) (hg : ∀ i a, |g i a| ≤ C i) (state : I → T) :
    |conditionalScore P g state| ≤ ∏ i, C i := by
  rw [conditionalScore, Finset.abs_prod]
  exact Finset.prod_le_prod₀ (fun i _ => abs_nonneg _)
    (fun i _ => mean_abs_bound _ _ _ (hg i))

theorem emission_normalized (P : T → FiniteLaw A) (state : I → T) :
    (∑ x : I → A, emissionWeight P state x) = 1 := by
  unfold emissionWeight
  rw [← Fintype.prod_sum]
  simp only [FiniteLaw.total, Finset.prod_const_one]

end Products

section DualScore

variable {T : Type u} {I : Type v} {A : Type w}
  [DecidableEq T] [Fintype I] [DecidableEq I] [Fintype A]

theorem centered_factor_mean (P : T → FiniteLaw A) (t : T)
    (rival : I → T) (probe : I → A → ℝ) (i : I) (s : T) :
    mean (P s) (centeredFactor P t rival probe i) =
      (mean (P s) (probe i) - mean (P (rival i)) (probe i)) /
      (mean (P t) (probe i) - mean (P (rival i)) (probe i)) := by
  exact mean_center_div _ _ _ _

theorem centered_factor_bound (P : T → FiniteLaw A) (t : T)
    (rival : I → T) (probe : I → A → ℝ)
    (hp : ∀ i a, 0 ≤ probe i a ∧ probe i a ≤ 1) (i : I) (a : A) :
    |centeredFactor P t rival probe i a| ≤
      1 / |mean (P t) (probe i) - mean (P (rival i)) (probe i)| := by
  have hmean := mean_bounds (P (rival i)) (probe i) (hp i)
  have hnum : |probe i a - mean (P (rival i)) (probe i)| ≤ 1 := by
    apply abs_le.mpr
    constructor <;> linarith [(hp i a).1, (hp i a).2]
  rw [centeredFactor, abs_div]
  exact div_le_div_of_nonneg_right hnum (abs_nonneg _)

theorem dual_score (P : T → FiniteLaw A) (t : T)
    (rival : I → T) (probe : I → A → ℝ)
    (hsep : ∀ i, mean (P t) (probe i) ≠ mean (P (rival i)) (probe i))
    (hcover : ∀ s, s ≠ t → ∃ i, rival i = s) (s : T) :
    conditionalScore P (centeredFactor P t rival probe) (fun _ => s) =
      indicator s t := by
  unfold conditionalScore
  simp_rw [centered_factor_mean]
  by_cases hst : s = t
  · subst s
    simp only [indicator, ite_true]
    apply Finset.prod_eq_one
    intro i _
    exact div_self (sub_ne_zero.mpr (hsep i))
  · have hz : (∏ i, (mean (P s) (probe i) - mean (P (rival i)) (probe i)) /
        (mean (P t) (probe i) - mean (P (rival i)) (probe i))) = 0 := by
      obtain ⟨i, hi⟩ := hcover s hst
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      simp [hi]
    simpa [indicator, hst] using hz

theorem dual_expectation (P : T → FiniteLaw A) (t : T)
    (rival : I → T) (probe : I → A → ℝ)
    (hsep : ∀ i, mean (P t) (probe i) ≠ mean (P (rival i)) (probe i))
    (hcover : ∀ s, s ≠ t → ∃ i, rival i = s) (s : T) :
    (∑ x : I → A, emissionWeight P (fun _ => s) x *
      productScore (centeredFactor P t rival probe) x) = indicator s t := by
  rw [product_moment, dual_score P t rival probe hsep hcover s]

theorem score_bound_nonneg (P : T → FiniteLaw A) (t : T)
    (rival : I → T) (probe : I → A → ℝ) :
    0 ≤ scoreBound P t rival probe := by
  exact Finset.prod_nonneg fun i _ => div_nonneg (by norm_num) (abs_nonneg _)

end DualScore

section HiddenExperiments

variable {O : Type u} {T : Type v} {I : Type w} {A : Type z}
  [Fintype O] [DecidableEq T] [Fintype I] [DecidableEq I] [Fintype A]

theorem observable_l1_error {X : Type*} [Fintype X]
    (D Dhat f : X → ℝ) (B : ℝ) (hf : ∀ x, |f x| ≤ B) :
    |(∑ x, Dhat x * f x) - ∑ x, D x * f x| ≤
      B * ∑ x, |Dhat x - D x| := by
  rw [← Finset.sum_sub_distrib]
  calc
    |∑ x, (Dhat x * f x - D x * f x)| ≤
        ∑ x, |Dhat x * f x - D x * f x| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ x, |Dhat x - D x| * |f x| := by
      apply Finset.sum_congr rfl
      intro x _
      rw [← sub_mul, abs_mul]
    _ ≤ ∑ x, |Dhat x - D x| * B :=
      Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hf x) (abs_nonneg _)
    _ = B * ∑ x, |Dhat x - D x| := by rw [← Finset.sum_mul, mul_comm]

theorem observed_score_formula (W : FiniteLaw O) (P : T → FiniteLaw A)
    (state : O → I → T) (g : I → A → ℝ) :
    observedScore W P state g = ∑ o, W.mass o * conditionalScore P g (state o) := by
  unfold observedScore blockMass
  simp_rw [Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro o _
  rw [← Finset.mul_sum, product_moment]

theorem block_mass_normalized (W : FiniteLaw O) (P : T → FiniteLaw A)
    (state : O → I → T) : (∑ x : I → A, blockMass W P state x) = 1 := by
  unfold blockMass
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, emission_normalized, mul_one]
  exact W.total

theorem initial_mass_nonneg (W : FiniteLaw O) (initial : O → T) (t : T) :
    0 ≤ initialMass W initial t := by
  apply Finset.sum_nonneg
  intro o _
  split_ifs <;> simp [W.nonneg]

theorem initial_mass_eq_zero_iff (W : FiniteLaw O) (initial : O → T) (t : T) :
    initialMass W initial t = 0 ↔ ∀ o, initial o = t → W.mass o = 0 := by
  unfold initialMass
  rw [Finset.sum_eq_zero_iff_of_nonneg]
  · simp
  · intro o _
    split_ifs <;> simp [W.nonneg]

theorem change_mass_nonneg (W : FiniteLaw O) (initial : O → T)
    (state : O → I → T) : 0 ≤ changeMass W initial state := by
  apply Finset.sum_nonneg
  intro o _
  split_ifs <;> simp [W.nonneg]

theorem score_perturbation (W : FiniteLaw O) (P : T → FiniteLaw A)
    (initial : O → T) (state : O → I → T) (t : T) (g : I → A → ℝ)
    (B : ℝ) (_hB : 0 ≤ B)
    (hdual : ∀ s, conditionalScore P g (fun _ => s) = indicator s t)
    (hbound : ∀ s : I → T, |conditionalScore P g s| ≤ B) :
    |observedScore W P state g - initialMass W initial t| ≤
      (B + 1) * changeMass W initial state := by
  rw [observed_score_formula]
  have hmass : initialMass W initial t = ∑ o, W.mass o * indicator (initial o) t := by
    unfold initialMass indicator
    apply Finset.sum_congr rfl
    intro o _
    split_ifs <;> simp
  rw [hmass, ← Finset.sum_sub_distrib]
  calc
    |∑ o, (W.mass o * conditionalScore P g (state o) -
        W.mass o * indicator (initial o) t)|
      ≤ ∑ o, |W.mass o * conditionalScore P g (state o) -
        W.mass o * indicator (initial o) t| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ o, (B + 1) * (if (∀ i, state o i = initial o) then 0 else W.mass o) := by
      apply Finset.sum_le_sum
      intro o _
      by_cases hc : ∀ i, state o i = initial o
      · have he : state o = fun _ => initial o := funext hc
        simp [hc, he, hdual]
      · have hi : |indicator (initial o) t| ≤ 1 := by
          unfold indicator
          split_ifs <;> norm_num
        have hd : |conditionalScore P g (state o) - indicator (initial o) t| ≤ B + 1 := by
          calc
            _ = |conditionalScore P g (state o) + -indicator (initial o) t| := by
              rw [sub_eq_add_neg]
            _ ≤ |conditionalScore P g (state o)| + |-indicator (initial o) t| :=
              abs_add_le _ _
            _ = |conditionalScore P g (state o)| + |indicator (initial o) t| := by
              rw [abs_neg]
            _ ≤ B + 1 := add_le_add (hbound _) hi
        rw [← mul_sub, abs_mul, abs_of_nonneg (W.nonneg o)]
        simpa [hc, mul_comm] using mul_le_mul_of_nonneg_left hd (W.nonneg o)
    _ = (B + 1) * changeMass W initial state := by
      rw [changeMass, Finset.mul_sum]

theorem centered_score_perturbation (W : FiniteLaw O) (P : T → FiniteLaw A)
    (initial : O → T) (state : O → I → T) (t : T)
    (rival : I → T) (probe : I → A → ℝ)
    (hp : ∀ i a, 0 ≤ probe i a ∧ probe i a ≤ 1)
    (hsep : ∀ i, mean (P t) (probe i) ≠ mean (P (rival i)) (probe i))
    (hcover : ∀ s, s ≠ t → ∃ i, rival i = s) :
    |observedScore W P state (centeredFactor P t rival probe) - initialMass W initial t| ≤
      (scoreBound P t rival probe + 1) * changeMass W initial state := by
  apply score_perturbation W P initial state t _ _ (score_bound_nonneg _ _ _ _)
  · exact dual_score P t rival probe hsep hcover
  · intro s
    exact conditional_score_bound P _ _ (centered_factor_bound P t rival probe hp) s

theorem support_threshold (a w m e : ℝ) (hm : 0 < m)
    (hgap : w = 0 ∨ m ≤ w) (herr : |a - w| ≤ e) (he : e < m / 2) :
    m / 2 < a ↔ 0 < w := by
  have hlo := (abs_le.mp herr).1
  have hhi := (abs_le.mp herr).2
  rcases hgap with hw | hw
  · subst w
    constructor <;> intro h <;> linarith
  · constructor <;> intro h <;> linarith

theorem noisy_support_threshold (a ahat w m e eta : ℝ) (hm : 0 < m)
    (hgap : w = 0 ∨ m ≤ w) (herr : |a - w| ≤ e)
    (hdata : |ahat - a| ≤ eta) (he : e + eta < m / 2) :
    m / 2 < ahat ↔ 0 < w := by
  apply support_threshold ahat w m (e + eta) hm hgap _ he
  calc
    |ahat - w| = |(ahat - a) + (a - w)| := by congr 1; ring
    _ ≤ |ahat - a| + |a - w| := abs_add_le _ _
    _ ≤ eta + e := add_le_add hdata herr
    _ = e + eta := add_comm _ _

theorem centered_support_recovery (W : FiniteLaw O) (P : T → FiniteLaw A)
    (initial : O → T) (state : O → I → T) (t : T)
    (rival : I → T) (probe : I → A → ℝ)
    (hp : ∀ i a, 0 ≤ probe i a ∧ probe i a ≤ 1)
    (hsep : ∀ i, mean (P t) (probe i) ≠ mean (P (rival i)) (probe i))
    (hcover : ∀ s, s ≠ t → ∃ i, rival i = s)
    (m : ℝ) (hm : 0 < m) (hgap : initialMass W initial t = 0 ∨ m ≤ initialMass W initial t)
    (hsmall : (scoreBound P t rival probe + 1) * changeMass W initial state < m / 2) :
    m / 2 < observedScore W P state (centeredFactor P t rival probe) ↔
      0 < initialMass W initial t := by
  exact support_threshold _ _ m _ hm hgap
    (centered_score_perturbation W P initial state t rival probe hp hsep hcover) hsmall

end HiddenExperiments

section SwitchBudgets

variable {J : Type u} [Fintype J] [DecidableEq J]

theorem bernoulli_total (p : ℝ) : (∑ b : Bool, bernoulliMass p b) = 1 := by
  simp [bernoulliMass]

theorem switches_total (p : J → ℝ) : (∑ b : J → Bool, switchMass p b) = 1 := by
  unfold switchMass
  rw [← Fintype.prod_sum]
  simp [bernoulliMass]

theorem zero_switch_mass (p : J → ℝ) :
    switchMass p (fun _ => false) = noSwitchMass p := by
  simp [switchMass, noSwitchMass, bernoulliMass]

theorem one_sub_prod_le_sum (s : Finset J) (p : J → ℝ)
    (hp : ∀ j, 0 ≤ p j ∧ p j ≤ 1) :
    1 - ∏ j ∈ s, (1 - p j) ≤ ∑ j ∈ s, p j := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    have hpj := hp j
    have hrec := ih
    have hprod : (∏ k ∈ s, (1 - p k)) ≤ 1 :=
      Finset.prod_le_one₀ (fun k _ => by linarith [(hp k).2])
        (fun k _ => by linarith [(hp k).1])
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    nlinarith

theorem heterogeneous_switch_budget (p : J → ℝ)
    (hp : ∀ j, 0 ≤ p j ∧ p j ≤ 1) :
    1 - noSwitchMass p ≤ switchBudget p := by
  exact one_sub_prod_le_sum Finset.univ p hp

theorem switch_mass_nonneg (p : J → ℝ) (hp : ∀ j, 0 ≤ p j ∧ p j ≤ 1)
    (b : J → Bool) : 0 ≤ switchMass p b := by
  apply Finset.prod_nonneg
  intro j _
  unfold bernoulliMass
  split_ifs <;> linarith [(hp j).1, (hp j).2]

theorem no_switch_mass_nonneg (p : J → ℝ) (hp : ∀ j, 0 ≤ p j ∧ p j ≤ 1) :
    0 ≤ noSwitchMass p := by
  rw [← zero_switch_mass]
  exact switch_mass_nonneg p hp _

end SwitchBudgets

section IndependentRouting

variable {S : Type u} {J : Type v} {T : Type w} {I : Type z}
  [Fintype S] [Fintype J] [DecidableEq J] [Fintype I] [DecidableEq T]

theorem independent_mass_total (rho : FiniteLaw S) (p : J → ℝ) :
    (∑ o : S × (J → Bool), rho.mass o.1 * switchMass p o.2) = 1 := by
  rw [Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum, switches_total, mul_one]
  exact rho.total

theorem independent_law_exists (rho : FiniteLaw S) (p : J → ℝ)
    (hp : ∀ j, 0 ≤ p j ∧ p j ≤ 1) :
    ∃ W : FiniteLaw (S × (J → Bool)),
      ∀ s b, W.mass (s, b) = rho.mass s * switchMass p b := by
  refine ⟨⟨fun o => rho.mass o.1 * switchMass p o.2, ?_, independent_mass_total rho p⟩, ?_⟩
  · intro o
    exact mul_nonneg (rho.nonneg o.1) (switch_mass_nonneg p hp o.2)
  · intro s b
    rfl

theorem independent_initial_mass (rho : FiniteLaw S) (p : J → ℝ)
    (W : FiniteLaw (S × (J → Bool)))
    (hW : ∀ s b, W.mass (s, b) = rho.mass s * switchMass p b)
    (label : S → T) (t : T) :
    initialMass W (fun o => label o.1) t = initialMass rho label t := by
  unfold initialMass
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro s _
  by_cases hs : label s = t
  · simp only [hs, ite_true, hW, ← Finset.mul_sum, switches_total, mul_one]
  · simp [hs]

theorem independent_change_exact (rho : FiniteLaw S) (p : J → ℝ)
    (W : FiniteLaw (S × (J → Bool)))
    (hW : ∀ s b, W.mass (s, b) = rho.mass s * switchMass p b)
    (label : S → T) (trace : S × (J → Bool) → I → T)
    (hzero : ∀ s i, trace (s, fun _ => false) i = label s) :
    changeMass W (fun o => label o.1) trace ≤ 1 - noSwitchMass p := by
  classical
  let z : J → Bool := fun _ => false
  have hgood : (∑ o : S × (J → Bool), if o.2 = z then W.mass o else 0) =
      noSwitchMass p := by
    rw [Fintype.sum_prod_type]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    simp_rw [hW]
    rw [← Finset.sum_mul, rho.total, one_mul]
    exact zero_switch_mass p
  have htotal : (∑ o : S × (J → Bool), if o.2 = z then W.mass o else 0) +
      (∑ o : S × (J → Bool), if o.2 = z then 0 else W.mass o) = 1 := by
    rw [← Finset.sum_add_distrib]
    calc
      _ = ∑ o, W.mass o := by
        apply Finset.sum_congr rfl
        intro o _
        split_ifs <;> simp
      _ = 1 := W.total
  have hchange : changeMass W (fun o => label o.1) trace ≤
      ∑ o : S × (J → Bool), if o.2 = z then 0 else W.mass o := by
    apply Finset.sum_le_sum
    intro o _
    by_cases hz : o.2 = z
    · have ho : o = (o.1, fun _ => false) := by cases o; simp_all [z]
      have hc : ∀ i, trace o i = label o.1 := by
        intro i
        rw [ho]
        exact hzero _ _
      simp [hz, hc]
    · by_cases hc : ∀ i, trace o i = label o.1
      · simp [hz, hc, W.nonneg]
      · simp [hz, hc]
  linarith

theorem independent_change_budget (rho : FiniteLaw S) (p : J → ℝ)
    (hp : ∀ j, 0 ≤ p j ∧ p j ≤ 1)
    (W : FiniteLaw (S × (J → Bool)))
    (hW : ∀ s b, W.mass (s, b) = rho.mass s * switchMass p b)
    (label : S → T) (trace : S × (J → Bool) → I → T)
    (hzero : ∀ s i, trace (s, fun _ => false) i = label s) :
    changeMass W (fun o => label o.1) trace ≤ switchBudget p := by
  exact (independent_change_exact rho p W hW label trace hzero).trans
    (heterogeneous_switch_budget p hp)

theorem initial_support_floor (rho : FiniteLaw S) (label : S → T) (t : T)
    (m : ℝ) (hfloor : ∀ s, m ≤ rho.mass s) :
    initialMass rho label t = 0 ∨ m ≤ initialMass rho label t := by
  classical
  by_cases hex : ∃ s, label s = t
  · right
    obtain ⟨s, hs⟩ := hex
    apply (hfloor s).trans
    calc
      rho.mass s = (if label s = t then rho.mass s else 0) := by simp [hs]
      _ ≤ ∑ o, if label o = t then rho.mass o else 0 := by
        exact Finset.single_le_sum (f := fun o => if label o = t then rho.mass o else 0)
            (fun o _ => by split_ifs <;> simp [rho.nonneg])
          (Finset.mem_univ s)
      _ = initialMass rho label t := rfl
  · left
    unfold initialMass
    apply Finset.sum_eq_zero
    intro s _
    simp only [not_exists] at hex
    simp [hex s]

theorem positive_initial_support (rho : FiniteLaw S) (label : S → T) (t : T)
    (hpos : ∀ s, 0 < rho.mass s) :
    0 < initialMass rho label t ↔ ∃ s, label s = t := by
  classical
  constructor
  · intro h
    by_contra hn
    have hz : initialMass rho label t = 0 := by
      apply (initial_mass_eq_zero_iff rho label t).mpr
      intro s hs
      exact False.elim (hn ⟨s, hs⟩)
    linarith
  · rintro ⟨s, hs⟩
    have hle : rho.mass s ≤ initialMass rho label t := by
      unfold initialMass
      calc
        rho.mass s = (if label s = t then rho.mass s else 0) := by simp [hs]
        _ ≤ ∑ o, if label o = t then rho.mass o else 0 :=
          Finset.single_le_sum (f := fun o => if label o = t then rho.mass o else 0)
            (fun o _ => by split_ifs <;> simp [rho.nonneg])
            (Finset.mem_univ s)
    exact (hpos s).trans_le hle

end IndependentRouting

section UniformInitialization

variable {S : Type u} [Fintype S] [Nonempty S]

theorem uniform_law_exists :
    ∃ rho : FiniteLaw S, ∀ s, rho.mass s = 1 / (Fintype.card S : ℝ) := by
  have hc : (Fintype.card S : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  refine ⟨⟨fun _ => 1 / (Fintype.card S : ℝ), ?_, ?_⟩, ?_⟩
  · intro s
    exact div_nonneg (by norm_num) (Nat.cast_nonneg _)
  · simp [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv, hc]
  · intro s
    rfl

theorem uniform_parent_choices (r : ℕ) :
    ∃ rho : FiniteLaw (Fin r → Bool), ∀ s, rho.mass s = 1 / (2 : ℝ) ^ r := by
  obtain ⟨rho, hrho⟩ := uniform_law_exists (S := Fin r → Bool)
  refine ⟨rho, fun s => ?_⟩
  simpa using hrho s

theorem uniform_floor_of_reticulation_bound (r R : ℕ) (h : r ≤ R) :
    1 / (2 : ℝ) ^ R ≤ 1 / (2 : ℝ) ^ r := by
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) h)

end UniformInitialization

section IntegratedRecovery

variable {S : Type u} {J : Type v} {T : Type w} {I : Type z} {A : Type*}
  [Fintype S] [Fintype J] [DecidableEq J] [Fintype I] [DecidableEq I]
  [DecidableEq T] [Fintype A]

theorem independent_support_exact
    (rho : FiniteLaw S) (p : J → ℝ)
    (W : FiniteLaw (S × (J → Bool)))
    (hW : ∀ s b, W.mass (s, b) = rho.mass s * switchMass p b)
    (label : S → T) (trace : S × (J → Bool) → I → T)
    (hzero : ∀ s i, trace (s, fun _ => false) i = label s)
    (P : T → FiniteLaw A) (t : T) (rival : I → T) (probe : I → A → ℝ)
    (hprobe : ∀ i a, 0 ≤ probe i a ∧ probe i a ≤ 1)
    (hsep : ∀ i, mean (P t) (probe i) ≠ mean (P (rival i)) (probe i))
    (hcover : ∀ s, s ≠ t → ∃ i, rival i = s)
    (m : ℝ) (hm : 0 < m) (hfloor : ∀ s, m ≤ rho.mass s)
    (hsmall : (scoreBound P t rival probe + 1) * (1 - noSwitchMass p) < m / 2) :
    m / 2 < observedScore W P trace (centeredFactor P t rival probe) ↔
      0 < initialMass rho label t := by
  have hmass := independent_initial_mass rho p W hW label t
  have hbudget := independent_change_exact rho p W hW label trace hzero
  have hnonneg : 0 ≤ scoreBound P t rival probe + 1 := by
    linarith [score_bound_nonneg P t rival probe]
  have hsmall' : (scoreBound P t rival probe + 1) *
      changeMass W (fun o => label o.1) trace < m / 2 :=
    (mul_le_mul_of_nonneg_left hbudget hnonneg).trans_lt hsmall
  rw [← hmass]
  exact centered_support_recovery W P _ trace t rival probe hprobe hsep hcover m hm
    (by rw [hmass]; exact initial_support_floor rho label t m hfloor) hsmall'

theorem independent_support_recovery
    (rho : FiniteLaw S) (p : J → ℝ) (hp : ∀ j, 0 ≤ p j ∧ p j ≤ 1)
    (W : FiniteLaw (S × (J → Bool)))
    (hW : ∀ s b, W.mass (s, b) = rho.mass s * switchMass p b)
    (label : S → T) (trace : S × (J → Bool) → I → T)
    (hzero : ∀ s i, trace (s, fun _ => false) i = label s)
    (P : T → FiniteLaw A) (t : T) (rival : I → T) (probe : I → A → ℝ)
    (hprobe : ∀ i a, 0 ≤ probe i a ∧ probe i a ≤ 1)
    (hsep : ∀ i, mean (P t) (probe i) ≠ mean (P (rival i)) (probe i))
    (hcover : ∀ s, s ≠ t → ∃ i, rival i = s)
    (m : ℝ) (hm : 0 < m) (hfloor : ∀ s, m ≤ rho.mass s)
    (hsmall : (scoreBound P t rival probe + 1) * switchBudget p < m / 2) :
    m / 2 < observedScore W P trace (centeredFactor P t rival probe) ↔
      0 < initialMass rho label t := by
  apply independent_support_exact rho p W hW label trace hzero P t rival probe
    hprobe hsep hcover m hm hfloor
  exact (mul_le_mul_of_nonneg_left (heterogeneous_switch_budget p hp)
    (by linarith [score_bound_nonneg P t rival probe])).trans_lt hsmall

end IntegratedRecovery

section RecombinationMutation

theorem xor_state_zero {r L : ℕ} (s : Fin r → Bool) (i : Fin L) :
    xorState (s, fun _ => false) i = s := by
  funext v
  simp [xorState]

theorem vertex_switch_budget {r L : ℕ} (p : Fin r → ℝ) :
    switchBudget (vertexSwitchProbability (L := L) p) =
      ((L - 1 : ℕ) : ℝ) * ∑ v, p v := by
  unfold switchBudget vertexSwitchProbability
  rw [Fintype.sum_prod_type]
  simp [Finset.sum_const, nsmul_eq_mul]

theorem vertex_no_switch {r L : ℕ} (p : Fin r → ℝ) :
    noSwitchMass (vertexSwitchProbability (L := L) p) = (∏ i, (1 - p i)) ^ (L-1) := by
  simp [noSwitchMass, Fintype.prod_prod_type, vertexSwitchProbability]

theorem rm_exact {r R L : ℕ} {T : Type u} {A : Type v}
    [DecidableEq T] [Fintype A]
    (hr : r ≤ R)
    (rho : FiniteLaw (Fin r → Bool))
    (hrho : ∀ s, rho.mass s = 1 / (2 : ℝ) ^ r)
    (p : Fin r → ℝ)
    (W : FiniteLaw ((Fin r → Bool) × ((Fin (L - 1) × Fin r) → Bool)))
    (hW : ∀ s b, W.mass (s, b) =
      rho.mass s * switchMass (vertexSwitchProbability (L := L) p) b)
    (label : (Fin r → Bool) → T) (P : T → FiniteLaw A)
    (t : T) (rival : Fin L → T) (probe : Fin L → A → ℝ)
    (hprobe : ∀ i a, 0 ≤ probe i a ∧ probe i a ≤ 1)
    (hsep : ∀ i, mean (P t) (probe i) ≠ mean (P (rival i)) (probe i))
    (hcover : ∀ s, s ≠ t → ∃ i, rival i = s)
    (hsmall : (scoreBound P t rival probe + 1) *
        (1 - (∏ i, (1 - p i)) ^ (L-1)) < (1 / (2 : ℝ) ^ R) / 2) :
    (1 / (2 : ℝ) ^ R) / 2 <
        observedScore W P (fun o i => label (xorState o i))
          (centeredFactor P t rival probe) ↔
      ∃ s, label s = t := by
  have hfloor : ∀ s, 1 / (2 : ℝ) ^ R ≤ rho.mass s := by
    intro s
    rw [hrho]
    exact uniform_floor_of_reticulation_bound r R hr
  have hinitpos : ∀ s, 0 < rho.mass s := by
    intro s
    rw [hrho]
    positivity
  have hrecover := independent_support_exact rho
    (vertexSwitchProbability (L := L) p) W hW label
    (fun o i => label (xorState o i))
    (by intro s i; rw [xor_state_zero]) P t rival probe hprobe hsep hcover
    (1 / (2 : ℝ) ^ R) (by positivity) hfloor
    (by simpa only [vertex_no_switch] using hsmall)
  exact hrecover.trans (positive_initial_support rho label t hinitpos)

theorem rm_support_recovery {r R L : ℕ} {T : Type u} {A : Type v}
    [DecidableEq T] [Fintype A]
    (hr : r ≤ R)
    (rho : FiniteLaw (Fin r → Bool))
    (hrho : ∀ s, rho.mass s = 1 / (2 : ℝ) ^ r)
    (p : Fin r → ℝ) (hp : ∀ v, 0 ≤ p v ∧ p v ≤ 1)
    (W : FiniteLaw ((Fin r → Bool) × ((Fin (L - 1) × Fin r) → Bool)))
    (hW : ∀ s b, W.mass (s, b) =
      rho.mass s * switchMass (vertexSwitchProbability (L := L) p) b)
    (label : (Fin r → Bool) → T) (P : T → FiniteLaw A)
    (t : T) (rival : Fin L → T) (probe : Fin L → A → ℝ)
    (hprobe : ∀ i a, 0 ≤ probe i a ∧ probe i a ≤ 1)
    (hsep : ∀ i, mean (P t) (probe i) ≠ mean (P (rival i)) (probe i))
    (hcover : ∀ s, s ≠ t → ∃ i, rival i = s)
    (hsmall : (scoreBound P t rival probe + 1) *
        (((L - 1 : ℕ) : ℝ) * ∑ v, p v) < (1 / (2 : ℝ) ^ R) / 2) :
    (1 / (2 : ℝ) ^ R) / 2 <
        observedScore W P (fun o i => label (xorState o i))
          (centeredFactor P t rival probe) ↔
      ∃ s, label s = t := by
  have hfloor : ∀ s, 1 / (2 : ℝ) ^ R ≤ rho.mass s := by
    intro s
    rw [hrho]
    exact uniform_floor_of_reticulation_bound r R hr
  have hinitpos : ∀ s, 0 < rho.mass s := by
    intro s
    rw [hrho]
    positivity
  have hrecover := independent_support_recovery rho
    (vertexSwitchProbability (L := L) p) (fun jv => hp jv.2) W hW label
    (fun o i => label (xorState o i))
    (by intro s i; rw [xor_state_zero]) P t rival probe hprobe hsep hcover
    (1 / (2 : ℝ) ^ R) (by positivity) hfloor
    (by simpa only [vertex_switch_budget] using hsmall)
  exact hrecover.trans (positive_initial_support rho label t hinitpos)

end RecombinationMutation

end IndependentSwitching
