import ShortEdge.Defs

namespace ShortEdge

open Finset

noncomputable section

variable {A B : Type*} [Fintype A] [Fintype B]

theorem expectation_nonneg (P : Law A) {f : A → ℝ} (h : ∀ a, 0 ≤ f a) :
    0 ≤ expectation P f :=
  sum_nonneg fun a _ => mul_nonneg (P.nonneg a) (h a)

theorem expectation_mono (P : Law A) {f g : A → ℝ} (h : ∀ a, f a ≤ g a) :
    expectation P f ≤ expectation P g :=
  sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (h a) (P.nonneg a)

@[simp] theorem expectation_const (P : Law A) (c : ℝ) :
    expectation P (fun _ => c) = c := by
  simp [expectation, ← sum_mul, P.total]

theorem expectation_add (P : Law A) (f g : A → ℝ) :
    expectation P (fun a => f a + g a) = expectation P f + expectation P g := by
  simp [expectation, mul_add, sum_add_distrib]

theorem expectation_sub (P : Law A) (f g : A → ℝ) :
    expectation P (fun a => f a - g a) = expectation P f - expectation P g := by
  simp [expectation, mul_sub, sum_sub_distrib]

theorem expectation_mul_const (P : Law A) (f : A → ℝ) (c : ℝ) :
    expectation P (fun a => f a * c) = expectation P f * c := by
  simp [expectation, mul_assoc, sum_mul]

theorem expectation_const_mul (P : Law A) (c : ℝ) (f : A → ℝ) :
    expectation P (fun a => c * f a) = c * expectation P f := by
  simp [expectation, mul_left_comm, mul_sum]

@[simp] theorem expectation_pure [DecidableEq A] (a : A) (f : A → ℝ) :
    expectation (Law.pure a) f = f a := by
  simp [expectation, Law.pure]

theorem expectation_bind (P : Law A) (F : A → Law B) (f : B → ℝ) :
    expectation (P.bind F) f = expectation P (fun a => expectation (F a) f) := by
  simp only [expectation, Law.bind, sum_mul]
  rw [sum_comm]
  simp_rw [mul_assoc, mul_sum]

theorem indicator_nonneg (E : Prop) : 0 ≤ indicator E := by
  classical
  simp only [indicator]
  split_ifs <;> norm_num

theorem indicator_le_one (E : Prop) : indicator E ≤ 1 := by
  classical
  simp only [indicator]
  split_ifs <;> norm_num

theorem probability_nonneg (P : Law A) (E : A → Prop) : 0 ≤ probability P E :=
  expectation_nonneg P fun _ => indicator_nonneg _

theorem probability_le_one (P : Law A) (E : A → Prop) : probability P E ≤ 1 := by
  calc
    probability P E ≤ expectation P (fun _ => 1) :=
      expectation_mono P fun _ => indicator_le_one _
    _ = 1 := expectation_const P 1

theorem probability_mono (P : Law A) {E F : A → Prop} (h : ∀ a, E a → F a) :
    probability P E ≤ probability P F := by
  classical
  apply expectation_mono
  intro a
  by_cases he : E a
  · simp [indicator, he, h a he]
  · simpa [indicator, he] using indicator_nonneg (F a)

theorem probability_compl (P : Law A) (E : A → Prop) :
    probability P (fun a => ¬E a) = 1 - probability P E := by
  classical
  have hid : (fun a => indicator (¬E a)) = (fun a => 1 - indicator (E a)) := by
    funext a
    by_cases he : E a <;> simp [indicator, he]
  unfold probability
  rw [hid, expectation_sub, expectation_const]

theorem weight_le_one (P : Law A) (a : A) : P.weight a ≤ 1 := by
  calc
    P.weight a ≤ ∑ b, P.weight b := single_le_sum (fun b _ => P.nonneg b) (mem_univ a)
    _ = 1 := P.total

theorem expectation_single_bound [DecidableEq A] (P : Law A) (a : A)
    (f : A → ℝ) (d : ℝ) (ha : f a ≤ d) (h : ∀ b, f b ≤ 1) :
    expectation P f ≤ P.weight a * d + (1 - P.weight a) := by
  have hup : expectation P f ≤ expectation P (fun b => if b = a then d else 1) := by
    apply expectation_mono
    intro b
    by_cases hb : b = a
    · simpa [hb] using ha
    · simpa [hb] using h b
  have heq : expectation P (fun b => if b = a then d else 1) =
      P.weight a * d + (1 - P.weight a) := by
    have hf : (fun b => (if b = a then d else 1 : ℝ)) =
        (fun b => 1 + (if b = a then d - 1 else 0)) := by
      funext b
      split_ifs <;> ring
    rw [hf, expectation_add, expectation_const]
    simp [expectation]
    ring
  exact hup.trans_eq heq

theorem transported_mono {p x y : ℝ} (hp : p ≤ 1) (h : x ≤ y) :
    transported p x ≤ transported p y := by
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hp))

theorem transported_unit {p x : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    0 ≤ transported p x ∧ transported p x ≤ 1 := by
  constructor
  · exact add_nonneg hp0 (mul_nonneg (sub_nonneg.mpr hp1) hx0)
  · have h := mul_nonneg (sub_nonneg.mpr hp1) (sub_nonneg.mpr hx1)
    dsimp [transported]
    nlinarith

variable [DecidableEq A]

theorem error_bounds (P : Law (Finset A)) (s : A) :
    0 ≤ exclusion P s ∧ exclusion P s ≤ failure P s ∧ failure P s ≤ 1 := by
  refine ⟨probability_nonneg P _, ?_, probability_le_one P _⟩
  apply probability_mono P
  intro S hs heq
  simpa [heq] using hs

theorem failure_nonneg (P : Law (Finset A)) (s : A) : 0 ≤ failure P s :=
  (error_bounds P s).1.trans (error_bounds P s).2.1

theorem transport_error (K : Kernel A) (P : A → Law (Finset A)) (s : A)
    {p d : ℝ} (hK : ChannelBound p K) (hd : d ≤ 1)
    (hP : ∀ t, failure (P t) t ≤ d) :
    failure (edgeLaw K P s) s ≤ transported p d := by
  rw [failure, edgeLaw, expectation_bind]
  have h := expectation_single_bound (K s) s
    (fun t => failure (P t) s) d (hP s)
    (fun t => (error_bounds (P t) s).2.2)
  have hmul := mul_nonneg (sub_nonneg.mpr (hK s)) (sub_nonneg.mpr hd)
  dsimp [ChannelBound, transported] at *
  change expectation (K s) (fun t => failure (P t) s) ≤ _
  nlinarith

theorem transport_exclusion (K : Kernel A) (P : A → Law (Finset A)) (s : A)
    {p c : ℝ} (hK : ChannelBound p K) (hc : c ≤ 1)
    (hP : ∀ t, exclusion (P t) t ≤ c) :
    exclusion (edgeLaw K P s) s ≤ transported p c := by
  rw [exclusion, edgeLaw, expectation_bind]
  have h := expectation_single_bound (K s) s
    (fun t => exclusion (P t) s) c (hP s)
    (fun t => (error_bounds (P t) s).2.1.trans (error_bounds (P t) s).2.2)
  have hmul := mul_nonneg (sub_nonneg.mpr (hK s)) (sub_nonneg.mpr hc)
  dsimp [ChannelBound, transported] at *
  change expectation (K s) (fun t => exclusion (P t) s) ≤ _
  nlinarith

theorem singleton_probability (P : Law (Finset A)) (s : A) :
    probability P (fun S => S = {s}) = 1 - failure P s := by
  change probability P (fun S => S = {s}) = 1 - probability P (fun S => S ≠ {s})
  simpa only [ne_eq, not_not] using
    probability_compl P (fun S => S ≠ {s})

theorem accuracy_nonneg (P : Law (Finset A)) (s : A) : 0 ≤ accuracy P s := by
  apply expectation_nonneg
  intro S
  dsimp [uniformReward]
  split_ifs <;> positivity

theorem accuracy_ge_singleton (P : Law (Finset A)) (s : A) :
    1 - failure P s ≤ accuracy P s := by
  rw [← singleton_probability]
  apply expectation_mono
  intro S
  by_cases hS : S = {s}
  · simp [hS, indicator, uniformReward]
  · simp only [indicator, hS, if_false]
    dsimp [uniformReward]
    split_ifs <;> positivity

theorem arbitrary_tie_ge_singleton (P : Law (Finset A)) (s : A)
    (R : Finset A → Law A) (hR : (R {s}).weight s = 1) :
    1 - failure P s ≤ expectation P (fun S => (R S).weight s) := by
  rw [← singleton_probability]
  apply expectation_mono
  intro S
  by_cases hS : S = {s}
  · simp [indicator, hS, hR]
  · simpa [indicator, hS] using (R S).nonneg s

end

end ShortEdge
