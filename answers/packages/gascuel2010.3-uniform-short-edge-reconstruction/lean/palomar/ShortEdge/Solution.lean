import Mathlib

namespace ShortEdgeChallenge

open Finset

noncomputable section

structure Law (A : Type*) [Fintype A] where
  weight : A → ℝ
  nonneg : ∀ a, 0 ≤ weight a
  total : ∑ a, weight a = 1

def Law.pure {A : Type*} [Fintype A] [DecidableEq A] (a : A) : Law A where
  weight b := if b = a then 1 else 0
  nonneg b := by split_ifs <;> norm_num
  total := by simp

def Law.bind {A B : Type*} [Fintype A] [Fintype B]
    (P : Law A) (F : A → Law B) : Law B where
  weight b := ∑ a, P.weight a * (F a).weight b
  nonneg b := sum_nonneg fun a _ => mul_nonneg (P.nonneg a) ((F a).nonneg b)
  total := by
    rw [sum_comm]
    simp_rw [← mul_sum, Law.total, mul_one]
    exact P.total

def expectation {A : Type*} [Fintype A] (P : Law A) (f : A → ℝ) : ℝ :=
  ∑ a, P.weight a * f a

def indicator (P : Prop) : ℝ := by
  classical
  exact if P then 1 else 0

def probability {A : Type*} [Fintype A] (P : Law A) (E : A → Prop) : ℝ :=
  expectation P fun a => indicator (E a)

def fitch {A : Type*} [DecidableEq A] (S T : Finset A) : Finset A :=
  if S ∩ T = ∅ then S ∪ T else S ∩ T

def failureIndicator {A : Type*} [DecidableEq A] (s : A) (S : Finset A) : ℝ :=
  indicator (S ≠ {s})

def exclusionIndicator {A : Type*} [DecidableEq A] (s : A) (S : Finset A) : ℝ :=
  indicator (s ∉ S)

def failure {A : Type*} [Fintype A] [DecidableEq A]
    (P : Law (Finset A)) (s : A) : ℝ := expectation P (failureIndicator s)

def exclusion {A : Type*} [Fintype A] [DecidableEq A]
    (P : Law (Finset A)) (s : A) : ℝ := expectation P (exclusionIndicator s)

def uniformReward {A : Type*} [DecidableEq A] (s : A) (S : Finset A) : ℝ :=
  if s ∈ S then 1 / (S.card : ℝ) else 0

def accuracy {A : Type*} [Fintype A] [DecidableEq A]
    (P : Law (Finset A)) (s : A) : ℝ := expectation P (uniformReward s)

abbrev Kernel (A : Type*) [Fintype A] := A → Law A

def binaryChannel (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : Kernel Bool :=
  fun a => {
    weight := fun b => if b = a then 1 - p else p
    nonneg := by intro b; split_ifs <;> linarith
    total := by cases a <;> simp [Fintype.sum_bool] <;> ring }

def edgeLaw {A : Type*} [Fintype A] [DecidableEq A]
    (K : Kernel A) (P : A → Law (Finset A)) (s : A) : Law (Finset A) :=
  (K s).bind P

def mergeLaw {A : Type*} [Fintype A] [DecidableEq A]
    (P Q : Law (Finset A)) : Law (Finset A) :=
  P.bind fun S => Q.bind fun T => Law.pure (fitch S T)

inductive Tree (A : Type*) [Fintype A] where
  | leaf
  | fork (leftChannel rightChannel : Kernel A) (left right : Tree A)

def rootLaw {A : Type*} [Fintype A] [DecidableEq A] :
    Tree A → A → Law (Finset A)
  | .leaf, s => Law.pure {s}
  | .fork K L T U, s => mergeLaw (edgeLaw K (rootLaw T) s) (edgeLaw L (rootLaw U) s)

def ChannelBound {A : Type*} [Fintype A] (p : ℝ) (K : Kernel A) : Prop :=
  ∀ s, 1 - (K s).weight s ≤ p

def SmallEdges {A : Type*} [Fintype A] (p : ℝ) : Tree A → Prop
  | .leaf => True
  | .fork K L T U => ChannelBound p K ∧ ChannelBound p L ∧ SmallEdges p T ∧ SmallEdges p U

def transported (p x : ℝ) : ℝ := p + (1 - p) * x

def mergeFailure (d₁ c₁ d₂ c₂ : ℝ) : ℝ :=
  c₁ * (1 - d₂) + (1 - d₁) * c₂ + d₁ * d₂

def mergeExclusion (d₁ c₁ d₂ c₂ : ℝ) : ℝ :=
  c₁ * d₂ + d₁ * c₂ - c₁ * c₂

def Barrier (p d c : ℝ) : Prop :=
  0 ≤ c ∧ c ≤ d ∧ d ≤ 1 ∧
  mergeFailure (transported p d) (transported p c)
    (transported p d) (transported p c) ≤ d ∧
  mergeExclusion (transported p d) (transported p c)
    (transported p d) (transported p c) ≤ c

def poissonChange (r : ℕ) (ℓ : ℝ) : ℝ :=
  ((r : ℝ) - 1) / r * (1 - Real.exp (-((r : ℝ) / ((r : ℝ) - 1)) * ℓ))

def PoissonChannel {A : Type*} [Fintype A] [DecidableEq A]
    (ℓ : ℝ) (K : Kernel A) : Prop :=
  ∀ s t, (K s).weight t =
    if t = s then 1 - poissonChange (Fintype.card A) ℓ
    else poissonChange (Fintype.card A) ℓ / ((Fintype.card A : ℝ) - 1)

def PoissonEdges {A : Type*} [Fintype A] [DecidableEq A]
    (ℓplus : ℝ) : Tree A → Prop
  | .leaf => True
  | .fork K L T U =>
      (∃ ℓ, 0 ≤ ℓ ∧ ℓ ≤ ℓplus ∧ PoissonChannel ℓ K) ∧
      (∃ ℓ, 0 ≤ ℓ ∧ ℓ ≤ ℓplus ∧ PoissonChannel ℓ L) ∧
      PoissonEdges ℓplus T ∧ PoissonEdges ℓplus U

end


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



open Finset

noncomputable section

variable {A : Type*} [DecidableEq A]

theorem fitch_comm (S T : Finset A) : fitch S T = fitch T S := by
  simp only [fitch, inter_comm T S, union_comm T S]

theorem fitch_singleton_left (s : A) {T : Finset A} (h : s ∈ T) :
    fitch {s} T = {s} := by
  simp [fitch, singleton_inter_of_mem h]

theorem mem_fitch_singleton_left (s : A) (T : Finset A) : s ∈ fitch {s} T := by
  by_cases h : s ∈ T
  · simp [fitch_singleton_left s h]
  · simp [fitch, singleton_inter_of_notMem h]

theorem mem_fitch_of_both {s : A} {S T : Finset A} (hS : s ∈ S) (hT : s ∈ T) :
    s ∈ fitch S T := by
  have h : S ∩ T ≠ ∅ := ne_empty_of_mem (mem_inter.mpr ⟨hS, hT⟩)
  simp [fitch, h, hS, hT]

theorem fitch_nonempty {S T : Finset A} (hS : S.Nonempty) (hT : T.Nonempty) :
    (fitch S T).Nonempty := by
  unfold fitch
  split_ifs with h
  · exact union_nonempty.mpr (Or.inl hS)
  · exact nonempty_iff_ne_empty.mpr h

theorem failure_indicator_bound (s : A) (S T : Finset A) :
    failureIndicator s (fitch S T) ≤
      mergeFailure (failureIndicator s S) (exclusionIndicator s S)
        (failureIndicator s T) (exclusionIndicator s T) := by
  by_cases hS : S = {s}
  · subst S
    by_cases hm : s ∈ T
    · simp [fitch_singleton_left s hm, failureIndicator, exclusionIndicator, indicator,
        mergeFailure, hm]
    · have hn : T ≠ {s} := by intro h; simp [h] at hm
      simpa [failureIndicator, exclusionIndicator, indicator, mergeFailure, hm, hn]
        using indicator_le_one (fitch {s} T ≠ {s})
  · by_cases hT : T = {s}
    · subst T
      by_cases hm : s ∈ S
      · rw [fitch_comm, fitch_singleton_left s hm]
        simp [failureIndicator, exclusionIndicator, indicator, mergeFailure, hm]
      · simpa [failureIndicator, exclusionIndicator, indicator, mergeFailure, hm, hS]
          using indicator_le_one (fitch S {s} ≠ {s})
    · simpa [failureIndicator, indicator, mergeFailure, hS, hT]
        using indicator_le_one (fitch S T ≠ {s})

theorem exclusion_indicator_bound (s : A) (S T : Finset A) :
    exclusionIndicator s (fitch S T) ≤
      mergeExclusion (failureIndicator s S) (exclusionIndicator s S)
        (failureIndicator s T) (exclusionIndicator s T) := by
  by_cases hS : S = {s}
  · subst S
    simp [failureIndicator, exclusionIndicator, indicator, mergeExclusion,
      mem_fitch_singleton_left]
  · by_cases hT : T = {s}
    · subst T
      have hm : s ∈ fitch S {s} := by
        rw [fitch_comm]
        exact mem_fitch_singleton_left s S
      simp [failureIndicator, exclusionIndicator, indicator, mergeExclusion, hm]
    · by_cases hmS : s ∈ S <;> by_cases hmT : s ∈ T
      · simp [failureIndicator, exclusionIndicator, indicator, mergeExclusion, hS, hT,
          hmS, hmT, mem_fitch_of_both hmS hmT]
      all_goals
        simpa [failureIndicator, exclusionIndicator, indicator, mergeExclusion,
          hS, hT, hmS, hmT] using indicator_le_one (s ∉ fitch S T)

variable [Fintype A]

theorem merge_failure_bound (P Q : Law (Finset A)) (s : A) :
    failure (mergeLaw P Q) s ≤
      mergeFailure (failure P s) (exclusion P s) (failure Q s) (exclusion Q s) := by
  rw [failure, mergeLaw, expectation_bind]
  simp_rw [expectation_bind, expectation_pure]
  calc
    expectation P (fun S => expectation Q (fun T => failureIndicator s (fitch S T))) ≤
        expectation P (fun S => expectation Q (fun T =>
          mergeFailure (failureIndicator s S) (exclusionIndicator s S)
            (failureIndicator s T) (exclusionIndicator s T))) := by
      apply expectation_mono
      intro S
      exact expectation_mono Q fun T => failure_indicator_bound s S T
    _ = mergeFailure (failure P s) (exclusion P s) (failure Q s) (exclusion Q s) := by
      simp only [mergeFailure, expectation_add, expectation_sub,
        expectation_const_mul, expectation_mul_const, expectation_const,
        failure, exclusion]

theorem merge_exclusion_bound (P Q : Law (Finset A)) (s : A) :
    exclusion (mergeLaw P Q) s ≤
      mergeExclusion (failure P s) (exclusion P s) (failure Q s) (exclusion Q s) := by
  rw [exclusion, mergeLaw, expectation_bind]
  simp_rw [expectation_bind, expectation_pure]
  calc
    expectation P (fun S => expectation Q (fun T => exclusionIndicator s (fitch S T))) ≤
        expectation P (fun S => expectation Q (fun T =>
          mergeExclusion (failureIndicator s S) (exclusionIndicator s S)
            (failureIndicator s T) (exclusionIndicator s T))) := by
      apply expectation_mono
      intro S
      exact expectation_mono Q fun T => exclusion_indicator_bound s S T
    _ = mergeExclusion (failure P s) (exclusion P s) (failure Q s) (exclusion Q s) := by
      simp only [mergeExclusion, expectation_add, expectation_sub,
        expectation_const_mul, expectation_mul_const, expectation_const,
        failure, exclusion]

theorem merge_envelope {d₁ c₁ d₂ c₂ d c : ℝ}
    (h₁ : 0 ≤ c₁ ∧ c₁ ≤ d₁ ∧ d₁ ≤ 1)
    (h₂ : 0 ≤ c₂ ∧ c₂ ≤ d₂ ∧ d₂ ≤ 1)
    (hd₁ : d₁ ≤ d) (hc₁ : c₁ ≤ c) (hd₂ : d₂ ≤ d) (hc₂ : c₂ ≤ c)
    (h : 0 ≤ c ∧ c ≤ d ∧ d ≤ 1) :
    mergeFailure d₁ c₁ d₂ c₂ ≤ mergeFailure d c d c ∧
    mergeExclusion d₁ c₁ d₂ c₂ ≤ mergeExclusion d c d c := by
  have hF₁ := mul_nonneg (sub_nonneg.mpr hc₁) (sub_nonneg.mpr h₂.2.2)
  have hF₂ := mul_nonneg (sub_nonneg.mpr hd₁) (sub_nonneg.mpr h₂.2.1)
  have hF₃ := mul_nonneg (sub_nonneg.mpr hc₂) (sub_nonneg.mpr h.2.2)
  have hF₄ := mul_nonneg (sub_nonneg.mpr hd₂) (sub_nonneg.mpr h.2.1)
  have hC₁ := mul_nonneg (sub_nonneg.mpr hc₁) (sub_nonneg.mpr h₂.2.1)
  have hC₂ := mul_nonneg (sub_nonneg.mpr hd₁) h₂.1
  have hC₃ := mul_nonneg (sub_nonneg.mpr hc₂) (sub_nonneg.mpr h.2.1)
  have hC₄ := mul_nonneg (sub_nonneg.mpr hd₂) h.1
  dsimp [mergeFailure, mergeExclusion]
  constructor <;> nlinarith

end



open Finset

noncomputable section

variable {A : Type*} [Fintype A] [DecidableEq A]

theorem fork_envelope (K L : Kernel A) (T U : Tree A) (s : A) {p d c : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hbox : 0 ≤ c ∧ c ≤ d ∧ d ≤ 1)
    (hK : ChannelBound p K) (hL : ChannelBound p L)
    (hT : ∀ t, failure (rootLaw T t) t ≤ d ∧ exclusion (rootLaw T t) t ≤ c)
    (hU : ∀ t, failure (rootLaw U t) t ≤ d ∧ exclusion (rootLaw U t) t ≤ c) :
    failure (rootLaw (.fork K L T U) s) s ≤
      mergeFailure (transported p d) (transported p c) (transported p d) (transported p c) ∧
    exclusion (rootLaw (.fork K L T U) s) s ≤
      mergeExclusion (transported p d) (transported p c) (transported p d) (transported p c) := by
  have hc1 : c ≤ 1 := hbox.2.1.trans hbox.2.2
  have hd0 : 0 ≤ d := hbox.1.trans hbox.2.1
  have hdT := transport_error K (rootLaw T) s hK hbox.2.2 (fun t => (hT t).1)
  have hcT := transport_exclusion K (rootLaw T) s hK hc1 (fun t => (hT t).2)
  have hdU := transport_error L (rootLaw U) s hL hbox.2.2 (fun t => (hU t).1)
  have hcU := transport_exclusion L (rootLaw U) s hL hc1 (fun t => (hU t).2)
  have htrans : 0 ≤ transported p c ∧ transported p c ≤ transported p d ∧
      transported p d ≤ 1 :=
    ⟨(transported_unit hp0 hp1 hbox.1 hc1).1,
      transported_mono hp1 hbox.2.1, (transported_unit hp0 hp1 hd0 hbox.2.2).2⟩
  have henv := merge_envelope
    (error_bounds (edgeLaw K (rootLaw T) s) s)
    (error_bounds (edgeLaw L (rootLaw U) s) s) hdT hcT hdU hcU htrans
  constructor
  · exact (merge_failure_bound _ _ s).trans henv.1
  · exact (merge_exclusion_bound _ _ s).trans henv.2

theorem tree_barrier (T : Tree A) {p d c : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hB : Barrier p d c) (hT : SmallEdges p T) :
    ∀ s, failure (rootLaw T s) s ≤ d ∧ exclusion (rootLaw T s) s ≤ c := by
  revert hT
  induction T with
  | leaf =>
      intro _ s
      have hd0 : 0 ≤ d := hB.1.trans hB.2.1
      simpa [rootLaw, failure, exclusion, expectation_pure, failureIndicator,
        exclusionIndicator, indicator] using And.intro hd0 hB.1
  | fork K L T U ihT ihU =>
      intro hT
      rcases hT with ⟨hK, hL, hT, hU⟩
      intro s
      have h := fork_envelope K L T U s hp0 hp1
        ⟨hB.1, hB.2.1, hB.2.2.1⟩ hK hL (ihT hT) (ihU hU)
      exact ⟨h.1.trans hB.2.2.2.1, h.2.trans hB.2.2.2.2⟩

theorem barrier_four {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ 1 / 16) :
    Barrier p (4 * p) (14 * p ^ 2) := by
  have hp2 := mul_nonneg hp0 (sub_nonneg.mpr hp)
  have hq : 0 ≤ 1 - 16 * p := by linarith
  refine ⟨by positivity, by nlinarith, by linarith, ?_, ?_⟩
  · apply sub_nonneg.mp
    calc
      0 ≤ p * (7 * (1 - 16 * p) ^ 4 + 240 * (1 - 16 * p) ^ 3 +
          2438 * (1 - 16 * p) ^ 2 + 5384 * (1 - 16 * p) + 123) / 4096 := by
        positivity
      _ = 4 * p - mergeFailure (transported p (4 * p)) (transported p (14 * p ^ 2))
          (transported p (4 * p)) (transported p (14 * p ^ 2)) := by
        dsimp [mergeFailure, transported]
        ring
  · apply sub_nonneg.mp
    calc
      0 ≤ p ^ 2 * (49 * (1 - 16 * p) ^ 4 + 1820 * (1 - 16 * p) ^ 3 +
          21126 * (1 - 16 * p) ^ 2 + 58588 * (1 - 16 * p) + 337) / 16384 := by
        positivity
      _ = 14 * p ^ 2 - mergeExclusion (transported p (4 * p)) (transported p (14 * p ^ 2))
          (transported p (4 * p)) (transported p (14 * p ^ 2)) := by
        dsimp [mergeExclusion, transported]
        ring

theorem uniform_errors (T : Tree A) {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ 1 / 16)
    (hT : SmallEdges p T) (s : A) :
    failure (rootLaw T s) s ≤ 4 * p ∧ exclusion (rootLaw T s) s ≤ 14 * p ^ 2 :=
  tree_barrier T hp0 (by linarith) (barrier_four hp0 hp) hT s

theorem envelope_refined {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ 1 / 16) :
    mergeFailure (transported p (4 * p)) (transported p (14 * p ^ 2))
      (transported p (4 * p)) (transported p (14 * p ^ 2)) ≤ 2 * p + 43 * p ^ 2 := by
  have hf : 0 ≤ 200 - 268 * p + 112 * p ^ 2 := by nlinarith [sq_nonneg p]
  apply sub_nonneg.mp
  calc
    0 ≤ p ^ 3 * (200 - 268 * p + 112 * p ^ 2) := by positivity
    _ = 2 * p + 43 * p ^ 2 -
        mergeFailure (transported p (4 * p)) (transported p (14 * p ^ 2))
          (transported p (4 * p)) (transported p (14 * p ^ 2)) := by
      dsimp [mergeFailure, transported]
      ring

theorem refined_failure (T : Tree A) {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ 1 / 16)
    (hT : SmallEdges p T) (s : A) :
    failure (rootLaw T s) s ≤ 2 * p + 43 * p ^ 2 := by
  cases T with
  | leaf =>
      simp only [rootLaw, failure, expectation_pure]
      simp only [failureIndicator, indicator, ne_eq, not_true_eq_false, if_false]
      positivity
  | fork K L T U =>
      rcases hT with ⟨hK, hL, hT, hU⟩
      have hB := barrier_four hp0 hp
      have h := fork_envelope K L T U s hp0 (by linarith)
        ⟨hB.1, hB.2.1, hB.2.2.1⟩ hK hL
        (fun t => uniform_errors T hp0 hp hT t) (fun t => uniform_errors U hp0 hp hU t)
      exact h.1.trans (envelope_refined hp0 hp)

theorem uniform_accuracy (T : Tree A) {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ 1 / 16)
    (hT : SmallEdges p T) (s : A) :
    1 - min (4 * p) (2 * p + 43 * p ^ 2) ≤ accuracy (rootLaw T s) s := by
  have h := le_min (uniform_errors T hp0 hp hT s).1 (refined_failure T hp0 hp hT s)
  exact (sub_le_sub_left h 1).trans (accuracy_ge_singleton _ _)

theorem arbitrary_tie_accuracy (T : Tree A) {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ 1 / 16)
    (hT : SmallEdges p T) (s : A) (R : Finset A → Law A)
    (hR : (R {s}).weight s = 1) :
    1 - min (4 * p) (2 * p + 43 * p ^ 2) ≤
      expectation (rootLaw T s) (fun S => (R S).weight s) := by
  have h := le_min (uniform_errors T hp0 hp hT s).1 (refined_failure T hp0 hp hT s)
  exact (sub_le_sub_left h 1).trans (arbitrary_tie_ge_singleton _ _ R hR)

theorem global_linear_accuracy (T : Tree A) {p : ℝ} (hp0 : 0 ≤ p)
    (hT : SmallEdges p T) (s : A) : 1 - 16 * p ≤ accuracy (rootLaw T s) s := by
  by_cases hp : p ≤ 1 / 16
  · have h := (uniform_errors T hp0 hp hT s).1
    have ha := accuracy_ge_singleton (rootLaw T s) s
    linarith
  · have ha := accuracy_nonneg (rootLaw T s) s
    linarith

theorem poissonChange_le_length {r : ℕ} (hr : 2 ≤ r) (ℓ : ℝ) :
    poissonChange r ℓ ≤ ℓ := by
  have hrR : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hr0 : (r : ℝ) ≠ 0 := by linarith
  have hr1 : (r : ℝ) - 1 ≠ 0 := by linarith
  have hb : 0 ≤ ((r : ℝ) - 1) / r := div_nonneg (by linarith) (by positivity)
  have he := Real.add_one_le_exp (-((r : ℝ) / ((r : ℝ) - 1)) * ℓ)
  have hstep : 1 - Real.exp (-((r : ℝ) / ((r : ℝ) - 1)) * ℓ) ≤
      ((r : ℝ) / ((r : ℝ) - 1)) * ℓ := by linarith
  calc
    poissonChange r ℓ ≤ (((r : ℝ) - 1) / r) * (((r : ℝ) / ((r : ℝ) - 1)) * ℓ) :=
      mul_le_mul_of_nonneg_left hstep hb
    _ = ℓ := by field_simp [hr0, hr1]

theorem poisson_small_edges (T : Tree A) {ℓplus : ℝ}
    (hr : 2 ≤ Fintype.card A) (hT : PoissonEdges ℓplus T) : SmallEdges ℓplus T := by
  revert hT
  induction T with
  | leaf => intro _; trivial
  | fork K L T U ihT ihU =>
      intro hT
      rcases hT with ⟨⟨ℓK, _, hℓK, hK⟩, ⟨ℓL, _, hℓL, hL⟩, hT, hU⟩
      refine ⟨?_, ?_, ihT hT, ihU hU⟩
      · intro s
        have heq := hK s s
        simp at heq
        rw [heq]
        have h := (poissonChange_le_length hr ℓK).trans hℓK
        linarith
      · intro s
        have heq := hL s s
        simp at heq
        rw [heq]
        have h := (poissonChange_le_length hr ℓL).trans hℓL
        linarith

theorem poisson_accuracy (T : Tree A) {ℓplus : ℝ} (hr : 2 ≤ Fintype.card A)
    (hℓ0 : 0 ≤ ℓplus) (hℓ : ℓplus ≤ 1 / 16) (hT : PoissonEdges ℓplus T) (s : A) :
    1 - min (4 * ℓplus) (2 * ℓplus + 43 * ℓplus ^ 2) ≤ accuracy (rootLaw T s) s :=
  uniform_accuracy T hℓ0 hℓ (poisson_small_edges T hr hT) s

theorem poisson_global_accuracy (T : Tree A) {ℓplus : ℝ} (hr : 2 ≤ Fintype.card A)
    (hℓ0 : 0 ≤ ℓplus) (hT : PoissonEdges ℓplus T) (s : A) :
    1 - 16 * ℓplus ≤ accuracy (rootLaw T s) s :=
  global_linear_accuracy T hℓ0 (poisson_small_edges T hr hT) s

end



open Finset

noncomputable section

variable {A : Type*} [Fintype A] [DecidableEq A]

theorem fitch_singletons_eq_iff (a b s : A) :
    fitch ({a} : Finset A) {b} = {s} ↔ a = s ∧ b = s := by
  by_cases hab : a = b
  · subst b
    simp [fitch]
  · have hint : ({a} : Finset A) ∩ {b} = ∅ := by
      exact singleton_inter_of_notMem (by simpa using hab)
    rw [fitch, if_pos hint]
    constructor
    · intro h
      have ha : a ∈ ({s} : Finset A) := by rw [← h]; simp
      have hb : b ∈ ({s} : Finset A) := by rw [← h]; simp
      exact ⟨mem_singleton.mp ha, mem_singleton.mp hb⟩
    · rintro ⟨rfl, rfl⟩
      exact False.elim (hab rfl)

theorem cherry_singleton_probability (K L : Kernel A) (s : A) :
    probability (rootLaw (.fork K L .leaf .leaf) s) (fun S => S = {s}) =
      (K s).weight s * (L s).weight s := by
  simp only [probability, rootLaw, mergeLaw, edgeLaw, expectation_bind,
    expectation_pure]
  have hid : (fun a => expectation (L s) (fun b =>
      indicator (fitch ({a} : Finset A) {b} = {s}))) =
      (fun a => if a = s then (L s).weight s else 0) := by
    funext a
    simp only [fitch_singletons_eq_iff]
    by_cases ha : a = s
    · simp [ha, expectation, indicator]
    · simp [ha, expectation, indicator]
  rw [hid]
  simp [expectation]

theorem cherry_failure (K L : Kernel A) (s : A) :
    failure (rootLaw (.fork K L .leaf .leaf) s) s =
      1 - (K s).weight s * (L s).weight s := by
  have h := cherry_singleton_probability K L s
  rw [singleton_probability] at h
  linarith

theorem cherry_quadratic (K L : Kernel A) (s : A) (p : ℝ)
    (hK : (K s).weight s = 1 - p) (hL : (L s).weight s = 1 - p) :
    failure (rootLaw (.fork K L .leaf .leaf) s) s = 2 * p - p ^ 2 := by
  rw [cherry_failure, hK, hL]
  ring

theorem coefficient_two_sharp (a ε : ℝ) (ha : a < 2) (hε : 0 < ε) :
    ∃ p : ℝ, 0 < p ∧ p < ε ∧ p ≤ 1 / 16 ∧ ∃ T : Tree Bool,
      SmallEdges p T ∧ a * p < failure (rootLaw T false) false := by
  let p : ℝ := min ((2 - a) / 2) (min (ε / 2) (1 / 32))
  have hp0 : 0 < p := lt_min (by linarith) (lt_min (by linarith) (by norm_num))
  have hp16 : p ≤ 1 / 16 :=
    ((min_le_right _ _).trans (min_le_right _ _)).trans (by norm_num)
  have hpε : p < ε :=
    ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (by linarith)
  have hp1 : p ≤ 1 := by linarith
  have hpA : p ≤ (2 - a) / 2 := min_le_left _ _
  let K := binaryChannel p hp0.le hp1
  let T : Tree Bool := .fork K K .leaf .leaf
  have hK : ChannelBound p K := by
    intro b
    simp [K, binaryChannel]
  have hT : SmallEdges p T := ⟨hK, hK, trivial, trivial⟩
  have hch : failure (rootLaw T false) false = 2 * p - p ^ 2 := by
    apply cherry_quadratic K K false p <;> simp [K, binaryChannel]
  refine ⟨p, hp0, hpε, hp16, T, hT, ?_⟩
  rw [hch]
  have hpos : 0 < 2 - a - p := by linarith
  have hmul := mul_pos hp0 hpos
  nlinarith

end


open Finset

noncomputable section

variable {A : Type*} [Fintype A] [DecidableEq A]

/-- Half weight for an excluded truth with a singleton output, full weight
for an excluded truth with any other output. This is a literal set statistic. -/
def effectiveIndicator (s : A) (S : Finset A) : ℝ :=
  if s ∈ S then 0 else if S.card = 1 then 1 / 2 else 1

def effectiveExclusion (P : Law (Finset A)) (s : A) : ℝ :=
  expectation P (effectiveIndicator s)

def effectiveTransport (p d c : ℝ) : ℝ := (1 - p) * c + p * (1 + d) / 2

theorem uniformReward_nonneg (s : A) (S : Finset A) : 0 ≤ uniformReward s S := by
  dsimp [uniformReward]
  split_ifs <;> positivity

theorem effective_indicator_bounds (s : A) (S : Finset A) :
    0 ≤ effectiveIndicator s S ∧ effectiveIndicator s S ≤ exclusionIndicator s S := by
  by_cases hm : s ∈ S <;> by_cases hc : S.card = 1 <;>
    norm_num [effectiveIndicator, exclusionIndicator, indicator, hm, hc]

/-- Under a changed parent state, half the mass can be bounded trivially and
the other half is charged to failure relative to the actual child state. -/
theorem effective_indicator_changed (s t : A) (S : Finset A) :
    effectiveIndicator s S ≤ (1 + failureIndicator t S) / 2 := by
  by_cases hS : S = {t}
  · subst S
    by_cases he : s = t <;>
      norm_num [effectiveIndicator, failureIndicator, indicator, he]
  · have hh := (effective_indicator_bounds s S).2.trans (indicator_le_one (s ∉ S))
    simpa [failureIndicator, indicator, hS] using hh

theorem effective_bounds (P : Law (Finset A)) (s : A) :
    0 ≤ effectiveExclusion P s ∧ effectiveExclusion P s ≤ failure P s ∧
      failure P s ≤ 1 := by
  have he : effectiveExclusion P s ≤ exclusion P s :=
    expectation_mono P fun S => (effective_indicator_bounds s S).2
  exact ⟨expectation_nonneg P (fun S => (effective_indicator_bounds s S).1),
    he.trans (error_bounds P s).2.1, (error_bounds P s).2.2⟩

theorem expectation_two_level_bound {B : Type*} [Fintype B] [DecidableEq B]
    (P : Law B) (a : B) (f : B → ℝ) (lo hi : ℝ)
    (ha : f a ≤ lo) (hf : ∀ b, f b ≤ hi) :
    expectation P f ≤ P.weight a * lo + (1 - P.weight a) * hi := by
  have hup : expectation P f ≤ expectation P (fun b => if b = a then lo else hi) := by
    apply expectation_mono
    intro b
    by_cases hb : b = a
    · simpa [hb] using ha
    · simpa [hb] using hf b
  have heq : expectation P (fun b => if b = a then lo else hi) =
      P.weight a * lo + (1 - P.weight a) * hi := by
    have he : (fun b => (if b = a then lo else hi : ℝ)) =
        (fun b => hi + if b = a then lo - hi else 0) := by
      funext b
      split_ifs <;> ring
    rw [he, expectation_add, expectation_const]
    simp [expectation] <;> ring
  exact hup.trans_eq heq

theorem transport_effective (K : Kernel A) (P : A → Law (Finset A)) (s : A)
    {p d c : ℝ} (hK : ChannelBound p K) (hbox : 0 ≤ c ∧ c ≤ d ∧ d ≤ 1)
    (hP : ∀ t, failure (P t) t ≤ d ∧ exclusion (P t) t ≤ c) :
    effectiveExclusion (edgeLaw K P s) s ≤ effectiveTransport p d c := by
  have hdiag : effectiveExclusion (P s) s ≤ c := by
    have h := expectation_mono (P s) fun S => (effective_indicator_bounds s S).2
    exact h.trans (hP s).2
  have hall : ∀ t, effectiveExclusion (P t) s ≤ (1 + d) / 2 := by
    intro t
    have h := expectation_mono (P t) fun S => effective_indicator_changed s t S
    have he : expectation (P t) (fun S => (1 + failureIndicator t S) / 2) =
        (1 + failure (P t) t) / 2 := by
      simp only [div_eq_mul_inv, expectation_mul_const, expectation_add,
        expectation_const, failure]
    rw [he] at h
    exact h.trans (by linarith [(hP t).1])
  have hh := expectation_two_level_bound (K s) s
    (fun t => effectiveExclusion (P t) s) c ((1 + d) / 2) hdiag hall
  have hgap : 0 ≤ (1 + d) / 2 - c := by linarith [hbox.2.1, hbox.2.2]
  have hm := mul_nonneg (sub_nonneg.mpr (hK s)) hgap
  rw [effectiveExclusion, edgeLaw, expectation_bind]
  change expectation (K s) (fun t => effectiveExclusion (P t) s) ≤ _
  dsimp [effectiveTransport]
  nlinarith

theorem effective_transport_box {p d c : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hbox : 0 ≤ c ∧ c ≤ d ∧ d ≤ 1) :
    0 ≤ effectiveTransport p d c ∧ effectiveTransport p d c ≤ transported p d ∧
      transported p d ≤ 1 := by
  have hd0 : 0 ≤ d := hbox.1.trans hbox.2.1
  have hpcom : 0 ≤ 1 - p := sub_nonneg.mpr hp1
  have hm₁ := mul_nonneg (sub_nonneg.mpr hp1) (sub_nonneg.mpr hbox.2.1)
  have hm₂ := mul_nonneg hp0 (sub_nonneg.mpr hbox.2.2)
  refine ⟨?_, ?_, (transported_unit hp0 hp1 hd0 hbox.2.2).2⟩
  · dsimp [effectiveTransport]
    have hc := hbox.1
    positivity
  · dsimp [effectiveTransport, transported]
    nlinarith

theorem singleton_uniform_risk (s : A) (T : Finset A) :
    1 - uniformReward s (fitch {s} T) ≤ effectiveIndicator s T := by
  by_cases hm : s ∈ T
  · simp [fitch_singleton_left s hm, uniformReward, effectiveIndicator, hm]
  · by_cases hc : T.card = 1
    · norm_num [fitch, singleton_inter_of_notMem hm, singleton_union,
        uniformReward, effectiveIndicator, hm, hc]
    · have h := uniformReward_nonneg s (fitch {s} T)
      simp only [effectiveIndicator, if_neg hm, if_neg hc]
      linarith

/-- A pointwise bound on actual uniformly broken ties, not on an assumed
summary recurrence. Singleton wrong outputs cost one half, not one. -/
theorem uniform_risk_indicator_bound (s : A) (S T : Finset A) :
    1 - uniformReward s (fitch S T) ≤
      mergeFailure (failureIndicator s S) (effectiveIndicator s S)
        (failureIndicator s T) (effectiveIndicator s T) := by
  by_cases hS : S = {s}
  · subst S
    simpa [mergeFailure, failureIndicator, effectiveIndicator, indicator]
      using singleton_uniform_risk s T
  · by_cases hT : T = {s}
    · subst T
      rw [fitch_comm]
      simpa [mergeFailure, failureIndicator, effectiveIndicator, indicator]
        using singleton_uniform_risk s S
    · have h := uniformReward_nonneg s (fitch S T)
      simp only [mergeFailure, failureIndicator, indicator, ne_eq, hS, hT, not_false_eq_true, ite_true]
      linarith

theorem merge_uniform_risk_bound (P Q : Law (Finset A)) (s : A) :
    1 - accuracy (mergeLaw P Q) s ≤
      mergeFailure (failure P s) (effectiveExclusion P s)
        (failure Q s) (effectiveExclusion Q s) := by
  have he : 1 - accuracy (mergeLaw P Q) s =
      expectation P (fun S => expectation Q (fun T => 1 - uniformReward s (fitch S T))) := by
    rw [accuracy, mergeLaw, expectation_bind]
    simp_rw [expectation_bind, expectation_pure, expectation_sub, expectation_const]
  rw [he]
  calc
    expectation P (fun S => expectation Q (fun T => 1 - uniformReward s (fitch S T))) ≤
        expectation P (fun S => expectation Q (fun T =>
          mergeFailure (failureIndicator s S) (effectiveIndicator s S)
            (failureIndicator s T) (effectiveIndicator s T))) := by
      apply expectation_mono
      intro S
      exact expectation_mono Q fun T => uniform_risk_indicator_bound s S T
    _ = mergeFailure (failure P s) (effectiveExclusion P s)
        (failure Q s) (effectiveExclusion Q s) := by
      simp only [mergeFailure, expectation_add, expectation_sub, expectation_const_mul,
        expectation_mul_const, expectation_const, failure, effectiveExclusion]

theorem ordinary_envelope_refined {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ 1 / 16) :
    mergeFailure (transported p (4 * p)) (effectiveTransport p (4 * p) (14 * p ^ 2))
      (transported p (4 * p)) (effectiveTransport p (4 * p) (14 * p ^ 2)) ≤
        p + 52 * p ^ 2 := by
  have hf : 0 ≤ 224 - 284 * p + 112 * p ^ 2 := by nlinarith [sq_nonneg p]
  apply sub_nonneg.mp
  calc
    0 ≤ p ^ 3 * (224 - 284 * p + 112 * p ^ 2) := by positivity
    _ = p + 52 * p ^ 2 -
        mergeFailure (transported p (4 * p)) (effectiveTransport p (4 * p) (14 * p ^ 2))
          (transported p (4 * p)) (effectiveTransport p (4 * p) (14 * p ^ 2)) := by
      dsimp [mergeFailure, transported, effectiveTransport]
      ring

/-- Uniformly broken Fitch ties have error at most p+52p², independently of
the alphabet, tree height, shape, or the state-dependent edge channels. -/
theorem ordinary_accuracy_refined (T : Tree A) {p : ℝ}
    (hp0 : 0 ≤ p) (hp : p ≤ 1 / 16) (hT : SmallEdges p T) (s : A) :
    1 - p - 52 * p ^ 2 ≤ accuracy (rootLaw T s) s := by
  cases T with
  | leaf =>
      have h : 1 - p - 52 * p ^ 2 ≤ (1 : ℝ) := by nlinarith [sq_nonneg p]
      simpa [rootLaw, accuracy, expectation_pure, uniformReward] using h
  | fork K L T U =>
      rcases hT with ⟨hK,hL,hT,hU⟩
      have hB := barrier_four hp0 hp
      have hbox : 0 ≤ 14 * p ^ 2 ∧ 14 * p ^ 2 ≤ 4 * p ∧ 4 * p ≤ 1 :=
        ⟨hB.1,hB.2.1,hB.2.2.1⟩
      have ht := fun t => uniform_errors T hp0 hp hT t
      have hu := fun t => uniform_errors U hp0 hp hU t
      have hdT := transport_error K (rootLaw T) s hK hbox.2.2 (fun t => (ht t).1)
      have hdU := transport_error L (rootLaw U) s hL hbox.2.2 (fun t => (hu t).1)
      have heT := transport_effective K (rootLaw T) s hK hbox ht
      have heU := transport_effective L (rootLaw U) s hL hbox hu
      have henv := merge_envelope
        (effective_bounds (edgeLaw K (rootLaw T) s) s)
        (effective_bounds (edgeLaw L (rootLaw U) s) s)
        hdT heT hdU heU (effective_transport_box hp0 (by linarith) hbox)
      have h := (merge_uniform_risk_bound (edgeLaw K (rootLaw T) s)
        (edgeLaw L (rootLaw U) s) s).trans henv.1
      have hb := ordinary_envelope_refined hp0 hp
      change 1 - p - 52 * p ^ 2 ≤ accuracy
        (mergeLaw (edgeLaw K (rootLaw T) s) (edgeLaw L (rootLaw U) s)) s
      linarith

theorem ordinary_accuracy_combined (T : Tree A) {p : ℝ}
    (hp0 : 0 ≤ p) (hp : p ≤ 1 / 16) (hT : SmallEdges p T) (s : A) :
    1 - min (4 * p) (p + 52 * p ^ 2) ≤ accuracy (rootLaw T s) s := by
  have h₁ := (uniform_errors T hp0 hp hT s).1
  have h₂ := accuracy_ge_singleton (rootLaw T s) s
  have h₃ := ordinary_accuracy_refined T hp0 hp hT s
  have h := le_min (show 1 - accuracy (rootLaw T s) s ≤ 4 * p by linarith)
    (show 1 - accuracy (rootLaw T s) s ≤ p + 52 * p ^ 2 by linarith)
  linarith

theorem poisson_ordinary_accuracy (T : Tree A) {ℓplus : ℝ}
    (hr : 2 ≤ Fintype.card A) (hℓ0 : 0 ≤ ℓplus) (hℓ : ℓplus ≤ 1 / 16)
    (hT : PoissonEdges ℓplus T) (s : A) :
    1 - min (4 * ℓplus) (ℓplus + 52 * ℓplus ^ 2) ≤ accuracy (rootLaw T s) s :=
  ordinary_accuracy_combined T hℓ0 hℓ (poisson_small_edges T hr hT) s

theorem singleton_pair_uniform_reward (a b s : A) :
    uniformReward s (fitch ({a} : Finset A) {b}) =
      (indicator (a = s) + indicator (b = s)) / 2 := by
  by_cases hab : a = b
  · subst b
    by_cases ha : a = s <;> simp_all [fitch, uniformReward, indicator] <;> norm_num <;> aesop
  · have hint : ({a} : Finset A) ∩ {b} = ∅ :=
      singleton_inter_of_notMem (by simpa using hab)
    rw [fitch, if_pos hint]
    by_cases ha : a = s <;> by_cases hb : b = s <;>
      simp_all [uniformReward, indicator] <;> norm_num <;> aesop

/-- Exact ordinary accuracy on a cherry, for arbitrary child channels. -/
theorem cherry_ordinary_accuracy (K L : Kernel A) (s : A) :
    accuracy (rootLaw (.fork K L .leaf .leaf) s) s =
      ((K s).weight s + (L s).weight s) / 2 := by
  simp only [accuracy, rootLaw, mergeLaw, edgeLaw, expectation_bind,
    expectation_pure]
  simp_rw [singleton_pair_uniform_reward]
  simp only [div_eq_mul_inv, expectation_mul_const, expectation_add, expectation_const]
  simp [expectation, indicator] <;> ring

/-- The leading coefficient one in ordinary accuracy cannot be reduced. -/
theorem cherry_ordinary_exact (K L : Kernel A) (s : A) (p : ℝ)
    (hK : (K s).weight s = 1 - p) (hL : (L s).weight s = 1 - p) :
    accuracy (rootLaw (.fork K L .leaf .leaf) s) s = 1 - p := by
  rw [cherry_ordinary_accuracy,hK,hL]
  ring

/-- Arbitrarily small binary edge probabilities rule out every smaller
uniform leading coefficient for the actual ordinary reconstruction error. -/
theorem coefficient_one_sharp (a ε : ℝ) (ha : a < 1) (hε : 0 < ε) :
    ∃ p : ℝ, 0 < p ∧ p < ε ∧ p ≤ 1 / 16 ∧ ∃ T : Tree Bool,
      SmallEdges p T ∧ a * p < 1 - accuracy (rootLaw T false) false := by
  let p : ℝ := min (ε / 2) (1 / 32)
  have hp0 : 0 < p := lt_min (by linarith) (by norm_num)
  have hp16 : p ≤ 1 / 16 := (min_le_right _ _).trans (by norm_num)
  have hpε : p < ε := (min_le_left _ _).trans_lt (by linarith)
  have hp1 : p ≤ 1 := by linarith
  let K := binaryChannel p hp0.le hp1
  let T : Tree Bool := .fork K K .leaf .leaf
  have hK : ChannelBound p K := by
    intro b
    simp [K,binaryChannel]
  have hT : SmallEdges p T := ⟨hK,hK,trivial,trivial⟩
  have hch : accuracy (rootLaw T false) false = 1 - p := by
    apply cherry_ordinary_exact K K false p <;> simp [K,binaryChannel]
  refine ⟨p,hp0,hpε,hp16,T,hT,?_⟩
  rw [hch]
  have h := mul_pos hp0 (sub_pos.mpr ha)
  nlinarith

end


open Finset

noncomputable section

variable {A : Type*} [Fintype A] [DecidableEq A]

-- TARGET paper_transport_failure
theorem paper_transport_failure (K : Kernel A) (P : A → Law (Finset A)) (s : A)
    {p d : ℝ} (hK : ChannelBound p K) (hd : d ≤ 1)
    (hP : ∀ t, failure (P t) t ≤ d) :
    failure (edgeLaw K P s) s ≤ transported p d := by
  exact transport_error K P s hK hd hP
-- END TARGET

-- TARGET paper_transport_exclusion
theorem paper_transport_exclusion (K : Kernel A) (P : A → Law (Finset A)) (s : A)
    {p c : ℝ} (hK : ChannelBound p K) (hc : c ≤ 1)
    (hP : ∀ t, exclusion (P t) t ≤ c) :
    exclusion (edgeLaw K P s) s ≤ transported p c := by
  exact transport_exclusion K P s hK hc hP
-- END TARGET

-- TARGET paper_merge_bounds
theorem paper_merge_bounds (P Q : Law (Finset A)) (s : A) :
    failure (mergeLaw P Q) s ≤
      mergeFailure (failure P s) (exclusion P s) (failure Q s) (exclusion Q s) ∧
    exclusion (mergeLaw P Q) s ≤
      mergeExclusion (failure P s) (exclusion P s) (failure Q s) (exclusion Q s) := by
  exact ⟨merge_failure_bound P Q s, merge_exclusion_bound P Q s⟩
-- END TARGET

-- TARGET paper_merge_monotone
theorem paper_merge_monotone {d₁ c₁ d₂ c₂ d c : ℝ}
    (h₁ : 0 ≤ c₁ ∧ c₁ ≤ d₁ ∧ d₁ ≤ 1) (h₂ : 0 ≤ c₂ ∧ c₂ ≤ d₂ ∧ d₂ ≤ 1)
    (hd₁ : d₁ ≤ d) (hc₁ : c₁ ≤ c) (hd₂ : d₂ ≤ d) (hc₂ : c₂ ≤ c)
    (h : 0 ≤ c ∧ c ≤ d ∧ d ≤ 1) :
    mergeFailure d₁ c₁ d₂ c₂ ≤ mergeFailure d c d c ∧
    mergeExclusion d₁ c₁ d₂ c₂ ≤ mergeExclusion d c d c := by
  exact merge_envelope h₁ h₂ hd₁ hc₁ hd₂ hc₂ h
-- END TARGET

-- TARGET paper_barrier
theorem paper_barrier (T : Tree A) {p d c : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hB : Barrier p d c) (hT : SmallEdges p T) :
    ∀ s, failure (rootLaw T s) s ≤ d ∧ exclusion (rootLaw T s) s ≤ c := by
  exact tree_barrier T hp0 hp1 hB hT
-- END TARGET

-- TARGET paper_numeric_certificate
theorem paper_numeric_certificate {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ 1 / 16) :
    Barrier p (4 * p) (14 * p ^ 2) ∧
    mergeFailure (transported p (4 * p)) (transported p (14 * p ^ 2))
      (transported p (4 * p)) (transported p (14 * p ^ 2)) ≤ 2 * p + 43 * p ^ 2 := by
  exact ⟨barrier_four hp0 hp, envelope_refined hp0 hp⟩
-- END TARGET

-- TARGET paper_uniform_errors
theorem paper_uniform_errors (T : Tree A) {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ 1 / 16)
    (hT : SmallEdges p T) (s : A) :
    failure (rootLaw T s) s ≤ 4 * p ∧ exclusion (rootLaw T s) s ≤ 14 * p ^ 2 := by
  exact uniform_errors T hp0 hp hT s
-- END TARGET

-- TARGET paper_refined_failure
theorem paper_refined_failure (T : Tree A) {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ 1 / 16)
    (hT : SmallEdges p T) (s : A) :
    failure (rootLaw T s) s ≤ 2 * p + 43 * p ^ 2 := by
  exact refined_failure T hp0 hp hT s
-- END TARGET

-- TARGET paper_uniform_accuracy
theorem paper_uniform_accuracy (T : Tree A) {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ 1 / 16)
    (hT : SmallEdges p T) (s : A) :
    1 - min (4 * p) (2 * p + 43 * p ^ 2) ≤ accuracy (rootLaw T s) s := by
  exact uniform_accuracy T hp0 hp hT s
-- END TARGET

-- TARGET paper_arbitrary_tie_accuracy
theorem paper_arbitrary_tie_accuracy (T : Tree A) {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ 1 / 16)
    (hT : SmallEdges p T) (s : A) (R : Finset A → Law A)
    (hR : (R {s}).weight s = 1) :
    1 - min (4 * p) (2 * p + 43 * p ^ 2) ≤
      expectation (rootLaw T s) (fun S => (R S).weight s) := by
  exact arbitrary_tie_accuracy T hp0 hp hT s R hR
-- END TARGET

-- TARGET paper_poisson_edge
theorem paper_poisson_edge {r : ℕ} (hr : 2 ≤ r) (ℓ : ℝ) :
    poissonChange r ℓ ≤ ℓ := by
  exact poissonChange_le_length hr ℓ
-- END TARGET

-- TARGET paper_poisson_accuracy
theorem paper_poisson_accuracy (T : Tree A) {ℓplus : ℝ} (hr : 2 ≤ Fintype.card A)
    (hℓ0 : 0 ≤ ℓplus) (hℓ : ℓplus ≤ 1 / 16) (hT : PoissonEdges ℓplus T) (s : A) :
    1 - min (4 * ℓplus) (2 * ℓplus + 43 * ℓplus ^ 2) ≤ accuracy (rootLaw T s) s := by
  exact poisson_accuracy T hr hℓ0 hℓ hT s
-- END TARGET

-- TARGET paper_poisson_global_accuracy
theorem paper_poisson_global_accuracy (T : Tree A) {ℓplus : ℝ} (hr : 2 ≤ Fintype.card A)
    (hℓ0 : 0 ≤ ℓplus) (hT : PoissonEdges ℓplus T) (s : A) :
    1 - 16 * ℓplus ≤ accuracy (rootLaw T s) s := by
  exact poisson_global_accuracy T hr hℓ0 hT s
-- END TARGET

-- TARGET paper_cherry_failure
theorem paper_cherry_failure (K L : Kernel A) (s : A) (p : ℝ)
    (hK : (K s).weight s = 1 - p) (hL : (L s).weight s = 1 - p) :
    failure (rootLaw (.fork K L .leaf .leaf) s) s = 2 * p - p ^ 2 := by
  exact cherry_quadratic K L s p hK hL
-- END TARGET

-- TARGET paper_optimal_linear
theorem paper_optimal_linear (a ε : ℝ) (ha : a < 2) (hε : 0 < ε) :
    ∃ p : ℝ, 0 < p ∧ p < ε ∧ p ≤ 1 / 16 ∧ ∃ T : Tree Bool,
      SmallEdges p T ∧ a * p < failure (rootLaw T false) false := by
  exact coefficient_two_sharp a ε ha hε
-- END TARGET

-- TARGET paper_unambiguous_accuracy
theorem paper_unambiguous_accuracy (T : Tree A) {p : ℝ}
    (hp0 : 0 ≤ p) (hp : p ≤ 1 / 16) (hT : SmallEdges p T) (s : A) :
    1 - min (4 * p) (2 * p + 43 * p ^ 2) ≤
      probability (rootLaw T s) (fun S => S = {s}) := by
  rw [singleton_probability]
  exact sub_le_sub_left
    (le_min (uniform_errors T hp0 hp hT s).1 (refined_failure T hp0 hp hT s)) 1
-- END TARGET

-- TARGET paper_ordinary_refined
theorem paper_ordinary_refined (T : Tree A) {p : ℝ}
    (hp0 : 0 ≤ p) (hp : p ≤ 1 / 16) (hT : SmallEdges p T) (s : A) :
    1 - p - 52 * p ^ 2 ≤ accuracy (rootLaw T s) s := by
  exact ordinary_accuracy_refined T hp0 hp hT s
-- END TARGET

-- TARGET paper_ordinary_combined
theorem paper_ordinary_combined (T : Tree A) {p : ℝ}
    (hp0 : 0 ≤ p) (hp : p ≤ 1 / 16) (hT : SmallEdges p T) (s : A) :
    1 - min (4 * p) (p + 52 * p ^ 2) ≤ accuracy (rootLaw T s) s := by
  exact ordinary_accuracy_combined T hp0 hp hT s
-- END TARGET

-- TARGET paper_poisson_ordinary
theorem paper_poisson_ordinary (T : Tree A) {ℓplus : ℝ}
    (hr : 2 ≤ Fintype.card A) (hℓ0 : 0 ≤ ℓplus) (hℓ : ℓplus ≤ 1 / 16)
    (hT : PoissonEdges ℓplus T) (s : A) :
    1 - min (4 * ℓplus) (ℓplus + 52 * ℓplus ^ 2) ≤ accuracy (rootLaw T s) s := by
  exact poisson_ordinary_accuracy T hr hℓ0 hℓ hT s
-- END TARGET

-- TARGET paper_cherry_ordinary
theorem paper_cherry_ordinary (K L : Kernel A) (s : A) (p : ℝ)
    (hK : (K s).weight s = 1 - p) (hL : (L s).weight s = 1 - p) :
    accuracy (rootLaw (.fork K L .leaf .leaf) s) s = 1 - p := by
  exact cherry_ordinary_exact K L s p hK hL
-- END TARGET

-- TARGET paper_optimal_ordinary
theorem paper_optimal_ordinary (a ε : ℝ) (ha : a < 1) (hε : 0 < ε) :
    ∃ p : ℝ, 0 < p ∧ p < ε ∧ p ≤ 1 / 16 ∧ ∃ T : Tree Bool,
      SmallEdges p T ∧ a * p < 1 - accuracy (rootLaw T false) false := by
  exact coefficient_one_sharp a ε ha hε
-- END TARGET

end


end ShortEdgeChallenge
