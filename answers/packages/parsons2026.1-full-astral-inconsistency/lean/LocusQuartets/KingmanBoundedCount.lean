module

public import LocusQuartets.KingmanBoundedPoisson

set_option autoImplicit false

@[expose] public noncomputable section

namespace LocusQuartets.Kingman.Bounded

open scoped NNReal

variable {f g : Test} (N : Capacity) (t : ℝ≥0)

def evolve (f : Test) (n : ℕ) : ℝ := average N t fun k => (tick N)^[k] f n

def untouched (m : ℕ) (f : Test) (n : ℕ) : ℝ := average N t fun k => (avoid N m)^[k] f n

theorem evolve_prob (hf : Probability f) : Probability (evolve N t f) :=
  fun n => average_unit N t fun k => ticks_bounds N k hf n

theorem untouched_prob (m : ℕ) (hf : Probability f) : Probability (untouched N t m f) :=
  fun n => average_unit N t fun k => avoids_bounds N m k hf n

theorem evolve_mono (hf : Probability f) (hg : Probability g) (h : f ≤ g) :
    evolve N t f ≤ evolve N t g := by
  have hm : Monotone (tick N) := fun _ _ hp => tick_mono N hp
  exact fun n => average_le N t (fun k => ticks_bounds N k hf n) (fun k => ticks_bounds N k hg n)
    (fun k => hm.iterate k h n)

theorem evolve_antitone (hf : Probability f) (ha : Antitone f) :
    Antitone (evolve N t f) :=
  fun _ _ h => average_le N t (fun k => ticks_bounds N k hf _) (fun k => ticks_bounds N k hf _)
    (fun k => ticks_antitone N k ha h)

theorem evolve_const (c : ℝ) : evolve N t (fun _ => c) = fun _ => c := by
  have hx (k : ℕ) : (tick N)^[k] (fun _ => c) = fun _ => c := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply',ih]
      funext n
      unfold tick
      ring
  funext n
  simp only [evolve,hx,average_const]

theorem untouched_const (c : ℝ) :
    untouched N t 2 (fun _ => c) = fun _ => Real.exp (-(t:ℝ)) * c := by
  have hx (k : ℕ) : (avoid N 2)^[k] (fun _ => c) = fun _ => (1-active N 2)^k * c := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply',ih]
      funext n
      unfold avoid
      rw [pow_succ]
      ring
  funext n
  simp only [untouched,hx,average,← mul_assoc,tsum_mul_right]
  have he := average_avoid_power N t 2 N.property
  rw [average, Nat.choose_self,Nat.cast_one,one_mul] at he
  rw [he]

/-- Suppressing the focal pair makes the remaining count larger in
stochastic order. In particular conditioning on coalescence by a deadline
cannot increase the probability that the pair survives untouched. -/
theorem untouched_compare (hf : Probability f) (hg : Probability g)
    (ha : Antitone f) {c : ℝ} (hc : 0 ≤ c) (hle : ∀ n, g n ≤ c * f n) (n : ℕ) :
    untouched N t 2 g n ≤ (Real.exp (-(t:ℝ))*c) * evolve N t f n := by
  let r := fun k => (1-active N 2)^k
  let v := fun k => (tick N)^[k] f n
  have hr : Probability r := avoid_power_unit N 2
  have hv : Probability v := fun k => ticks_bounds N k hf n
  have h₀ := average_sum N t (f := fun k => (avoid N 2)^[k] g n)
    (fun k => avoids_bounds N 2 k hg n)
  have h₁ := (average_sum N t (prob_prod hv hr)).mul_left c
  have h₂ := hasSum_le (hf := h₀) (hg := h₁) (fun k => by
    unfold v r
    linarith [mul_le_mul_of_nonneg_left (avoids_compare N 2 k ha hc hle n) (weight_nonneg N t k)])
  have h₃ : Antitone r := fun _ _ h => pow_le_pow_of_le_one
    (sub_nonneg.mpr (active_unit N 2).2) (sub_le_self _ (active_unit N 2).1) h
  have h₄ := average_opposite N t hv hr (ticks_increasing N ha n) h₃
  have he : average N t r = Real.exp (-(t:ℝ)) := by
    simpa only [Nat.choose_self,Nat.cast_one,one_mul] using average_avoid_power N t 2 N.property
  apply h₂.trans
  apply (mul_le_mul_of_nonneg_left h₄ hc).trans
  rw [he]
  unfold v evolve
  exact le_of_eq (by ring)

theorem evolve_pos (hf : Probability f) (hp : ∀ n, 0 < f n) (n : ℕ) :
    0 < evolve N t f n := by
  apply average_pos N t (fun k => ticks_bounds N k hf n) 0
  · simp [weight,Real.exp_pos]
  · exact hp n

/-- A positive final branch has a positive chance of coalescing every
lineage, including all neutral lineages. -/
theorem completion_pos (ht : 0 < t) (hf : Probability f) (hp : 0 < f 1) (n : ℕ) :
    0 < evolve N t f (n+1) := by
  apply average_pos N t (fun k => ticks_bounds N k hf (n+1)) n
  · have hN : 0 < (N.val.choose 2 : ℝ) := by exact_mod_cast Nat.choose_pos N.property
    unfold weight load
    positivity
  · induction n with
    | zero => exact hp
    | succ n ih =>
      rw [Function.iterate_succ_apply', tick, Nat.add_sub_cancel]
      exact add_pos_of_pos_of_nonneg (mul_pos (active_pos N (by omega)) ih)
        (mul_nonneg (sub_nonneg.mpr (active_unit N _).2) (ticks_bounds N n hf _).1)

end LocusQuartets.Kingman.Bounded
