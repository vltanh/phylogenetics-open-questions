module

public import RootBlob.ProcessNetwork

@[expose] public section

noncomputable section

namespace RootBlob.Process

variable {E : Type*} [Fintype E]

variable {t : E → ℝ} {M : E → Weights E} {w : Weights E} [DecidableEq E]

omit [DecidableEq E] in
theorem push_sub (M : E → Weights E) (g d : Weights E) :
    push (g - d) M = push g M - push d M := by
  funext i
  simp [push, sub_mul, Finset.sum_sub_distrib]

omit [DecidableEq E] in
theorem push_sum (M : E → Weights E) (p : Weights E) (f : E → Weights E) :
    push (fun j => ∑ i, p i * f i j) M = fun j => ∑ i, p i * push (f i) M j := by
  funext j
  simp only [push, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm

theorem push_switch (z : E) (p w : Weights E) (hp : IsProbability p) :
    push w (redirect z p) = fun j => ∑ i, p i * push w (redirect z (point i)) j := by
  funext j
  simp only [push, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases h : a = z
  · simp [redirect, h, point, mul_comm]
  · simp only [redirect, ite_eq_right h]
    rw [← Finset.sum_mul, hp.2, one_mul]

theorem signal_nonneg (ht : ∀ a, 0 ≤ t a) (M : E → Weights E) (l : List E) (w : Weights E) :
    0 ≤ signal t M l w := by
  induction l generalizing w with
  | nil => exact le_rfl
  | cons z l ih =>
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr (Real.one_le_exp_iff.mpr (ht z))) (sq_nonneg _)) (ih _)

theorem signal_zero (ht : ∀ a, 0 ≤ t a) (M : E → Weights E) (z : E) (l : List E) (w : Weights E) :
    signal t M (z :: l) w = 0 ↔
      (t z = 0 ∨ w z = 0) ∧ signal t M l (push w (redirect z (M z))) = 0 := by
  rw [signal, add_eq_zero_iff_of_nonneg
      (mul_nonneg (sub_nonneg.mpr (Real.one_le_exp_iff.mpr (ht z))) (sq_nonneg _))
      (signal_nonneg ht M l _), mul_eq_zero, sub_eq_zero, Real.exp_eq_one_iff, sq_eq_zero_iff]

theorem signal_sum (ht : ∀ a, 0 ≤ t a) (M : E → Weights E) (l : List E) (p : Weights E)
    (f : E → Weights E) (h : ∀ i, p i ≠ 0 → signal t M l (f i) = 0) :
    signal t M l (fun j => ∑ i, p i * f i j) = 0 := by
  induction l generalizing f with
  | nil => rfl
  | cons z l ih =>
    rw [signal_zero ht, push_sum]
    constructor
    · by_cases hz : t z = 0
      · exact Or.inl hz
      refine Or.inr (Finset.sum_eq_zero fun i _ => ?_)
      by_cases hi : p i = 0
      · rw [hi, zero_mul]
      · rw [((signal_zero ht _ _ _ _).mp (h i hi)).1.resolve_left hz, mul_zero]
    · exact ih _ fun i hi => ((signal_zero ht _ _ _ _).mp (h i hi)).2

theorem signal_congr (l : List E) {M' : E → Weights E} (h : ∀ a ∈ l, M a = M' a)
    (w : Weights E) : signal t M l w = signal t M' l w := by
  induction l generalizing w with
  | nil => rfl
  | cons z l ih =>
    rw [signal, signal, h z (List.mem_cons_self ..),
      ih (fun a ha => h a (List.mem_cons_of_mem _ ha))]

omit [Fintype E] in
theorem point_sub_zero (a b z : E) :
    (point a - point b) z = 0 ↔ (a = z ↔ b = z) := by
  by_cases ha : a = z <;> by_cases hb : b = z <;> simp [ha, hb, point, Ne.symm]

theorem switch_signal (ht : ∀ a, 0 ≤ t a) (σ : E → E) (l : List E) (a b : E) :
    signal t (fun i => point (σ i)) l (point a - point b) = 0 ↔ sameVisits t σ l a b := by
  induction l generalizing a b with
  | nil => simp [signal, sameVisits]
  | cons z l ih =>
    rw [signal_zero ht, point_sub_zero, push_sub, push_point, push_point, sameVisits]
    unfold redirect
    split_ifs <;> rw [ih]

theorem signal_vertex (ht : ∀ a, 0 ≤ t a) (hp : ∀ a, IsProbability (M a)) (A : E → E → Prop)
    (ha : ∀ a, ∃ b, A a b) (hs : ∀ a b, M a b ≠ 0 → A a b) (l : List E) (hl : l.Nodup)
    (h : ∀ σ : E → E, (∀ z, A z (σ z)) → signal t (fun i => point (σ i)) l w = 0) :
    signal t M l w = 0 := by
  induction l generalizing w with
  | nil => rfl
  | cons z l ih =>
    rw [signal_zero ht, push_switch z _ _ (hp z)]
    constructor
    · choose σ hσ using ha
      exact ((signal_zero ht _ _ _ _).mp (h σ hσ)).1
    · refine signal_sum ht M l (M z) _ fun i hi => ih hl.of_cons ?_
      intro σ hσ
      let τ := fun j => if j = z then i else σ j
      have hτ : ∀ j, A j (τ j) := by
        intro j
        unfold τ
        split
        · subst j
          exact hs z i hi
        · exact hσ j
      have hz := ((signal_zero ht _ _ _ _).mp (h τ hτ)).2
      rw [show τ z = i by simp [τ]] at hz
      rw [← signal_congr l (M := fun j => point (τ j)) (M' := fun j => point (σ j))
        (fun j hj => by simp [τ, show j ≠ z from fun h' => hl.notMem (h' ▸ hj)])]
      exact hz

theorem continuous_signal (t : E → ℝ) (l : List E) (f : (E → Weights E) → Weights E)
    (hf : Continuous f) : Continuous fun M => signal t M l (f M) := by
  induction l generalizing f with
  | nil => exact continuous_const
  | cons z l ih =>
    simp only [signal]
    refine (continuous_const.mul (((continuous_apply z).comp hf).pow _)).add (ih _ ?_)
    refine continuous_pi fun j => ?_
    unfold push
    refine continuous_finsetSum _ fun i _ => ((continuous_apply i).comp hf).mul ?_
    by_cases hi : i = z
    · simp only [redirect, hi, ↓reduceIte]
      exact (continuous_apply j).comp (continuous_apply z)
    · simp only [redirect, hi, ↓reduceIte]
      exact continuous_const

namespace Network

open MeasureTheory
variable {Ω : Type*} [MeasurableSpace Ω] (N : Network E Ω)

theorem walk_signal (ω : Ω) (l : List E) (g d : Weights E) :
    signal N.length (N.row ω) l (g - d) = (N.walk ω l).contrast g d := by
  induction l generalizing g d with
  | nil => rfl
  | cons z l ih =>
    rw [signal, push_sub, ih, walk, Plan.contrast, Plan.contrast, Pi.sub_apply, sub_sq_comm]

variable (μ : Measure Ω) [IsProbabilityMeasure μ]

/-- `thm:switch` With all switchings in the support, equality is a deterministic path test. -/
theorem switching_criterion (A : E → E → Prop) (hs : N.Supports μ A) (u v : E) :
    N.matching μ u v = 1 / 3 ↔ ∀ σ : E → E, (∀ z, A z (σ z)) →
      sameVisits N.length σ N.order u v := by
  rw [N.matching_criterion μ]
  have hx (ω : Ω) : (N.walk ω N.order).Balanced (point u) (point v) ↔
      signal N.length (N.row ω) N.order (point u - point v) = 0 := by
    rw [N.walk_signal, Plan.contrast_eq_zero]
  constructor
  · intro h σ hσ
    rw [← switch_signal N.nonneg]
    let U : Set (E → Weights E) := {M | signal N.length M N.order (point u - point v) ≠ 0}
    have hU : IsOpen U := isOpen_ne_fun
      (continuous_signal N.length N.order (fun _ => point u - point v) continuous_const) continuous_const
    by_contra hn
    exact hs.2.2 σ hσ U hU hn (ae_iff.mp (h.mono fun ω hω => (hx ω).mp hω))
  · intro h
    refine Filter.Eventually.of_forall fun ω => (hx ω).mpr ?_
    apply signal_vertex N.nonneg (N.prob ω) A hs.1 (hs.2.1 ω) N.order N.distinct
    intro σ hσ
    exact (switch_signal N.nonneg σ N.order u v).mpr (h σ hσ)

end Network

end RootBlob.Process
