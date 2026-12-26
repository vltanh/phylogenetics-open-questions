import BlockIndel.Packets

namespace BlockIndel

open Set Filter
open scoped Topology

variable {S : Type*} [DecidableEq S] {G : EventGenerator S}

theorem probability_le_one (P : Transition G) {t : ℝ} (ht : 0 ≤ t) (x y : S) :
    P.p t x y ≤ 1 :=
  le_hasSum (P.row_sum t ht x) y (fun z _ => P.nonneg t ht x z)

theorem probability_abs_le_one (P : Transition G) {t : ℝ} (ht : 0 ≤ t) (x y : S) :
    |P.p t x y| ≤ 1 := by
  rw [abs_of_nonneg (P.nonneg t ht x y)]
  exact probability_le_one P ht x y

theorem abs_evolve_le_variation (P : Transition G) (v : Packet S) {t : ℝ}
    (ht : 0 ≤ t) (y : S) : |evolve P v t y| ≤ variation v :=
  abs_evaluate_le v _ (fun x _ => probability_abs_le_one P ht x.1 y)

theorem evolve_initial (P : Transition G) (v : Packet S) (y : S) :
    evolve P v 0 y = coefficient v y := by
  unfold evolve coefficient
  exact evaluate_congr v (fun x _ => P.initial x.1 y)

theorem evaluate_hasDerivAt (v : Packet S) (f f' : S → ℝ → ℝ) (t : ℝ)
    (hf : ∀ x ∈ v, HasDerivAt (f x.1) (f' x.1 t) t) :
    HasDerivAt (fun u => evaluate v (fun x => f x u))
      (evaluate v (fun x => f' x t)) t := by
  induction v with
  | nil => simpa using hasDerivAt_const t (0 : ℝ)
  | cons x v ih =>
    simp only [evaluate_cons]
    exact
      ((hf x (by simp)).const_mul x.2).add
        (ih (fun z hz => hf z (by simp [hz])))

theorem evolve_hasDerivAt (P : Transition G) (v : Packet S) {t : ℝ}
    (ht : 0 < t) (y : S) :
    HasDerivAt (fun u => evolve P v u y) (evolve P (step G.row v) t y) t := by
  unfold evolve
  rw [evaluate_step]
  exact evaluate_hasDerivAt v (fun x u => P.p u x y)
    (fun x u => evaluate (G.row x) (fun z => P.p u z y)) t
    (fun x _ => P.backward t ht x.1 y)

theorem evolve_continuous_zero (P : Transition G) (v : Packet S) (y : S) :
    ContinuousWithinAt (fun t => evolve P v t y) (Ici 0) 0 := by
  induction v with
  | nil => simp only [evolve, evaluate_nil]; exact continuousWithinAt_const
  | cons x v ih =>
    simp only [evolve, evaluate_cons] at ih ⊢
    exact
      ((P.continuous_zero x.1 y).const_mul x.2).add ih

theorem evolve_contDiffOn (P : Transition G) (v : Packet S) (y : S) (n : ℕ) :
    ContDiffOn ℝ n (fun t => evolve P v t y) (Ioi 0) := by
  induction n generalizing v with
  | zero =>
    apply contDiffOn_zero.mpr
    intro t ht
    exact (evolve_hasDerivAt P v ht y).continuousAt.continuousWithinAt
  | succ n ih =>
    rw [Nat.cast_succ,
      contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
    refine ⟨fun t ht => (evolve_hasDerivAt P v ht y).differentiableAt.differentiableWithinAt,
      ?_, ?_⟩
    · intro h
      simp at h
    · exact (ih (step G.row v)).congr
        (fun t ht => (evolve_hasDerivAt P v ht y).deriv)

theorem evolve_iteratedDeriv (P : Transition G) (v : Packet S) (y : S) (k : ℕ)
    {t : ℝ} (ht : 0 < t) :
    iteratedDeriv k (fun u => evolve P v u y) t = evolve P (powers G.row v k) t y := by
  induction k generalizing t with
  | zero => simp [powers]
  | succ k ih =>
    rw [iteratedDeriv_succ]
    have heq : (fun u => iteratedDeriv k (fun w => evolve P v w y) u)
        =ᶠ[𝓝 t] (fun u => evolve P (powers G.row v k) u y) := by
      filter_upwards [isOpen_Ioi.mem_nhds (show t ∈ Ioi (0 : ℝ) from ht)] with u hu
      exact ih hu
    rw [heq.deriv_eq]
    simpa [powers] using (evolve_hasDerivAt P (powers G.row v k) ht y).deriv

theorem evolve_derivative_bound (P : Transition G) {C : ℝ} {M B : ℕ}
    (hG : Growth G C B) (v : Packet S) (hv : BoundedBy G.height M v)
    (y : S) (k : ℕ) {t : ℝ} (ht : 0 < t) :
    |iteratedDeriv k (fun u => evolve P v u y) t| ≤
      variation v * derivativeScale C M B ^ k * (k.factorial : ℝ) := by
  rw [evolve_iteratedDeriv P v y k ht]
  exact (abs_evolve_le_variation P _ ht.le y).trans
    (powers_variation_factorial hG v hv k)

theorem transition_product_summable (P : Transition G) {t s : ℝ}
    (ht : 0 ≤ t) (hs : 0 ≤ s) (x y : S) :
    Summable (fun z => P.p t x z * P.p s z y) := by
  apply (P.row_sum t ht x).summable.of_norm_bounded
  intro z
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (P.nonneg t ht x z),
    abs_of_nonneg (P.nonneg s hs z y)]
  exact mul_le_of_le_one_right (P.nonneg t ht x z) (probability_le_one P hs z y)

theorem packet_transition_summable (P : Transition G) (v : Packet S) {t s : ℝ}
    (ht : 0 ≤ t) (hs : 0 ≤ s) (y : S) :
    Summable (fun z => evolve P v t z * P.p s z y) := by
  induction v with
  | nil => simpa [evolve] using (summable_zero : Summable (fun _ : S => (0 : ℝ)))
  | cons x v ih =>
    have h := ((transition_product_summable P ht hs x.1 y).mul_left x.2).add ih
    convert h using 1
    ext z
    simp [evolve]
    ring

theorem evolve_chapman (P : Transition G) (v : Packet S) {t s : ℝ}
    (ht : 0 ≤ t) (hs : 0 ≤ s) (y : S) :
    evolve P v (t + s) y = ∑' z, evolve P v t z * P.p s z y := by
  induction v with
  | nil => simp [evolve]
  | cons x v ih =>
    simp only [evolve, evaluate_cons] at ih ⊢
    rw [P.chapman t s ht hs x.1 y, ih]
    calc
      x.2 * (∑' z, P.p t x.1 z * P.p s z y) +
          ∑' z, evaluate v (fun w => P.p t w z) * P.p s z y
        = (∑' z, x.2 * (P.p t x.1 z * P.p s z y)) +
          ∑' z, evaluate v (fun w => P.p t w z) * P.p s z y := by rw [tsum_mul_left]
      _ = ∑' z, (x.2 * (P.p t x.1 z * P.p s z y) +
          evaluate v (fun w => P.p t w z) * P.p s z y) :=
        (Summable.tsum_add ((transition_product_summable P ht hs x.1 y).mul_left x.2)
          (packet_transition_summable P v ht hs y)).symm
      _ = _ := by apply tsum_congr; intro z; ring

theorem evolve_zero_future (P : Transition G) (v : Packet S) {T : ℝ} (hT : 0 ≤ T)
    (hzero : ∀ y, evolve P v T y = 0) {t : ℝ} (ht : T ≤ t) (y : S) :
    evolve P v t y = 0 := by
  rw [show t = T + (t - T) by ring, evolve_chapman P v hT (sub_nonneg.mpr ht) y]
  simp only [hzero, zero_mul, tsum_zero]

end BlockIndel
