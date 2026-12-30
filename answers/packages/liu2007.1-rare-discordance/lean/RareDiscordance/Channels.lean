module

public import RareDiscordance.Triples

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped BigOperators
open MeasureTheory

namespace RareDiscordance

variable {X K : Type*} [Fintype X] [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {Y : Type*} [Fintype Y]

/-- `prop:mechanism` Nonnegative mechanism weights pool to an affected law. -/
theorem pooled_laws (r : Y → K) (H : Y → X → K)
    (hr : ∀ j, 0 ≤ r j) (hh : ∀ j, ProbabilityVector (H j))
    (he : 0 < ∑ j, r j) (p : X → K) :
    ∃ h, ProbabilityVector h ∧ ∀ x, (1 - ∑ j, r j) * p x + ∑ j, r j * H j x =
      blend (∑ j, r j) p h x := by
  let w := fun x => (∑ j, r j * H j x) / ∑ j, r j
  refine ⟨w, ⟨fun x => div_nonneg (Finset.sum_nonneg fun j _ =>
    mul_nonneg (hr j) ((hh j).1 x)) he.le, ?_⟩, fun x => ?_⟩
  · unfold w
    rw [← Finset.sum_div, Finset.sum_comm]
    simp only [← Finset.mul_sum, fun j => (hh j).2, mul_one, div_self he.ne']
  · rw [blend, show w x = (∑ j, r j * H j x) / ∑ j, r j from rfl, mul_div_cancel₀ _ he.ne']

omit [Fintype X] [LinearOrder K] [IsStrictOrderedRing K] in
/-- `prop:mechanism` Coincident laws lose their allocation information. -/
theorem mechanism_alias (p h : X → K) (a b : K) :
    blend (a+b) p h = fun x => (1 - (a + b)) * p x + a * h x + b * h x := by
  funext x
  unfold blend
  ring

/-- `prop:channel` A stochastic observation kernel sends laws to laws. -/
theorem channel_mass (M : X → Y → K) (p : X → K)
    (hm : ∀ x, ProbabilityVector (M x)) (hp : ProbabilityVector p) :
    ProbabilityVector (channel M p) := by
  refine ⟨fun y => Finset.sum_nonneg fun x _ =>
    mul_nonneg (hp.1 x) ((hm x).1 y), ?_⟩
  unfold channel
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, fun x => (hm x).2, mul_one, hp.2]

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- `prop:channel` Conditional score calibration transfers the mean. -/
theorem channel_mean (M : X → Y → K) (r : X → K) (f : Y → K) (g : X → K)
    (h : ∀ x, meanScore (M x) f = g x) :
    meanScore (channel M r) f = meanScore r g := by
  simp only [channel, meanScore, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun x _ => by
    rw [← h, meanScore, Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => mul_assoc _ _ _

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- `prop:channel` An inverse indicator score recovers the latent event mass. -/
theorem channel_event (M : X → Y → K) (r : X → K) (f : Y → K)
    (A : Finset X) [DecidableEq X]
    (h : ∀ x, meanScore (M x) f = if x ∈ A then 1 else 0) :
    meanScore (channel M r) f = mass r A := by
  rw [channel_mean M r f _ h]
  simp only [meanScore, mass, mul_ite, mul_one, mul_zero, ← Finset.sum_filter]
  simp

/-- `prop:channel` The robust event gap survives score inversion. -/
theorem inverse_gap (M : X → Y → K) (r s p q : X → K) (f : Y → K) [DecidableEq X]
    (e : K) (hp : ProbabilityVector p) (hq : ProbabilityVector q) (he : 0 ≤ e)
    (hr : Compatible e p r) (hs : Compatible e q s)
    (h : ∀ x, meanScore (M x) f = if x ∈ positiveSide p q then 1 else 0) :
    (1 - e) * distance p q - e ≤
      meanScore (channel M r) f - meanScore (channel M s) f := by
  rw [channel_event _ r _ _ h, channel_event _ s _ _ h]
  exact robust_gap _ _ _ _ _ hp hq he hr hs

omit [Fintype Y] in
/-- `prop:channel` An injective channel preserves the overlap criterion. -/
theorem observable_overlap (M : X → Y → K) (p q : X → K) (e : K)
    (hp : ProbabilityVector p) (hq : ProbabilityVector q) (he : 0 ≤ e ∧ e ≤ 1)
    (injective : Function.Injective (channel M)) :
    (∃ r s, ProbabilityVector r ∧ ProbabilityVector s ∧
      Compatible e p r ∧ Compatible e q s ∧ channel M r = channel M s) ↔
      (1 - e) * distance p q ≤ e := by
  rw [← intersection _ _ _ hp hq he]
  constructor
  · rintro ⟨r,s,hr,_,hpr,hqs,heq⟩
    exact ⟨r, hr, hpr, injective heq ▸ hqs⟩
  · rintro ⟨r,hr,hpr,hqr⟩
    exact ⟨r,r,hr,hr,hpr,hqr,rfl⟩

/-- `thm:recovery` The clean triple advantage yields a robust marginal gap. -/
theorem triple_margin (p r : X → K) (f : X → Fin 3) (i j : Fin 3) (hne : i ≠ j)
    (x u e B : K) (hu : x ≤ u ∧ u ≤ 1) (he : 0 ≤ e ∧ e ≤ B) (hB : B ≤ 1)
    (ep : marginal f p = triple i x) (hr : Compatible e p r) :
    (1 - B) * (1 - u) - B ≤ marginal f r i - marginal f r j := by
  obtain ⟨h, hh, rfl⟩ := hr
  have blend_marg (t) : marginal f (blend e p h) t =
      (1 - e) * marginal f p t + e * marginal f h t := by
    unfold marginal blend
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => by split <;> simp
  have hb (t : Fin 3) : 0 ≤ marginal f h t ∧ marginal f h t ≤ 1 := by
    have hg := vector_mass hh (Finset.univ.filter fun a => f a = t)
    simpa only [mass, Finset.sum_filter, marginal] using hg
  rw [blend_marg, blend_marg, ep, triple, triple, ite_eq_left rfl, ite_eq_right hne.symm]
  have hl := mul_le_mul_of_nonneg_left
    (sub_le_sub le_rfl hu.1 : 1 - u ≤ 1 - x) (sub_nonneg.mpr hB)
  have hx' := hu.1.trans hu.2
  linarith [mul_nonneg he.1 (hb i).1, mul_le_of_le_one_right he.1 (hb j).2,
    mul_nonneg (sub_nonneg.mpr he.2) (sub_nonneg.mpr hx'), he.2]

end RareDiscordance
