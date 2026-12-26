module
public import Polymorphism.Jensen
@[expose] public noncomputable section
namespace Polymorphism
open Finset Filter Topology

variable {B : ℕ}

lemma stepForward (r : Rates) (b : ℝ) (x y : State B) (h : tick y < tick x) :
    stepP r 0 b x y = 0 := by
  have ne : x ≠ y := fun e => h.ne (congrArg tick e.symm)
  simp only [stepP,Matrix.add_apply,Matrix.one_apply,ne,↓reduceIte,Matrix.smul_apply,
    smul_eq_mul,generator,zero_add]
  suffices eventRate r 0 x y = 0 by rw [this,mul_zero]
  rcases x with ⟨A,n⟩|x
  · have no : y ≠ birthTarget 0 A n := by
      intro eq
      subst y
      unfold birthTarget at h
      split at h <;> simp [tick,killed] at h; omega
    have death (a : Label B) : y ≠ .inl (A.erase a,n) := by
      rintro rfl
      exact h.false
    simp only [eventRate,no,death,and_false,↓reduceIte,sum_const_zero,ite_self,add_zero]
  rfl

lemma cleanForward (r : Rates) (t : ℝ) (x y : State B) (h : tick y < tick x) :
    cleanTransition r 0 t x y = 0 := by
  let b := exitBound r B
  have zero : ∀ n (w : State B), tick y < tick w → (stepP r 0 b ^ n) w y = 0 := by
    intro n
    induction n with
    | zero =>
      intro w hw
      have ne : w ≠ y := fun e => hw.ne (congrArg tick e.symm)
      simp [ne]
    | succ n ih =>
      intro w hw
      rw [pow_succ',Matrix.mul_apply]
      apply sum_eq_zero
      intro z _
      by_cases hz : tick y < tick z
      · rw [ih z hz,mul_zero]
      rw [stepForward r _ w z (by omega),zero_mul]
  unfold cleanTransition transition
  rw [← tsum_zero (β := ℕ) (α := ℝ)]
  apply tsum_congr
  intro n
  exact mul_eq_zero_of_right _ (zero n x h)

lemma diffSingle {I : Type} [Fintype I] (P : Matrix I I ℝ) (x y : I) (f g : I → ℝ)
    (pos : ∀ z, 0 ≤ P x z * (g z - f z)) :
    P x y * (g y - f y) ≤ avg P g x - avg P f x := by
  have h := single_le_sum (f := fun z => P x z * (g z - f z)) (fun z _ => pos z) (mem_univ y)
  simpa only [avg,mul_sub,sum_sub_distrib] using h

lemma gain (r : Rates) (kind : Similarity) {t : ℝ} (ht : 0 ≤ t)
    (x : State B) (a b : ℕ) (le : a ≤ b) (z : State B) :
    cleanTransition r 0 t x z ^ 2 * (masked kind b z z - masked kind a z z) ≤
      twin r t 0 0 (masked kind b) x - twin r t 0 0 (masked kind a) x := by
  let P : Matrix (State B) (State B) ℝ := cleanTransition r 0 t
  have hp : ∀ i j, 0 ≤ P i j := fun _ _ => Matrix.nonneg_of_mem_rowStochastic (cleanOK r 0 ht)
  have le' := fun (i j : State B) => (maskMono kind a b le i j).2.1
  have inner := diffSingle P x z (masked kind a z) (masked kind b z) (fun j =>
    mul_nonneg (hp x j) (sub_nonneg.mpr (le' z j)))
  rw [sq,mul_assoc]
  exact (mul_le_mul_of_nonneg_left inner (hp x z)).trans
    (diffSingle P x z (fun i => avg P (masked kind a i) x) (fun i => avg P (masked kind b i) x)
      (fun i => mul_nonneg (hp x i) (sub_nonneg.mpr (avg_mono hp (le' i) x))))

lemma nonloss (r : Rates) (kind : Similarity) {t u : ℝ} (ht : 0 ≤ t) (hu : 0 ≤ u)
    (x y : State B) :
    0 ≤ cleanTransition r 0 t x y *
      (sharedPay r kind u y - twin r u 0 0 (masked kind (tick x)) y) := by
  by_cases lt : tick y < tick x
  · rw [cleanForward r t x y lt, zero_mul]
  have pos : ∀ i j : State B, 0 ≤ cleanTransition r 0 u i j :=
    fun _ _ => Matrix.nonneg_of_mem_rowStochastic (cleanOK r 0 hu)
  apply mul_nonneg (Matrix.nonneg_of_mem_rowStochastic (cleanOK r 0 ht))
  exact sub_nonneg.mpr (avg_mono pos (fun a => avg_mono pos
    (fun b => (maskMono kind _ _ (le_of_not_gt lt) a b).2.1) y) y)

lemma splitGain (r : Rates) (kind : Similarity) {t u : ℝ} (ht : 0 ≤ t) (hu : 0 ≤ u)
    (x y : State B) :
    cleanTransition r 0 t x y * (sharedPay r kind u y - twin r u 0 0 (masked kind (tick x)) y) ≤
      avg (cleanTransition r 0 t) (sharedPay r kind u) x - sharedPay r kind (t+u) x :=
  (diffSingle _ _ y _ _ (nonloss r kind ht hu x)).trans
    (sub_le_sub_left (waitSplit r kind (tick x) ht u x) _)

lemma pathGain (r : Rates) (kind : Similarity) {h u v : ℝ} (hu : 0 ≤ u)
    (uv : u ≤ v) (vh : v ≤ h) (x y : State B) :
    cleanTransition r 0 u (root B) x * (cleanTransition r 0 (v-u) x y *
      (sharedPay r kind (h-v) y - twin r (h-v) 0 0 (masked kind (tick x)) y)) ≤
    pathScore r kind B h v - pathScore r kind B h u := by
  have ht := sub_nonneg.mpr uv
  have hw := sub_nonneg.mpr vh
  have comp : cleanTransition (budget := B) r 0 v =
      cleanTransition r 0 u * cleanTransition r 0 (v-u) := by
    rw [← cleanComp,show u+(v-u) = v by ring]
  unfold pathScore
  rw [comp,avg_comp,show h-u = v-u+(h-v) by ring]
  have non (a : State B) := Matrix.nonneg_of_mem_rowStochastic
    (i := root B) (j := a) (cleanOK r 0 hu)
  apply le_trans (mul_le_mul_of_nonneg_left (splitGain r kind ht hw x y) (non x))
  exact diffSingle _ _ _ _ _ (fun z =>
    mul_nonneg (non z) ((nonloss r kind ht hw z z).trans (splitGain r kind ht hw z z)))

end Polymorphism
