module
public import StarVariance.ScoreDefs

set_option maxHeartbeats 1000000

@[expose] public section
namespace StarVariance

lemma last_avg (m : ℕ) (f : Reward) (a : Counts) :
    singleWalk uniform f (m+1) a = singleWalk uniform (smooth f) m a := by
  induction m generalizing a with
  | zero =>
    simp [singleWalk, smooth, uniform, Fin.sum_univ_succ]
    ring
  | succ m ih =>
    conv_lhs => rw [singleWalk]
    conv_rhs => rw [singleWalk]
    simp_rw [ih]

lemma last_couple (m : ℕ) (r : ℚ) (f : Reward) (a b : Counts) :
    pairWalk (correlationJoint r) (fun x y => f x * f y) (m+1) a b =
      pairWalk (correlationJoint r) (fun x y => smooth f x * smooth f y) m a b +
      r/2 * pairWalk (correlationJoint r) (fun x y => tilt f x * tilt f y) m a b := by
  induction m generalizing a b with
  | zero =>
    simp [pairWalk, smooth, tilt, correlationJoint, Fin.sum_univ_succ]
    ring
  | succ m ih =>
    conv_lhs => rw [pairWalk]
    conv_rhs => rw [pairWalk,pairWalk]
    simp_rw [ih,mul_add,Finset.sum_add_distrib,Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring

theorem rank_one_step (m : ℕ) (r : ℚ) (f : Reward) :
    couple (m+1) r f = couple m r (smooth f) + r/2 * couple m r (tilt f) :=
  last_couple m r f _ _

lemma avg_step (m : ℕ) (f : Reward) : avg (m+1) f = avg m (smooth f) :=
  last_avg m f _

lemma avg_linear (m : ℕ) (f g : Reward) (u v : ℚ) :
    avg m (fun x => u * f x + v * g x) = u * avg m f + v * avg m g := by
  suffices ∀ a : Counts,
      singleWalk uniform (fun x => u * f x + v * g x) m a =
      u * singleWalk uniform f m a + v * singleWalk uniform g m a from this _
  induction m with
  | zero => intro; rfl
  | succ m ih =>
    intro a
    simp only [singleWalk,ih,Fin.sum_univ_succ]
    ring

lemma avg_mono (m : ℕ) {f g : Reward}
    (h : ∀ a, (∑ i, a i) = m → f a ≤ g a) : avg m f ≤ avg m g := by
  suffices ∀ n : ℕ, ∀ a : Counts, (∑ i, a i) + n = m →
      singleWalk uniform f n a ≤ singleWalk uniform g n a by
    exact this m zeroCounts (by simp [zeroCounts])
  intro n
  induction n with
  | zero => exact fun a ha => h a ha
  | succ n ih =>
    intro a ha
    rw [singleWalk,singleWalk]
    refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (ih _ ?_) (by norm_num [uniform])
    fin_cases i <;> simp [inc,Fin.sum_univ_succ] at ha ⊢ <;> omega

lemma avg_eq (m : ℕ) {f g : Reward}
    (h : ∀ a, (∑ i, a i) = m → f a = g a) : avg m f = avg m g :=
  le_antisymm (avg_mono m fun x e => (h x e).le) (avg_mono m fun x e => (h x e).ge)

lemma avg_mul (m : ℕ) (u : ℚ) (f : Reward) :
    avg m (fun x => u*f x) = u * avg m f := by
  simpa using avg_linear m f f u 0

theorem score_step (m : ℕ) (f : Reward) :
    degreeOne (m+1) f = degreeOne m (smooth f) + avg m (tilt f) ∧
    degreeTwo (m+1) f = degreeTwo m (smooth f) + 2 * degreeOne m (tilt f) := by
  constructor
  · unfold degreeOne
    rw [avg_step,← one_mul (avg m (fun x => score m x * smooth f x)),← one_mul (avg m (tilt f)),← avg_linear]
    apply avg_eq
    intro x _
    simp [smooth,tilt,score,inc]
    ring
  · unfold degreeOne degreeTwo
    rw [avg_step,← one_mul (avg m (fun x => kernelTwo m x * smooth f x)),← avg_linear]
    apply avg_eq
    intro x _
    simp [smooth, tilt, kernelTwo, score,inc]
    ring

end StarVariance
