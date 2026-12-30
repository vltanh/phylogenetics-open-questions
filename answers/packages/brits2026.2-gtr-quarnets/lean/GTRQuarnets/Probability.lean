module

public import GTRQuarnets.Kernel
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace GTRQuarnets

variable {X : Type} [Fintype X] {d : ℕ}
  {pi : X → ℝ} {phi : Mode d → X → ℝ}

theorem star_expansion (pi : X → ℝ) (phi : Mode d → X → ℝ) (U V W : X → X → ℝ)
    (i j k : Mode d) :
    moments3 phi (starLaw pi U V W) i j k =
      ∑ x, pi x * act U (phi i) x * act V (phi j) x * act W (phi k) x := by
  simp only [moments3, starLaw, act, Finset.sum_mul, Finset.mul_sum]
  conv_lhs =>
    enter [2,a,2,b]
    rw [Finset.sum_comm]
  conv_lhs =>
    enter [2,a]
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  conv_rhs =>
    enter [2,c]
    rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro c _
  ring

theorem star_spectrum (h : stationaryBasis pi phi) (a b c : Arm d) :
    moments3 phi (starLaw pi (kernel pi phi a.val) (kernel pi phi b.val)
      (kernel pi phi c.val)) = scaleThree a b c (productMoment pi phi) := by
  funext i j k
  simp only [star_expansion, act_mode h, scaleThree, productMoment, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  ring

theorem mix3_linear (w : ℝ) (P Q : Law3 X) (phi : Mode d → X → ℝ) (i j k : Mode d) :
    moments3 phi (mix3 w P Q) i j k =
      w * moments3 phi P i j k + (1 - w) * moments3 phi Q i j k := by
  simp only [moments3, mix3, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro c _
  ring

theorem triangle_spectrum (h : stationaryBasis pi phi) (a b c u v w : Arm d)
    (hu : u.strict) {t : ℝ} (lo : 0 < t) (hi : t < 1) :
    moments3 phi (triangleLaw pi phi a b c u v w t) =
      (Triangle.ofChannels u v w hu t lo hi).observed (productMoment pi phi) a b c := by
  funext i j k
  simp only [triangleLaw, mix3_linear, star_spectrum h]
  simp only [scaleThree, Arm.comp,
    Triangle.ofChannels, Triangle.observed]
  ring

theorem trinet_test (hd : 2 ≤ d) (h : stationaryBasis pi phi) (a b c u v w : Arm d)
    (hu : u.strict) {t : ℝ} (lo : 0 < t) (hi : t < 1) :
    StarTest (productMoment pi phi) (moments3 phi (starLaw pi (kernel pi phi a.val)
      (kernel pi phi b.val) (kernel pi phi c.val))) ∧
    ¬ StarTest (productMoment pi phi) (moments3 phi (triangleLaw pi phi a b c u v w t)) := by
  rw [star_spectrum h, triangle_spectrum h _ _ _ _ _ _ hu lo hi]
  exact ⟨star_passes h a b c, Triangle.fails hd h _ a b c⟩

end GTRQuarnets
