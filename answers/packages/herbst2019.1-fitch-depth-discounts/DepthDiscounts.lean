import Weighted
import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Tactic

namespace DepthDiscounts
open Fitch.Safety
open Fitch
open scoped ENNReal

/-- At offset d, the two child edges receive weight w (d+1). -/
noncomputable def depthCost {α : Type} [DecidableEq α] (w : ℕ → ℝ) : History α → ℕ → ℝ
  | .leaf _, _ => 0
  | .fork a l r, d =>
    w (d+1) * (change a (color l) + change a (color r)) +
      depthCost w l (d+1) + depthCost w r (d+1)

private theorem change_nonneg {α : Type} [DecidableEq α] (a b : α) : 0 ≤ change a b := by
  unfold change
  split <;> norm_num

theorem dominates_geometric {α : Type} [DecidableEq α] {w : ℕ → ℝ} {c g : ℝ}
    (dom : ∀ j, 1 ≤ j → c * g^j ≤ w j) (t : History α) (d : ℕ) :
    c*g^d * budget g t ≤ depthCost w t d := by
  induction t generalizing d with
  | leaf a => simp [budget, depthCost]
  | fork a l r il ir =>
    have step := mul_le_mul_of_nonneg_right (dom (d+1) (by omega))
      (add_nonneg (change_nonneg a (color l)) (change_nonneg a (color r)))
    have left := il (d+1)
    have right := ir (d+1)
    simp only [pow_succ] at step left right
    simp only [budget, depthCost]
    linarith only [step,left,right]

/-- Two binary histories with all changes on the same terminal level. -/
def witnesses : ℕ → History Bool × History Bool
  | 0 => (.fork false (.leaf false) (.leaf true), .fork false (.leaf true) (.leaf true))
  | n+1 =>
    let u := witnesses n
    (.fork false (.leaf false) u.2, .fork false u.1 u.2)

theorem root_false (n : ℕ) :
    color (witnesses n).1 = false ∧ color (witnesses n).2 = false := by
  cases n <;> exact ⟨rfl,rfl⟩

theorem witness_messages (n : ℕ) :
    rootSet (witnesses n).1 = {false,true} ∧ rootSet (witnesses n).2 = {true} := by
  induction n with
  | zero => decide
  | succ n ih =>
    simp only [witnesses,rootSet,ih.1,ih.2]
    decide

theorem witness_costs (w : ℕ → ℝ) (n d : ℕ) :
    depthCost w (witnesses n).1 d = (Nat.fib (n+2) : ℝ)*w (d+n+1) ∧
    depthCost w (witnesses n).2 d = (Nat.fib (n+3) : ℝ)*w (d+n+1) := by
  induction n generalizing d with
  | zero => norm_num [witnesses,depthCost,color,change,Nat.fib_add_two]; ring
  | succ n ih =>
    obtain ⟨u,v⟩ := ih (d+1)
    have levels : d+1+n+1 = d+(n+1)+1 := by omega
    rw [levels] at u v
    simp only [witnesses,depthCost,(root_false n).1,(root_false n).2,u,v]
    simp only [color,change,if_true,add_zero,zero_add,mul_zero]
    constructor
    · trivial
    · rw [Nat.fib_add_two (n:=n+2),Nat.cast_add]
      ring

theorem fibonacci_bound (d : ℕ) : (Nat.fib (d+1) : ℝ)*golden^d ≤ 1 := by
  obtain ⟨g0,g1,eq⟩ := golden_properties
  have hg : golden^2+golden=1 := by nlinarith
  induction d using Nat.twoStepInduction with
  | zero => norm_num
  | one => simpa [Nat.fib_add_two] using g1.le
  | more n a b =>
    have ha := mul_le_mul_of_nonneg_right a (sq_nonneg golden)
    have hb := mul_le_mul_of_nonneg_right b g0.le
    rw [show n+2+1=(n+1)+2 by omega,Nat.fib_add_two,Nat.cast_add]
    simp only [pow_succ] at *
    linarith only [ha,hb,hg]

theorem protect {α : Type} [DecidableEq α] {w : ℕ → ℝ} {c : ℝ} (hc : 0<c)
    (dom : ∀ j, 1 ≤ j → c * golden^j ≤ w j) (t : History α)
    (small : depthCost w t 0 < c * golden) : rootSet t = {color t} := by
  obtain ⟨g0,g1,eq⟩ := golden_properties
  apply unique_of_budget_lt g0.le g1.le eq.ge t
  have bound := dominates_geometric dom t 0
  simp only [pow_zero,mul_one] at bound
  exact (mul_lt_mul_left hc).mp (bound.trans_lt small)

/-- A positive uniform radius exists exactly when the edge costs dominate
a positive constant multiple of the critical geometric discount at every level. -/
theorem positive_radius_iff (w : ℕ → ℝ) (nonneg : ∀ j, 0 ≤ w j) :
    (∃ b : ℝ, 0 < b ∧ ∀ t : History Bool, depthCost w t 0 < b → rootSet t = {color t}) ↔
    ∃ c : ℝ, 0 < c ∧ ∀ j, 1 ≤ j → c * golden^j ≤ w j := by
  constructor
  · rintro ⟨b,hb,safe⟩
    refine ⟨b,hb,?_⟩
    intro j hj
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j≠0)
    have low : b ≤ depthCost w (witnesses n).1 0 := by
      by_contra! h
      have h' := safe _ h
      rw [(witness_messages n).1,(root_false n).1] at h'
      exact (by decide : ({false,true} : Finset Bool) ≠ {false}) h'
    rw [(witness_costs w n 0).1] at low
    simp only [zero_add] at low
    have non := pow_nonneg golden_properties.1.le (n+1)
    have bnd := fibonacci_bound (n+1)
    calc
      b*golden^(n+1) ≤ ((Nat.fib (n+2) : ℝ)*w (n+1))*golden^(n+1) :=
        mul_le_mul_of_nonneg_right low non
      _ = ((Nat.fib (n+2) : ℝ)*golden^(n+1))*w (n+1) := by ring
      _ ≤ w (n+1) := by simpa using mul_le_mul_of_nonneg_right bnd (nonneg (n+1))
  · rintro ⟨c,hc,dom⟩
    exact ⟨c*golden, mul_pos hc golden_properties.1, fun t => protect hc dom t⟩


theorem exclusion_dominates {α : Type} [DecidableEq α] {w : ℕ → ℝ} {c : ℝ}
    (hc : 0 ≤ c) (dom : ∀ j, 1 ≤ j → c * golden^j ≤ w j)
    (t : History α) (ex : color t ∉ rootSet t) : c ≤ depthCost w t 0 := by
  obtain ⟨g0,g1,eq⟩ := golden_properties
  have e := exclusion_cost g0.le g1.le eq.ge t ex
  rw [eq] at e
  have bound := dominates_geometric dom t 0
  simpa only [pow_zero,mul_one] using
    (calc
      c*1 ≤ c * budget golden t := mul_le_mul_of_nonneg_left e hc
      _ ≤ depthCost w t 0 := by simpa using bound)

theorem fib_exclusion_bound (d : ℕ) : (Nat.fib (d+2) : ℝ)*golden^d ≤ 2 := by
  have prev := fibonacci_bound d
  have le := Nat.fib_le_fib_succ (n:=d)
  have coef : (Nat.fib (d+2) : ℝ) ≤ 2*(Nat.fib (d+1) : ℝ) := by
    rw [Nat.fib_add_two,Nat.cast_add]
    exact_mod_cast (show Nat.fib d + Nat.fib (d+1) ≤ 2*Nat.fib (d+1) by omega)
  have := mul_le_mul_of_nonneg_right coef (pow_nonneg golden_properties.1.le d)
  linarith only [this,prev]

theorem positive_membership_iff (w : ℕ → ℝ) (nonneg : ∀ j, 0 ≤ w j) :
    (∃ b : ℝ, 0 < b ∧ ∀ t : History Bool, depthCost w t 0 < b → color t ∈ rootSet t) ↔
    ∃ c : ℝ, 0 < c ∧ ∀ j, 1 ≤ j → c * golden^j ≤ w j := by
  constructor
  · rintro ⟨b,hb,safe⟩
    refine ⟨b/2,by linarith,?_⟩
    intro j hj
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j≠0)
    have low : b ≤ depthCost w (witnesses n).2 0 := by
      by_contra! h
      have m := safe _ h
      rw [(witness_messages n).2,(root_false n).2] at m
      simp at m
    rw [(witness_costs w n 0).2] at low
    simp only [zero_add] at low
    have le := mul_le_mul_of_nonneg_right low (pow_nonneg golden_properties.1.le (n+1))
    have up := mul_le_mul_of_nonneg_right (fib_exclusion_bound (n+1)) (nonneg (n+1))
    change (Nat.fib (n+3) : ℝ) * golden^(n+1) * w (n+1) ≤ 2*w (n+1) at up
    change b/2*golden^(n+1) ≤ w (n+1)
    have both : b*golden^(n+1) ≤ 2*w (n+1) := le.trans (by
      rw [mul_right_comm (Nat.fib (n+3) : ℝ)]
      exact up)
    linarith only [both]
  · rintro ⟨c,hc,dom⟩
    refine ⟨c,hc,?_⟩
    intro t small
    exact Classical.byContradiction (fun miss => (not_le.mpr small) (exclusion_dominates hc.le dom t miss))

/-- A complete tree with one cost per generation. Shorter trees may be completed
by monochromatic descendants, leaving their cost and root message unchanged. -/
def full : List NNReal → Weighted.Shape
  | [] => .leaf
  | w::ws => .fork w w (full ws) (full ws)

/-- Minimum loss-of-uniqueness and exclusion costs on a bounded horizon. -/
noncomputable def thresholds : List NNReal → ℝ≥0∞ × ℝ≥0∞
  | [] => (⊤,⊤)
  | w::ws =>
    let old := thresholds ws
    let e := min (w : ℝ≥0∞) old.2
    (e, e + min (w : ℝ≥0∞) old.1)

private theorem clip_bounds {a e w : ℝ≥0∞} (ae : a ≤ e) (upper : e ≤ a+a) :
    min w a ≤ min w e ∧ min w e ≤ min w a + min w a := by
  refine ⟨min_le_min_left _ ae, ?_⟩
  by_cases hw : w ≤ a
  · rw [min_eq_left hw]
    exact (min_le_left _ _).trans (by simp)
  · rw [min_eq_right (le_of_not_ge hw)]
    exact (min_le_right _ _).trans upper

theorem threshold_order (ws : List NNReal) :
    (thresholds ws).1 ≤ (thresholds ws).2 ∧
    (thresholds ws).2 ≤ (thresholds ws).1 + (thresholds ws).1 := by
  induction ws with
  | nil => simp [thresholds]
  | cons w ws ih =>
    have cl := (clip_bounds (w:=(w : ℝ≥0∞)) ih.1 ih.2).1
    simp only [thresholds]
    exact ⟨le_self_add, add_le_add_left cl _⟩

theorem full_radii (ws : List NNReal) : Weighted.radii (full ws) = thresholds ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    have bound := (clip_bounds (w:=(w : ℝ≥0∞)) (threshold_order ws).1 (threshold_order ws).2).2
    simp only [full,Weighted.radii,ih,thresholds,min_self,min_eq_left bound]
    rw [add_comm (min (w : ℝ≥0∞) (thresholds ws).1),min_self]

end DepthDiscounts
