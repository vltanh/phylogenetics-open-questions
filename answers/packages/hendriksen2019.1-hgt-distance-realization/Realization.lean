import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Exact real arithmetic for the tree interpolation and transfer laws.
A branch is seen from the placement point. Join combines branches at that
point, and stem adds common path length. The boundary consists of its tips.
-/
namespace HGT
noncomputable section
open Finset

inductive Branch where
  | tip (length : ℝ) (positive : 0 < length)
  | stem (length : ℝ) (nonneg : 0 ≤ length) (child : Branch)
  | join (left right : Branch)

namespace Branch

def Tip : Branch → Type
  | .tip .. => Unit
  | .stem _ _ c => c.Tip
  | .join a b => Sum a.Tip b.Tip

instance finiteTips (t : Branch) : Fintype t.Tip := by
  induction t with
  | tip => exact inferInstanceAs (Fintype Unit)
  | stem _ _ _ ih => exact ih
  | join a b ha hb => exact inferInstanceAs (Fintype (Sum a.Tip b.Tip))

def resistance : Branch → ℝ
  | .tip d _ => d
  | .stem d _ c => d + c.resistance
  | .join a b => a.resistance * b.resistance / (a.resistance + b.resistance)

theorem resistance_pos (t : Branch) : 0 < t.resistance := by
  induction t with
  | tip _ h => exact h
  | stem _ h _ ih => exact add_pos_of_nonneg_of_pos h ih
  | join a b ha hb => exact div_pos (mul_pos ha hb) (add_pos ha hb)

/-- Fraction of the flow sent left at a fork. -/
def share (a b : Branch) : ℝ := b.resistance / (a.resistance + b.resistance)

theorem share_pos (a b : Branch) : 0 < share a b :=
  div_pos b.resistance_pos (add_pos a.resistance_pos b.resistance_pos)

theorem shares (a b : Branch) : share a b + share b a = 1 := by
  unfold share
  rw [add_comm b.resistance a.resistance, ← add_div, add_comm b.resistance a.resistance]
  exact div_self (ne_of_gt (add_pos a.resistance_pos b.resistance_pos))

def mass : (t : Branch) → t.Tip → ℝ
  | .tip .., _ => 1
  | .stem _ _ c, i => c.mass i
  | .join a b, .inl i => share a b * a.mass i
  | .join a b, .inr i => share b a * b.mass i

theorem mass_pos (t : Branch) (i : t.Tip) : 0 < t.mass i := by
  induction t with
  | tip => exact zero_lt_one
  | stem _ _ _ ih => exact ih i
  | join a b ha hb =>
    cases i with
    | inl i => exact mul_pos (share_pos a b) (ha i)
    | inr i => exact mul_pos (share_pos b a) (hb i)

def avg (t : Branch) (f : t.Tip → ℝ) : ℝ := ∑ i, t.mass i * f i

theorem avg_join (a b : Branch) (f : (.join a b : Branch).Tip → ℝ) :
    (.join a b : Branch).avg f =
      share a b * a.avg (fun i => f (.inl i)) + share b a * b.avg (fun i => f (.inr i)) := by
  unfold avg
  change (∑ i : Sum a.Tip b.Tip, _) = _
  rw [Fintype.sum_sum_type, Finset.mul_sum, Finset.mul_sum]
  simp only [mass, mul_assoc]

theorem avg_const (t : Branch) (c : ℝ) : t.avg (fun _ => c) = c := by
  induction t with
  | tip => simp [avg, Tip, finiteTips, mass]
  | stem _ _ _ ih => exact ih
  | join a b ha hb =>
    rw [avg_join, ha, hb, ← add_mul, shares, one_mul]

theorem avg_add (t : Branch) (f g : t.Tip → ℝ) :
    t.avg (fun i => f i + g i) = t.avg f + t.avg g := by
  simp [avg, mul_add, Finset.sum_add_distrib]

/-- Shared length of paths from the viewpoint to two boundary tips. -/
def shared : (t : Branch) → t.Tip → t.Tip → ℝ
  | .tip d _, _, _ => d
  | .stem d _ c, i, j => d + c.shared i j
  | .join a _, .inl i, .inl j => a.shared i j
  | .join _ b, .inr i, .inr j => b.shared i j
  | .join _ _, _, _ => 0

theorem equal_potential (t : Branch) (i : t.Tip) :
    t.avg (fun j => t.shared i j) = t.resistance := by
  induction t with
  | tip d h => exact avg_const (.tip d h) d
  | stem d hd c ih =>
    change c.avg (fun j => d + c.shared i j) = d + c.resistance
    rw [avg_add c (fun _ => d), avg_const, ih]
  | join a b ha hb =>
    cases i with
    | inl i =>
      rw [avg_join]
      change share a b * a.avg (fun j => a.shared i j) + share b a * b.avg (fun _ => 0) = _
      rw [ha, avg_const]
      simp only [share, resistance, mul_zero, zero_add, add_zero]
      ring
    | inr i =>
      rw [avg_join]
      change share a b * a.avg (fun _ => 0) + share b a * b.avg (fun j => b.shared i j) = _
      rw [hb, avg_const]
      simp only [share, resistance, mul_zero, zero_add, add_zero]
      rw [add_comm b.resistance a.resistance]
      ring

/-- The shared length based at boundary tip o, measured on paths to i and j.
The boundary value at o itself is zero. -/
def grounded (t : Branch) (o i j : t.Tip) : ℝ :=
  t.shared o o - t.shared o i - t.shared o j + t.shared i j

def atPlacement (t : Branch) (o i : t.Tip) : ℝ := t.shared o o - t.shared o i

theorem shared_comm (t : Branch) (i j : t.Tip) : t.shared i j = t.shared j i := by
  induction t with
  | tip => rfl
  | stem _ _ _ ih => simp only [shared, ih i j]
  | join a b ha hb => cases i <;> cases j <;> simp [shared, ha, hb]

theorem grounded_origin (t : Branch) (o i : t.Tip) : t.grounded o i o = 0 := by
  unfold grounded
  rw [shared_comm t i o]
  ring

/-- Positive probability weights solve every placement equation simultaneously. -/
theorem placement (t : Branch) (o i : t.Tip) :
    t.avg (fun j => t.grounded o i j) = t.atPlacement o i := by
  have h : (fun j => t.grounded o i j) =
      (fun j => t.atPlacement o i + (t.shared i j + -t.shared o j)) := by
    funext j
    unfold grounded atPlacement
    ring
  rw [h, avg_add, avg_const, avg_add, equal_potential]
  have negavg : t.avg (fun j => -t.shared o j) = -t.avg (fun j => t.shared o j) := by
    simp [avg, Finset.sum_neg_distrib]
  rw [negavg, equal_potential]
  ring

theorem placement_simplex (t : Branch) (o : t.Tip) :
    (∀ j, 0 < t.mass j) ∧ (∑ j, t.mass j) = 1 ∧
      ∀ i, (∑ j, t.mass j * t.grounded o i j) = t.atPlacement o i := by
  exact ⟨t.mass_pos, by simpa [avg] using t.avg_const 1, t.placement o⟩

end Branch

/-- Newest-first evaluation of independent Bernoulli choices. -/
def pulseMean (resident : ℝ) : List (ℝ × ℝ) → ℝ
  | [] => resident
  | (q, x) :: xs => q*x + (1-q)*pulseMean resident xs

def hazards (rem : ℝ) : List (ℝ × ℝ) → List (ℝ × ℝ)
  | [] => []
  | (w,x) :: xs => (w/rem,x) :: hazards (rem-w) xs

def total (xs : List (ℝ × ℝ)) := (xs.map Prod.fst).sum
def moment (xs : List (ℝ × ℝ)) := (xs.map fun z => z.1*z.2).sum

theorem total_nonneg (xs : List (ℝ × ℝ)) (h : ∀ z ∈ xs, 0 < z.1) : 0 ≤ total xs := by
  induction xs with
  | nil => simp [total]
  | cons z xs ih =>
    exact add_nonneg (le_of_lt (h z List.mem_cons_self)) (ih (fun w hw => h w (List.mem_cons_of_mem z hw)))

theorem hazard_law (xs : List (ℝ × ℝ)) (rem resident : ℝ)
    (hp : ∀ z ∈ xs, 0 < z.1) (ht : total xs < rem) :
    (∀ z ∈ hazards rem xs, 0 < z.1 ∧ z.1 < 1) ∧
    rem * pulseMean resident (hazards rem xs) =
      moment xs + (rem - total xs) * resident := by
  induction xs generalizing rem with
  | nil => simp [hazards, pulseMean, moment, total]
  | cons z xs ih =>
    rcases z with ⟨w,x⟩
    have hw : 0 < w := hp (w,x) (List.mem_cons_self)
    have hs : ∀ z ∈ xs, 0 < z.1 := fun z hz => hp z (List.mem_cons_of_mem _ hz)
    have hn := total_nonneg xs hs
    change w + total xs < rem at ht
    have hr : 0 < rem := by linarith
    have hl : total xs < rem-w := by linarith
    obtain ⟨hv, he⟩ := ih (rem-w) hs hl
    constructor
    · intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact ⟨div_pos hw hr, (div_lt_one hr).2 (by linarith)⟩
      · exact hv z hz
    · change rem * (w / rem * x + (1-w/rem) * _) =
          w*x + moment xs + (rem-(w+total xs))*resident
      have hw' : rem * (w/rem) = w := by field_simp
      calc
        _ = (rem * (w/rem))*x + (rem-rem*(w/rem)) * pulseMean resident (hazards (rem-w) xs) := by ring
        _ = _ := by rw [hw', he]; ring

/-- For *any* chronological ordering of the other boundary tips, the positive
tree weights are realized by independent pulse hazards. The hazards depend
on the masses and order alone, so the same choices fit every coordinate. -/
theorem synthesized_row (t : Branch) (o i : t.Tip) [DecidableEq t.Tip]
    (order : List t.Tip) (perm : order.Perm ((univ.erase o).toList)) :
    let xs := order.map (fun j => (t.mass j, t.grounded o i j))
    (∀ z ∈ hazards 1 xs, 0 < z.1 ∧ z.1 < 1) ∧
      pulseMean 0 (hazards 1 xs) = t.atPlacement o i := by
  let xs := order.map (fun j => (t.mass j, t.grounded o i j))
  have mass_sum := (t.placement_simplex o).2.1
  have ht' : total xs = ∑ j ∈ univ.erase o, t.mass j := by
    unfold total xs
    simp only [List.map_map, Function.comp_def]
    rw [(perm.map _).sum_eq, Finset.sum_map_toList]
  have ht : total xs < 1 := by
    rw [ht']
    have he := Finset.sum_erase_add (s := univ) (f := t.mass) (Finset.mem_univ o)
    linarith [t.mass_pos o]
  have hm : moment xs = t.atPlacement o i := by
    unfold moment xs
    simp only [List.map_map, Function.comp_def]
    rw [(perm.map _).sum_eq, Finset.sum_map_toList]
    have he := Finset.sum_erase_add (s := univ)
      (f := fun j => t.mass j * t.grounded o i j) (Finset.mem_univ o)
    simp only [t.grounded_origin, mul_zero, add_zero] at he
    exact he.trans (t.placement o i)
  have hp : ∀ z ∈ xs, 0 < z.1 := by
    intro z hz
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hz
    exact t.mass_pos j
  obtain ⟨hv,he⟩ := hazard_law xs 1 0 hp ht
  exact ⟨hv, by simpa [hm] using he⟩

/-- Replacing an active transfer by two pulses with the same zeroth and first
moment preserves every affine pair observable. Repetition gives arbitrary counts. -/
theorem split_affine (a b t e w : ℝ) :
    w/2*(a+b*(t-e)) + w/2*(a+b*(t+e)) = w*(a+b*t) := by ring

/- The mean shared-path matrix contains private terminal lengths on its
diagonal plus a positive combination of edge-incidence Gram matrices. -/
section Gram
variable {ι E : Type*} [Fintype ι] [Fintype E]

def row (a : ι → ℝ) (c : E → ℝ) (f : E → ι → ℝ) (w : ι → ℝ) (i : ι) : ℝ :=
  a i * w i + ∑ e, c e * f e i * (∑ j, f e j * w j)

theorem energy (a : ι → ℝ) (c : E → ℝ) (f : E → ι → ℝ) (w : ι → ℝ) :
    ∑ i, w i * row a c f w i =
      (∑ i, a i * w i ^ 2) + ∑ e, c e * (∑ i, f e i * w i)^2 := by
  simp only [row, mul_add, Finset.sum_add_distrib]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    ring
  · conv_lhs =>
      arg 2
      ext i
      rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro e _
    let v := ∑ i, f e i * w i
    change (∑ i, w i * (c e * f e i * v)) = c e * v ^ 2
    calc
      _ = ∑ i, (c e*v) * (f e i * w i) := by
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = _ := by rw [← Finset.mul_sum]; change (c e*v)*v = c e*v^2; ring

theorem row_injective (a : ι → ℝ) (c : E → ℝ) (f : E → ι → ℝ)
    (ha : ∀ i, 0 < a i) (hc : ∀ e, 0 ≤ c e) :
    Function.Injective (row a c f) := by
  intro u v h
  let w := fun i => u i - v i
  have hz (i : ι) : row a c f w i = 0 := by
    have he := congrFun h i
    simp only [row, w, mul_sub, Finset.sum_sub_distrib] at he ⊢
    linarith
  have he := energy a c f w
  simp only [hz, mul_zero, Finset.sum_const_zero] at he
  have hp : 0 ≤ ∑ e, c e * (∑ i, f e i * w i)^2 :=
    Finset.sum_nonneg fun e _ => mul_nonneg (hc e) (sq_nonneg _)
  funext i
  have hle : a i * w i ^ 2 ≤ ∑ j, a j * w j ^ 2 :=
    Finset.single_le_sum (f := fun j => a j * w j ^ 2)
      (fun j _ => mul_nonneg (ha j).le (sq_nonneg _)) (Finset.mem_univ i)
  have hn : w i ^ 2 = 0 := by
    by_cases hzero : w i ^ 2 = 0
    · exact hzero
    · have hpos := mul_pos (ha i) (lt_of_le_of_ne (sq_nonneg (w i)) (Ne.symm hzero))
      linarith
  have : w i = 0 := by nlinarith [sq_nonneg (w i)]
  exact sub_eq_zero.mp this

end Gram

end
end HGT
