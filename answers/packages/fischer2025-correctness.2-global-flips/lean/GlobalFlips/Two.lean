module
public import GlobalFlips.Charge
import Mathlib.Tactic
@[expose] public noncomputable section
namespace GlobalFlips
open Finset
open scoped Classical

variable {X : Type*} [Fintype X] {n : ℕ} {F : Fin n → Equiv.Perm X} {w t s : X → ℤ}

theorem incoming (H : Input F w t s) (x : X) (h : t x = 2) :
    (∑ i, mark t s (F i x)) ≤ 2 ∧
    ((∀ y, active t s y → balanced n w y) → (∑ i, mark t s (F i x)) ≤ 1) := by
  let A := univ.filter fun i => active t s (F i x)
  have he : (∑ i, mark t s (F i x)) = (A.card : ℤ) := by simp [A, mark]
  have sep (i j) (a : i ∈ A) (b : j ∈ A) (e : i ≠ j) :=
    H.separation x h i j e (mem_filter.mp a).2 (mem_filter.mp b).2
  rw [he]
  constructor
  · by_contra! r
    obtain ⟨i, j, k, a, b, c, u, v, z⟩ := two_lt_card_iff.mp (show 2 < A.card by omega)
    have p := sep i j a b u
    have q := sep i k a c v
    have o := sep j k b c z
    omega
  · intro f
    by_contra! r
    obtain ⟨i, j, a, b, u⟩ := one_lt_card_iff.mp (show 1 < A.card by omega)
    have p := sep i j a b u
    have q := (f _ (mem_filter.mp a).2).2
    have o := (f _ (mem_filter.mp b).2).2
    omega

theorem cost (H : Input F w t s) (r : ℤ)
    (cap : ∀ x, t x = 2 → (∑ i, mark t s (F i x)) ≤ r) :
    ∑ x, ∑ i, charge t s x (F i x) ≤ r * mass t s 2 := by
  let C (x y : X) := if t x = t y then residual t s x else 0
  have a := transport H.inv (charge t s) (fun x y => mark t s y * gain t s 2 x) C (by
    intro x i
    apply (edgeBound H x i).trans
    unfold C
    by_cases e : t x = t (F i x)
    · simp [e]
    · simp [e, Ne.symm e])
  refine a.trans ?_
  rw [mass, mul_sum]
  refine sum_le_sum fun x _ => ?_
  rw [← sum_mul]
  by_cases e : t x = 2
  · exact mul_le_mul_of_nonneg_right (cap x e) (by simp [gain, e])
  · simp [gain, e]

theorem positiveTwo (H : Input F w t s) (hn : 9 ≤ n) :
    ∑ x, mark t s x < mass t s 2 := by
  have a := cost H 2 (fun x h => (incoming H x h).1)
  have b := sum_le_sum (s := univ) fun x _ => (outflow H hn x).1
  rw [← mul_sum] at b
  by_contra! r
  have allB : ∀ x, active t s x → balanced n w x := by
    intro x hx
    apply (outflow H hn x).2 hx
    by_contra! c
    have d := sum_lt_sum (s := univ) (fun y _ => (outflow H hn y).1)
      ⟨x, mem_univ _, by simpa only [mark, ite_eq_left hx, mul_one] using c⟩
    rw [← mul_sum] at d
    omega
  have u := cost H 1 (fun x h => (incoming H x h).2 allB)
  obtain ⟨x, hx⟩ := H.split
  have p : 1 ≤ ∑ i, mark t s i := by
    have j := single_le_sum (f := mark t s) (s := univ)
      (fun y _ => by simp [mark]; split <;> omega) (mem_univ x)
    simpa [mark, hx] using j
  omega

theorem scoreTwo (H : Input F w t s) (hn : 9 ≤ n) : 0 < gap t s 2 := by
  have c (x : X) : gain t s 2 x - mark t s x ≤
      (if t x = 2 then s x - t x else 0) + (max (2 - s x) 0 - max (2 - t x) 0) := by
    have a := H.left.pos x
    have b := H.base x
    simp only [gain, mark, active]
    split_ifs <;> omega
  have q := sum_le_sum (s := univ) fun x _ => c x
  rw [sum_sub_distrib, sum_add_distrib, sum_sub_distrib, ← shortfall, ← shortfall,
    H.equal, sub_self, add_zero] at q
  exact (sub_pos.mpr (positiveTwo H hn)).trans_le q

end GlobalFlips
