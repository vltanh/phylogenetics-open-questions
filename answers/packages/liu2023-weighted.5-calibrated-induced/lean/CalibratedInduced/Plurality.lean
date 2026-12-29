module
public import CalibratedInduced.Defs
import Mathlib.Tactic
@[expose] public noncomputable section
namespace CalibratedInduced
open Finset Filter
open scoped Classical

private lemma power_order {p q : ℝ} (hq : 0 ≤ q) (hp : q < p) {a b : ℕ} (h : b ≤ a) :
    p ^ b * q ^ a ≤ p ^ a * q ^ b := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  have nn := mul_nonneg (pow_nonneg (hq.trans hp.le) b) (pow_nonneg hq b)
  rw [pow_add, pow_add]
  calc
    _ = p ^ b * q ^ b * q ^ k := by ring
    _ ≤ p ^ b * q ^ b * p ^ k := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq hp.le k) nn
    _ = _ := by ring

theorem plurality_gap {Ω : Type*} [Fintype Ω] (swap : Ω → Ω) (hs : Function.Involutive swap)
    (weight : Ω → ℝ) (hw : ∀ x, 0 ≤ weight x) (hw' : ∀ x, weight (swap x) = weight x)
    (a b : Ω → ℕ) (ha : ∀ x, a (swap x) = b x)
    (u v : Ω → ℝ) (hu : ∀ x, u (swap x) = v x) (order : ∀ x, b x ≤ a x → v x ≤ u x)
    (p q : ℝ) (hq : 0 ≤ q) (hp : q < p) (L : ℕ) (hL : 0 < L)
    (strict : ∃ x, a x = L ∧ b x = 0 ∧ 0 < weight x ∧ v x < u x) :
    (∑ x, weight x * (p ^ a x * q ^ b x) * v x) <
      ∑ x, weight x * (p ^ a x * q ^ b x) * u x := by
  let F (x : Ω) := weight x * (p ^ a x * q ^ b x)
  let D (x : Ω) := u x - v x
  have hb (x : Ω) : b (swap x) = a x := by rw [← ha, hs x]
  have hv (x : Ω) : v (swap x) = u x := by rw [← hu, hs x]
  have nn (x : Ω) : 0 ≤ (F x - F (swap x)) * D x := by
    unfold F D
    rw [hw', ha, hb]
    rcases le_total (b x) (a x) with le|le
    · exact mul_nonneg (sub_nonneg.mpr (mul_le_mul_of_nonneg_left
        (power_order hq hp le) (hw x))) (sub_nonneg.mpr (order x le))
    · have h := order (swap x)
      rw [hb, ha, hv, hu] at h
      exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (mul_le_mul_of_nonneg_left
        (power_order hq hp le) (hw x))) (sub_nonpos.mpr (h le))
  have pos : 0 < ∑ x, (F x - F (swap x)) * D x := by
    obtain ⟨x,ax,bx,wx,dx⟩ := strict
    refine sum_pos' (fun y _ => nn y) ⟨x,mem_univ x,mul_pos (sub_pos.mpr ?_) (sub_pos.mpr dx)⟩
    unfold F
    rw [hw',ha,hb,ax,bx,pow_zero,pow_zero,mul_one,one_mul]
    exact mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hp hq hL.ne') wx
  have flip : (∑ x, F (swap x) * D x) = ∑ x, -(F x * D x) := by
    apply Fintype.sum_bijective swap hs.bijective
    intro x
    unfold D
    rw [hv,hu,← neg_sub (u x),mul_neg,neg_neg]
  simp only [sub_mul, sum_sub_distrib] at pos
  rw [flip, sum_neg_distrib] at pos
  have gt : 0 < ∑ x, F x * D x := by linarith only [pos]
  simpa only [F, D, mul_sub, sum_sub_distrib, sub_pos] using gt

theorem blended_mark_gap {Ω : Type*} [Fintype Ω] (swap : Ω → Ω) (hs : Function.Involutive swap)
    (weight : Ω → ℝ) (hw : ∀ x, 0 ≤ weight x) (hw' : ∀ x, weight (swap x) = weight x)
    (a b c : Ω → ℕ) (ha : ∀ x, a (swap x) = b x) (hc : ∀ x, c (swap x) = c x)
    (p q : ℝ) (hq : 0 ≤ q) (hp : q < p) (L : ℕ) (hL : 0 < L)
    (mix : ℝ) (hmix : 0 ≤ mix ∧ mix ≤ 1)
    (all_true : ∃ x, a x = L ∧ b x = 0 ∧ c x = 0 ∧ 0 < weight x) :
    let top (x : Ω) := max (a x) (max (b x) (c x))
    let ties (x : Ω) := (if a x = top x then (1:ℝ) else 0) +
      (if b x = top x then 1 else 0) + (if c x = top x then 1 else 0)
    let mark (x : Ω) (j : ℕ) := if j = top x then (1 - mix + mix * ((top x:ℝ) / L)) / ties x else 0
    (∑ x, weight x * (p ^ a x * q ^ b x) * mark x (b x)) <
      ∑ x, weight x * (p ^ a x * q ^ b x) * mark x (a x) := by
  intro top ties mark
  have hb (x : Ω) : b (swap x) = a x := by rw [← ha, hs x]
  have ht (x : Ω) : top (swap x) = top x := by
    unfold top
    rw [ha,hb,hc,max_left_comm]
  have he (x : Ω) : ties (swap x) = ties x := by
    unfold ties
    rw [ht,ha,hb,hc,add_comm (if b x = top x then (1:ℝ) else 0)]
  refine plurality_gap swap hs weight hw hw' a b ha
    (fun x => mark x (a x)) (fun x => mark x (b x)) ?_ ?_ p q hq hp L hL ?_
  · intro x
    unfold mark
    rw [ha,ht,he]
  · intro x le
    by_cases eq : b x = top x
    · have e : a x = b x := le_antisymm ((le_max_left _ _).trans_eq eq.symm) le
      exact le_of_eq (congrArg (mark x) e.symm)
    · unfold mark
      rw [ite_eq_right eq]
      split
      · have hties : 0 ≤ ties x := by unfold ties; split_ifs <;> norm_num
        have hp₀ := hmix.1
        have hn := sub_nonneg.mpr hmix.2
        positivity
      · exact le_rfl
  · obtain ⟨x,ax,bx,cx,wx⟩ := all_true
    refine ⟨x,ax,bx,wx,?_⟩
    have hx : top x = L := by simp [top,ax,bx,cx]
    have tx : ties x = 1 := by simp [ties,hx,ax,bx,cx,hL.ne]
    have hpL : (L:ℝ) ≠ 0 := by positivity
    simp [mark,tx,hx,bx,ax,hL.ne,hpL]

theorem plurality_mark_gap {Ω : Type*} [Fintype Ω] (swap : Ω → Ω) (hs : Function.Involutive swap)
    (weight : Ω → ℝ) (hw : ∀ x, 0 ≤ weight x) (hw' : ∀ x, weight (swap x) = weight x)
    (a b c : Ω → ℕ) (ha : ∀ x, a (swap x) = b x) (hc : ∀ x, c (swap x) = c x)
    (p q : ℝ) (hq : 0 ≤ q) (hp : q < p) (L : ℕ) (hL : 0 < L)
    (all_true : ∃ x, a x = L ∧ b x = 0 ∧ c x = 0 ∧ 0 < weight x) :
    let top (x : Ω) := max (a x) (max (b x) (c x))
    let ties (x : Ω) := (if a x = top x then (1:ℝ) else 0) +
      (if b x = top x then 1 else 0) + (if c x = top x then 1 else 0)
    let mark (x : Ω) (j : ℕ) := if j = top x then (top x:ℝ) / L / ties x else 0
    (∑ x, weight x * (p ^ a x * q ^ b x) * mark x (b x)) <
      ∑ x, weight x * (p ^ a x * q ^ b x) * mark x (a x) := by
  simpa only [sub_self, one_mul, zero_add] using
    blended_mark_gap swap hs weight hw hw' a b c ha hc p q hq hp L hL 1
      ⟨zero_le_one, le_rfl⟩ all_true

theorem multinomial_plurality_gap (L : ℕ) (hL : 0 < L) (p q : ℝ)
    (hq : 0 ≤ q) (hp : q < p) (hsum : p + 2*q ≤ 1) :
    let Ω := Fin (L+1) × Fin (L+1) × Fin (L+1)
    let a (x : Ω) := x.1.val
    let b (x : Ω) := x.2.1.val
    let c (x : Ω) := x.2.2.val
    let total (x : Ω) := a x + b x + c x
    let rest (x : Ω) := L - total x
    let weight (x : Ω) := if total x ≤ L then
      (L.factorial : ℝ) / ((a x).factorial * (b x).factorial * (c x).factorial *
        (rest x).factorial : ℕ) * q ^ c x * (1-p-2*q) ^ rest x else 0
    let prob (x : Ω) := weight x * (p ^ a x * q ^ b x)
    let top (x : Ω) := max (a x) (max (b x) (c x))
    let ties (x : Ω) := (if a x = top x then (1:ℝ) else 0) +
      (if b x = top x then 1 else 0) + (if c x = top x then 1 else 0)
    let mark (x : Ω) (j : ℕ) := if j = top x then (top x:ℝ) / L / ties x else 0
    (∑ x : Ω, prob x * mark x (b x)) < ∑ x : Ω, prob x * mark x (a x) := by
  intro Ω a b c total rest weight prob top ties mark
  let swap (x : Ω) : Ω := (x.2.1,x.1,x.2.2)
  have hw (x : Ω) : 0 ≤ weight x := by
    have hr : 0 ≤ 1-p-2*q := by linarith only [hsum]
    unfold weight
    split <;> positivity
  have symm (x : Ω) : weight (swap x) = weight x := by
    have eq : total (swap x) = total x := by
      simp only [total, a, b, c, swap, Nat.add_comm x.2.1.val x.1.val]
    simp only [weight, rest, eq]
    simp only [a, b, c, swap, Nat.mul_comm x.2.1.val.factorial x.1.val.factorial]
  apply plurality_mark_gap swap (fun _ => rfl) weight hw symm a b c
    (fun _ => rfl) (fun _ => rfl) p q hq hp L hL
  let x : Ω := (⟨L, Nat.lt_succ_self L⟩,0,0)
  refine ⟨x,rfl,rfl,rfl,?_⟩
  have pos : 0 < (L.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos L
  simp [weight,rest,total,a,b,c,x,pos.ne']

end CalibratedInduced
