module
public import RandomTreeDistance.Law
import Mathlib.Tactic
@[expose] public noncomputable section
namespace RandomTreeDistance
open Finset Filter
open scoped Classical

private lemma tilt_exp {x : ℝ} (hx : |x| ≤ 1) :
    1 + x ≤ Real.exp (x - x^2 / 8) := by
  have ⟨hl, hu⟩ := abs_le.mp hx
  have hsq : x^2 ≤ 1 := by nlinarith
  have h0 : 0 ≤ x/2 - x^2/16 + 1 := by linarith
  have he := pow_le_pow_left₀ h0 (Real.add_one_le_exp _) 2
  rw [sq (Real.exp _), ← Real.exp_add,
      show x / 2 - x ^ 2 / 16 + (x / 2 - x ^ 2 / 16) = x - x^2 / 8 by ring] at he
  exact le_trans (by nlinarith [mul_nonneg (sq_nonneg x) (sub_nonneg.mpr hu), sq_nonneg (x^2), sq_nonneg x]) he

section
variable {X : Type} {k : ℕ}

def tilt (t : ℝ) (z : X → ℝ) (ω : Fin k → X) :=
  ∏ a, (1 - t * z (ω a))

private lemma tilt_point {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    (z : X → ℝ) (hz : ∀ x, |z x| = 1) (x : X) : 0 ≤ 1 - t * z x ∧
    1 - t * z x ≤ Real.exp (-t * z x - t^2 / 8) := by
  have h : |-t * z x| ≤ 1 := by rw [abs_mul, abs_neg, abs_of_nonneg ht, hz, mul_one] ; exact ht'
  have he := tilt_exp h
  rw [mul_pow, neg_sq, ← sq_abs (z x), hz, one_pow, mul_one, neg_mul, ← sub_eq_add_neg] at he
  rw [neg_mul] at h ⊢
  exact ⟨by linarith [(abs_le.mp h).1], he⟩

private lemma tilt_small {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (hkt : (k : ℝ) * t^2 = 1)
    (z : X → ℝ) (hz : ∀ x, |z x| = 1) (ω : Fin k → X) (hp : 0 < ∑ a, z (ω a)) :
    tilt t z ω ≤ 8/9 := by
  calc
    _ ≤ ∏ a, Real.exp (-t * z (ω a) - t^2 / 8) :=
      prod_le_prod₀ (fun _ _ => (tilt_point ht ht' z hz _).1)
        (fun _ _ => (tilt_point ht ht' z hz _).2)
    _ ≤ Real.exp (-(1/8)) := by
      rw [← Real.exp_sum, Real.exp_le_exp, sum_sub_distrib, ← mul_sum, sum_const,
        nsmul_eq_mul, card_univ, Fintype.card_fin]
      nlinarith [mul_nonneg ht hp.le]
    _ ≤ _ := by
      rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
      linarith [Real.add_one_le_exp (1/8)]

variable [Fintype X] {p : X → ℝ}

private lemma tilt_mean (hp : law p) {t : ℝ} (z : X → ℝ) (hz : t * avg p z ≤ 1) (k : ℕ) :
    1 - (k : ℝ) * t * avg p z ≤ avg (iid p k) (tilt t z) := by
  unfold tilt
  rw [avg_prod p (fun x => 1 - t * z x), avg_sub, hp.const, avg_mul, sub_eq_add_neg 1 (t * _)]
  convert one_add_mul_le_pow (a := -(t * avg p z)) (by linarith) k using 1
  ring

private lemma tilt_joint (hp : law p) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hkt : (k : ℝ) * t^2 = 1) (z w : X → ℝ) (hz : ∀ x, |z x| = 1)
    (hw : ∀ x, |w x| = 1) (hpz : 0 ≤ avg p z) (hpw : 0 ≤ avg p w) :
    avg (iid p k) (fun ω => tilt t z ω * tilt t w ω) ≤
      Real.exp (avg p (fun x => z x * w x)) := by
  let f := fun x => (1 - t * z x) * (1 - t * w x)
  let c := avg p (fun x => z x * w x)
  have h0 : 0 ≤ avg p f := sum_nonneg fun x _ => mul_nonneg (hp.1 x)
    (mul_nonneg (tilt_point ht ht' z hz x).1 (tilt_point ht ht' w hw x).1)
  have hb : avg p f ≤ Real.exp (t^2 * c) := by
    have h : f = fun x => 1 - t * (z x + w x) + t^2 * (z x * w x) := by
      funext x
      unfold f
      ring
    rw [h, avg_add, avg_sub, hp.const, avg_mul, avg_mul, avg_add]
    change 1 - t * _ + t^2 * c ≤ _
    linarith [Real.add_one_le_exp (t^2 * c), mul_nonneg ht (add_nonneg hpz hpw)]
  simp only [tilt, ← prod_mul_distrib]
  rw [avg_prod p f]
  convert pow_le_pow_left₀ h0 hb k using 1
  rw [← Real.exp_natCast_mul, ← mul_assoc, hkt, one_mul]

private lemma tilt_cross (hp : law p) {t δ : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hkt : (k : ℝ) * t^2 = 1) (hk : 0 < k) (z w : X → ℝ)
    (hz : ∀ x, |z x| = 1) (hw : ∀ x, |w x| = 1)
    (hpz : 0 ≤ avg p z) (hpw : 0 ≤ avg p w)
    (hl : (k : ℝ) * t * avg p z ≤ δ) (hr : (k : ℝ) * t * avg p w ≤ δ)
    (hd : δ ≤ 1) (hc : |avg p (fun x => z x * w x)| ≤ 1) :
    avg (iid p k) (fun ω => (1 - tilt t z ω) * (1 - tilt t w ω)) ≤
      2 * δ + 2 * |avg p (fun x => z x * w x)| := by
  have low (f : X → ℝ) (pf : 0 ≤ avg p f) (hf : (k : ℝ) * t * avg p f ≤ δ) :
      1 - δ ≤ avg (iid p k) (tilt t f) := by
    refine le_trans (sub_le_sub_left hf _) (tilt_mean hp _ ?_ _)
    exact le_trans (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left ht
      (by exact_mod_cast hk : (1 : ℝ) ≤ k)) pf) (hf.trans hd)
  have A := tilt_joint hp ht ht' hkt z w hz hw hpz hpw
  let c := avg p (fun x => z x * w x)
  have B : Real.exp c ≤ 1 + 2 * |c| := by
    have e : Real.exp c - 1 - c ≤ c^2 := (le_abs_self _).trans
      (Real.abs_exp_sub_one_sub_id_le hc)
    have hc' : |c| ≤ 1 := hc
    nlinarith [le_abs_self c, sq_abs c, abs_nonneg c]
  rw [show (fun ω : Fin k → X => (1 - tilt t z ω) * (1 - tilt t w ω)) =
      (fun ω => 1 - tilt t z ω - tilt t w ω + tilt t z ω * tilt t w ω) by funext ω; ring,
    avg_add, avg_sub, avg_sub, (hp.iid_law k).const]
  linarith only [A.trans B, low z hpz hl, low w hpw hr]

private lemma sum_second {Y : Type} [Fintype Y] (q : Y → ℝ) {m : ℕ} (hm : 0 < m)
    (f : Fin m → Y → ℝ)
    (h : ∀ i j, avg q (fun y => f i y * f j y) ≤ 4 / m + (if i = j then 2 else 0)) :
    avg q (fun y => (∑ i, f i y)^2) ≤ 6 * m := by
  simp only [sq, sum_mul, mul_sum]
  rw [avg_sum]
  simp_rw [avg_sum]
  refine (sum_le_sum fun i _ => sum_le_sum fun j _ => h j i).trans ?_
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, sum_ite_eq', mem_univ, ite_true]
  field_simp
  linarith

theorem simultaneousPositive (hp : law p) {m : ℕ} (hm : 0 < m)
    (hk : 0 < k) (z : Fin m → X → ℝ)
    (hz : ∀ i x, |z i x| = 1) (hpz : ∀ i, 0 ≤ avg p (z i))
    (hl : ∀ i, Real.sqrt k * avg p (z i) ≤ 1 / m)
    (hc : ∀ i j, |avg p (fun x => z i x * z j x)| ≤ 1)
    (hd : ∀ i j, i ≠ j → |avg p (fun x => z i x * z j x)| ≤ 1 / m)
    (A : Finset (Fin k → X)) (hA : ∀ ω ∈ A, ∀ i, 0 < ∑ a, z i (ω a)) :
    ∑ ω ∈ A, iid p k ω ≤ 486 / m := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  let t := (Real.sqrt k)⁻¹
  have ht : 0 ≤ t := by unfold t; positivity
  have ht' : t ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr hk')
  have hkt : (k : ℝ) * t = Real.sqrt k := by
    rw [show t = (Real.sqrt k)⁻¹ from rfl, ← div_eq_mul_inv, div_eq_iff (by positivity), Real.mul_self_sqrt
      (Nat.cast_nonneg k)]
  have hkt' : (k : ℝ) * t^2 = 1 := by
    rw [sq, ← mul_assoc, hkt]
    exact mul_inv_cancel₀ (by positivity)
  let f (i : Fin m) (ω : Fin k → X) := 1 - tilt t (z i) ω
  have high : avg (iid p k) (fun ω => (∑ i, f i ω)^2) ≤ 6 * m := by
    refine sum_second _ hm f fun i j => ?_
    have hu := tilt_cross (δ := 1/m) hp ht ht' hkt' hk (z i) (z j) (hz i) (hz j)
      (hpz i) (hpz j) (by rw [hkt]; exact hl i) (by rw [hkt]; exact hl j)
      (one_div_le_one_div_of_le one_pos hm' |>.trans (by norm_num)) (hc i j)
    refine hu.trans ?_
    rw [show (4 : ℝ) / m = 4 * (1 / m) by ring]
    split
    · linarith [hc i j, show (0 : ℝ) ≤ 1 / m by positivity]
    · rename_i hij
      linarith [hd i j hij]
  have low (ω : Fin k → X) (hω : ω ∈ A) : (m / 9 : ℝ)^2 ≤ (∑ i, f i ω)^2 := by
    have hw : (m / 9 : ℝ) ≤ ∑ i, f i ω := by
      calc
        _ = ∑ _ : Fin m, (1/9 : ℝ) := by simp; ring
        _ ≤ _ := sum_le_sum fun i _ => by
          unfold f
          linarith [tilt_small ht ht' hkt' (z i) (hz i) ω (hA ω hω i)]
    exact pow_le_pow_left₀ (by positivity) hw _
  have h : (∑ ω ∈ A, iid p k ω) * (m / 9 : ℝ)^2 ≤ 6 * m := by
    rw [sum_mul]
    refine le_trans ?_ high
    unfold avg
    refine le_trans (sum_le_sum (s := A) fun ω hω =>
      mul_le_mul_of_nonneg_left (low ω hω) ((hp.iid_law k).1 ω)) ?_
    exact sum_le_sum_of_subset_of_nonneg (subset_univ A) fun ω _ _ =>
      mul_nonneg ((hp.iid_law k).1 ω) (sq_nonneg _)
  have mp : (0 : ℝ) < m := by linarith
  rw [le_div_iff₀ mp]
  apply le_of_mul_le_mul_right _ mp
  linarith

end
end RandomTreeDistance
