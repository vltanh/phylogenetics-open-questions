module

public import PottsVariational.Model

@[expose] public section

open Finset
open scoped BigOperators

namespace PottsVariational

private theorem centeredEntropy_convex : ConvexOn ℝ (Set.Ici (-1 : ℝ)) centeredEntropy := by
  refine ⟨convex_Ici _, ?_⟩
  intro x hx y hy a b ha hb hab
  have hconv := Real.convexOn_mul_log.2 (show 1+x ∈ Set.Ici (0 : ℝ) from by
    simp only [Set.mem_Ici] at hx ⊢; linarith)
    (show 1+y ∈ Set.Ici (0 : ℝ) from by
      simp only [Set.mem_Ici] at hy ⊢; linarith) ha hb hab
  simp only [smul_eq_mul] at hconv ⊢
  have heq : a * (1 + x) + b * (1 + y) = 1 + (a*x + b*y) := by linarith
  rw [heq] at hconv
  unfold centeredEntropy
  linarith

private theorem centeredEntropy_nonneg {x : ℝ} (hx : -1 ≤ x) : 0 ≤ centeredEntropy x := by
  rcases eq_or_lt_of_le hx with rfl | hx
  · norm_num [centeredEntropy]
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr (show 0 < 1+x by linarith))
  rw [Real.log_inv] at h
  have hmul := mul_le_mul_of_nonneg_left h (show 0 ≤ 1+x by linarith)
  have hcancel : (1+x)*((1+x)⁻¹-1) = -x := by
    field_simp [show 1+x ≠ 0 by linarith]
    ring
  rw [hcancel] at hmul
  unfold centeredEntropy
  linarith

private theorem edge_delta {q : ℕ} (e : ℝ) {η ν : Posterior q} (hq : 0 < q)
    (hη : ∑ a, η a = 1) (hν : ∑ a, ν a = 1) :
    edgeOverlap e η ν - 1 = e * ((q : ℝ) * ∑ a, η a * ν a) - e := by
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have hh (a : Fin q) : centered η a * centered ν a =
      (q : ℝ)^2 * (η a * ν a) - (q : ℝ) * η a - (q : ℝ) * ν a + 1 := by
    unfold centered
    ring
  simp only [edgeOverlap, hh, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, hη, hν, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  field_simp
  ring

private theorem scale_centered {q n : ℕ} (T : Trial q n) (s : ℝ) (i : Fin n) (a : Fin q)
    (hq : (q : ℝ) ≠ 0) :
    centered ((scale T s).posterior i) a = s * centered (T.posterior i) a := by
  unfold centered scale
  field_simp
  ring

private theorem consistent_scale {q n : ℕ} (T : Trial q n) {s : ℝ}
    (hq : 0 < q) (hT : consistent T) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    consistent (scale T s) := by
  obtain ⟨hw, hsumw, hp, hsum, hbary⟩ := hT
  have hq' : 0 < (q : ℝ) := by exact_mod_cast hq
  refine ⟨hw, hsumw, ?_, ?_, ?_⟩
  · intro i a
    exact add_nonneg (div_nonneg (sub_nonneg.mpr hs.2) hq'.le) (mul_nonneg hs.1 (hp i a))
  · intro i
    simp [scale, Finset.sum_add_distrib, ← Finset.mul_sum, hsum, nsmul_eq_mul]
    field_simp
    ring
  · intro a
    simp only [scale, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
      mul_left_comm (T.probability _), hsumw, one_mul, ← Finset.mul_sum, hbary]
    ring

theorem scaling_preserves_negativity (T : Trial q n) (k : ℕ) (lam mu : ℝ)
    (hq : 2 ≤ q) (hT : consistent T) (hlam : 0 < lam) (hmu : lam < mu ∧ mu < 1)
    (hneg : complexity T k lam < 0) :
    consistent (scale T (lam / mu)) ∧ complexity (scale T (lam / mu)) k mu < 0 := by
  let s := lam / mu
  have hmu' : 0 < mu := hlam.trans hmu.1
  have hs : s ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg hlam.le hmu'.le, (div_le_one hmu').mpr hmu.1.le⟩
  have hq' : 0 < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hfactor : mu * s = lam := by dsimp [s]; field_simp
  refine ⟨consistent_scale T (by omega) hT hs, ?_⟩
  suffices hh : complexity (scale T s) k mu ≤ complexity T k lam from hh.trans_lt hneg
  have hedge (i j : Fin n) :
      edgeOverlap mu ((scale T s).posterior i) ((scale T s).posterior j) - 1 =
        s * (edgeOverlap lam (T.posterior i) (T.posterior j) - 1) := by
    simp only [edgeOverlap, add_sub_cancel_left, scale_centered T s _ _ hq'.ne']
    have hterm (a : Fin q) : (s * centered (T.posterior i) a) * (s * centered (T.posterior j) a) =
        s^2 * (centered (T.posterior i) a * centered (T.posterior j) a) := by ring
    simp only [hterm, ← Finset.mul_sum]
    have : mu * s^2 = s * lam := by linear_combination s * hfactor
    linear_combination ((∑ a, centered (T.posterior i) a * centered (T.posterior j) a) / q) * this
  have hstar (χ : Fin (k + 1) → Fin n) :
      starOverlap mu (fun i => (scale T s).posterior (χ i)) =
        starOverlap lam (fun i => T.posterior (χ i)) := by
    simp only [starOverlap, scale_centered T s _ _ hq'.ne', ← mul_assoc, hfactor]
  have hb (i j : Fin n) :
      centeredEntropy (edgeOverlap mu ((scale T s).posterior i) ((scale T s).posterior j) - 1) ≤
        centeredEntropy (edgeOverlap lam (T.posterior i) (T.posterior j) - 1) := by
    let x := edgeOverlap lam (T.posterior i) (T.posterior j) - 1
    have hsum : 0 ≤ ∑ a, T.posterior i a * T.posterior j a :=
      Finset.sum_nonneg fun a _ => mul_nonneg (hT.2.2.1 i a) (hT.2.2.1 j a)
    have hx : -1 ≤ x := by
      dsimp [x]
      rw [edge_delta lam (by omega) (hT.2.2.2.1 i) (hT.2.2.2.1 j)]
      have hnonneg := mul_nonneg hlam.le (mul_nonneg hq'.le hsum)
      linarith [hmu.2]
    rw [hedge]
    have hh := centeredEntropy_convex.2
      (show x ∈ Set.Ici (-1 : ℝ) from hx) (show (0 : ℝ) ∈ Set.Ici (-1 : ℝ) by norm_num)
      hs.1 (sub_nonneg.mpr hs.2) (show s + (1-s) = 1 by ring)
    simp only [smul_eq_mul, mul_zero, add_zero, centeredEntropy, Real.log_one,
      sub_zero] at hh
    change centeredEntropy (s * x) ≤ centeredEntropy x
    apply hh.trans
    exact mul_le_of_le_one_left (centeredEntropy_nonneg hx) hs.2
  have hsprob (i : Fin n) : (scale T s).probability i = T.probability i := rfl
  simp only [complexity, hstar, hsprob, sub_le_sub_iff_right]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_left (hb i j) (mul_nonneg (hT.1 i) (hT.1 j))

theorem rare_trial_valid {q : ℕ} (color : Fin q) (p t : ℝ) (hq : 2 ≤ q)
    (hp : 0 < p) (ht : t ∈ Set.Ioo (0 : ℝ) 1)
    (hsmall : p < 1 / (1 + ((q : ℝ)-1)*t)) :
    consistent (rareTrial color p t) ∧ positiveAtoms (rareTrial color p t) := by
  classical
  have hq' : 2 ≤ (q : ℝ) := by exact_mod_cast hq
  have hq0 : 0 < (q : ℝ) := by linarith
  have hqt : 0 ≤ ((q : ℝ)-1)*t := mul_nonneg (by linarith) ht.1.le
  have hcoeff : 0 < 1 + ((q : ℝ)-1)*t := by linarith
  have hprod := (lt_div_iff₀ hcoeff).mp hsmall
  have hpt := mul_nonneg hp.le hqt
  have hp1 : p < 1 := by linarith [show p*(1+((q : ℝ)-1)*t) = p+p*(((q : ℝ)-1)*t) by ring]
  have hp' : 0 < 1-p := by linarith
  let direction (a : Fin q) : ℝ := if a = color then (q : ℝ)-1 else -1
  have hdir : ∑ a, direction a = 0 := by
    have hr (a : Fin q) : direction a = (if a = color then (q : ℝ) else 0) - 1 := by
      unfold direction
      split_ifs <;> ring
    simp [hr, Finset.sum_sub_distrib, Finset.sum_ite_eq', nsmul_eq_mul]
  have hpos : positiveAtoms (rareTrial color p t) := by
    intro i a
    change 0 < (1 + t * (if i = 0 then 1 else -p/(1-p)) * direction a) / q
    apply div_pos _ hq0
    have htd : 0 ≤ t := ht.1.le
    by_cases hi : i = 0
    · simp only [hi, ite_true, mul_one, direction]
      split
      · linarith [show 0 ≤ t*((q : ℝ)-1) by simpa [mul_comm] using hqt]
      · linarith [ht.2]
    · simp only [hi, ite_false, direction]
      split
      · have hbd : p*t*((q : ℝ)-1)/(1-p) < 1 :=
          (div_lt_iff₀ hp').mpr (by nlinarith [hprod])
        have hv : t * (-p / (1-p)) * ((q : ℝ)-1) =
            -(p*t*((q : ℝ)-1)/(1-p)) := by ring
        linarith
      · rw [show t * (-p/(1-p)) * (-1) = t * (p/(1-p)) by ring]
        positivity
  refine ⟨⟨?_, ?_, fun i a => (hpos i a).le, ?_, ?_⟩, hpos⟩
  · intro i
    fin_cases i <;> simp [rareTrial] <;> linarith
  · simp [rareTrial, Fin.sum_univ_two]
  · intro i
    change (∑ a, (1 + t * (if i = 0 then 1 else -p/(1-p)) * direction a) / q) = 1
    rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum, hdir]
    simp [nsmul_eq_mul, hq0.ne']
  · intro a
    simp [rareTrial, Fin.sum_univ_two]
    split_ifs <;> field_simp [hq0.ne', hp'.ne'] <;> ring

end PottsVariational
