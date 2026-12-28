module
public import PathAdequacy.Defs
import Mathlib.Tactic

@[expose] public noncomputable section

namespace PathAdequacy

open Finset Filter Topology
open scoped Classical

variable {n : ℕ}

private lemma nn_mul (P Q : Mat n) (hp : NN P) (hq : NN Q) : NN (P * Q) := by
  intro i j
  rw [Matrix.mul_apply]
  exact sum_nonneg fun k _ => mul_nonneg (hp i k) (hq k j)

private lemma minors_product (P Q : Mat n) (hp : TP P) (hq : TP Q)
    (i j k l : Fin n) (hij : i < j) (hkl : k < l) (s t : Fin n) :
    0 ≤ (P i s * P j t - P i t * P j s) * (Q s k * Q t l - Q s l * Q t k) := by
  rcases lt_trichotomy s t with h | h | h
  · exact mul_nonneg (sub_nonneg.mpr (hp i j s t hij h)) (sub_nonneg.mpr (hq s t k l h hkl))
  · subst t
    simp
  · refine mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hp i j t s hij h)) ?_
    rw [mul_comm (Q s k), mul_comm (Q s l)]
    exact sub_nonpos.mpr (hq t s k l h hkl)

theorem tp_mul (P Q : Mat n) (hp : TP P) (hq : TP Q) : TP (P * Q) := by
  intro i j k l hij hkl
  let f := fun (s t : Fin n) => P i s * P j t * (Q s k * Q t l - Q s l * Q t k)
  have hpair (s t : Fin n) : 0 ≤ f s t + f t s := by
    convert minors_product P Q hp hq i j k l hij hkl s t using 1
    unfold f
    ring
  have h : 0 ≤ ∑ s, ∑ t, (f s t + f t s) :=
    sum_nonneg fun s _ => sum_nonneg fun t _ => hpair s t
  have hflip : (∑ s, ∑ t, f t s) = ∑ s, ∑ t, f s t := sum_comm
  simp only [sum_add_distrib] at h
  rw [hflip] at h
  have heq : (P * Q) i k * (P * Q) j l - (P * Q) i l * (P * Q) j k =
      ∑ s, ∑ t, f s t := by
    simp only [Matrix.mul_apply, sum_mul]
    simp only [mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun s _ => sum_congr rfl fun t _ => ?_
    unfold f
    ring
  rw [← sub_nonneg, heq]
  linarith only [h]

private lemma band_minors (P : Mat n) (hn : NN P)
    (hb : ∀ i j : Fin n, i.val + 1 < j.val ∨ j.val + 1 < i.val → P i j = 0)
    (hd : ∀ i, 1 / 2 ≤ P i i) (ho : ∀ i j, i ≠ j → P i j ≤ 1 / 2) : TP P := by
  intro i j k l hij hkl
  by_cases h₁ : i.val + 1 < l.val
  · rw [hb i l (Or.inl h₁), zero_mul]
    exact mul_nonneg (hn i k) (hn j l)
  by_cases h₂ : k.val + 1 < j.val
  · rw [hb j k (Or.inr h₂), mul_zero]
    exact mul_nonneg (hn i k) (hn j l)
  have hki : k = i := by omega
  have hlj : l = j := by omega
  subst k l
  exact mul_le_mul ((ho i j hij.ne).trans (hd i)) ((ho j i hij.ne').trans (hd j))
    (hn j i) (hn i i)

private lemma euler_entry (Q : Mat n) (m : ℕ) (i j : Fin n) :
    euler Q m i j = (if i = j then 1 else 0) + (m : ℝ)⁻¹ * Q i j := by
  simp [euler, Matrix.one_apply]

theorem band_step (Q : Mat n) (hQ : Band Q) :
    ∀ᶠ m in Filter.atTop, NN (euler Q m) ∧ TP (euler Q m) := by
  have hs : ∀ᶠ m : ℕ in atTop, ∀ i j : Fin n, |(m : ℝ)⁻¹ * Q i j| < 1 / 2 := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    have hinv : Tendsto (fun m : ℕ => (m : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have hzero : Tendsto (fun m : ℕ => |(m : ℝ)⁻¹ * Q i j|) atTop (𝓝 0) := by
      simpa using (hinv.mul_const (Q i j)).abs
    exact hzero.eventually (gt_mem_nhds (by norm_num))
  filter_upwards [hs] with m hm
  have hd (i : Fin n) : 1 / 2 ≤ euler Q m i i := by
    rw [euler_entry, ite_eq_left rfl]
    linarith only [(abs_lt.mp (hm i i)).1]
  have hn : NN (euler Q m) := by
    intro i j
    by_cases h : i = j
    · subst j
      exact le_trans (by norm_num) (hd i)
    rw [euler_entry, ite_eq_right h, zero_add]
    exact mul_nonneg (by positivity) (hQ.1 i j h)
  refine ⟨hn, band_minors _ hn ?_ hd ?_⟩
  · intro i j h
    have hne : i ≠ j := by omega
    simp [euler_entry, hne, hQ.2 i j h]
  · intro i j h
    rw [euler_entry, ite_eq_right h, zero_add]
    exact (abs_lt.mp (hm i j)).2.le

private lemma minors_pow (P : Mat n) (hn : NN P) (ht : TP P) (k : ℕ) :
    NN (P ^ k) ∧ TP (P ^ k) := by
  induction k with
  | zero =>
    rw [pow_zero]
    have h1 : NN (1 : Mat n) := by
      intro i j
      rw [Matrix.one_apply]
      exact ite_nonneg zero_le_one le_rfl
    refine ⟨h1, band_minors _ h1 ?_ ?_ ?_⟩
    · intro i j h
      exact Matrix.one_apply_ne (by omega)
    · intro i
      norm_num
    · intro i j h
      norm_num [Matrix.one_apply, h]
  | succ k ih =>
    rw [pow_succ]
    exact ⟨nn_mul _ _ ih.1 hn, tp_mul _ _ ih.2 ht⟩

theorem path_tp (P : Mat n) (hP : PathLimit P) : NN P ∧ TP P := by
  obtain ⟨Q, hQ, hlim⟩ := hP
  have hp : ∀ᶠ m : ℕ in atTop, NN (euler Q m ^ m) ∧ TP (euler Q m ^ m) := by
    filter_upwards [band_step Q hQ] with m hm
    exact minors_pow _ hm.1 hm.2 m
  constructor
  · intro i j
    exact le_of_tendsto_of_tendsto tendsto_const_nhds (hlim i j)
      (hp.mono fun _ hm => hm.1 i j)
  · intro i j k l hij hkl
    exact le_of_tendsto_of_tendsto ((hlim i l).mul (hlim j k)) ((hlim i k).mul (hlim j l))
      (hp.mono fun _ hm => hm.2 i j k l hij hkl)

theorem pair_bound (P : Mat n) (hP : PathLimit P) (v : Fin n → ℝ) (hv : ∀ i, 0 ≤ v i) :
    NN (joint P v) ∧ TP (joint P v) ∧
    (∀ x, 0 ≤ edge (joint P v) x) ∧ LocalBound (edge (joint P v)) := by
  obtain ⟨hn, ht⟩ := path_tp P hP
  let R : Mat n := fun i j => v j * P j i
  have hR : NN R := fun i j => mul_nonneg (hv j) (hn j i)
  have htR : TP R := by
    intro i j k l hij hkl
    calc
      R i l * R j k = v k * v l * (P k j * P l i) := by unfold R; ring
      _ ≤ v k * v l * (P k i * P l j) :=
        mul_le_mul_of_nonneg_left (ht k l i j hkl hij) (mul_nonneg (hv k) (hv l))
      _ = R i k * R j l := by unfold R; ring
  have heq : joint P v = R * P := by
    ext i j
    rw [Matrix.mul_apply]
    rfl
  rw [heq]
  have hn' := nn_mul R P hR hn
  have ht' := tp_mul R P htR ht
  refine ⟨hn', ht', ?_, ?_⟩
  · intro x
    exact ite_nonneg (hn' _ _) (ite_nonneg (mul_nonneg (by norm_num) (hn' _ _)) le_rfl)
  · intro i j l hij hjl
    have hil := hij.trans hjl
    simp [edge, hij, hjl, hil, hij.ne, hjl.ne, hil.ne]
    linarith only [ht' i j j l hij hjl]

end PathAdequacy
