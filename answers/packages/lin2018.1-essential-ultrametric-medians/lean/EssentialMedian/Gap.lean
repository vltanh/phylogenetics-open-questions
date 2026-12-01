module

public import EssentialMedian.Metric

import Mathlib.Tactic.Linarith

@[expose] public section

namespace EssentialMedian
variable {E I : Type*} [Fintype E] [Nonempty E] [Fintype I] [DecidableEq I]

/-- A global linear error bound, valid for every ambient candidate, not just ultrametrics. -/
theorem partition_gap (u x : E → ℝ) (label : E → I) (hs : Function.Surjective label)
    (hcard : 3 ≤ Fintype.card I) (ε : ℝ) :
    (Fintype.card I : ℝ) * ε + tropicalDist x u ≤ cost (blockSample u label ε) x := by
  classical
  let z : E → ℝ := fun e => x e - u e
  obtain ⟨lo, _, hlo⟩ := Finset.exists_min_image (Finset.univ : Finset E) z Finset.univ_nonempty
  obtain ⟨hi, _, hhi⟩ := Finset.exists_max_image (Finset.univ : Finset E) z Finset.univ_nonempty
  have hmin : ∀ e, z lo ≤ z e := fun e => hlo e (Finset.mem_univ e)
  have hmax : ∀ e, z e ≤ z hi := fun e => hhi e (Finset.mem_univ e)
  have hrange : tropicalDist x u = z hi - z lo := by
    apply le_antisymm
    · exact dist_le x u (z lo) (z hi) hmin hmax
    · exact pair_le_dist x u hi lo
  let b := label lo
  let a := label hi
  obtain ⟨t, htb, hta⟩ := exists_third hcard b a
  obtain ⟨r, hr⟩ := hs t
  have hbase (i : I) (hib : i ≠ b) : ε ≤ tropicalDist x (blockSample u label ε i) := by
    obtain ⟨q, hq⟩ := hs i
    have h := block_pair_lower u x label ε hq (show label lo = b from rfl) hib
    have hqmin := hmin q
    change z lo ≤ x q - u q at hqmin
    dsimp [z] at hqmin
    linarith
  by_cases hab : a = b
  · have hb := block_pair_lower u x label ε (show label hi = b from hab) hr (Ne.symm htb)
    have ht := block_pair_lower u x label ε hr (show label lo = b from rfl) htb
    have hbound (i : I) :
        ε + (if i = b then z hi - z r else 0) +
          (if i = t then z r - z lo else 0) ≤ tropicalDist x (blockSample u label ε i) := by
      by_cases hib : i = b
      · subst i
        simp only [ite_true, if_neg (Ne.symm htb), add_zero]
        dsimp [z] at *
        linarith
      · by_cases hit : i = t
        · subst i
          simp only [if_neg htb, ite_true, add_zero]
          dsimp [z] at *
          linarith
        · simp only [if_neg hib, if_neg hit, add_zero]
          exact hbase i hib
    have hsum := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset I)) => hbound i)
    simp only [Finset.sum_add_distrib] at hsum
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hsum
    rw [hrange]
    unfold cost
    linarith
  · have hb := block_pair_lower u x label ε (show label lo = b from rfl) hr (Ne.symm htb)
    have ht := block_pair_lower u x label ε hr (show label lo = b from rfl) htb
    have ha := block_pair_lower u x label ε (show label hi = a from rfl)
      (show label lo = b from rfl) hab
    have hbound (i : I) :
        ε + (if i = b then z lo - z r else 0) +
          (if i = t then z r - z lo else 0) +
          (if i = a then z hi - z lo else 0) ≤ tropicalDist x (blockSample u label ε i) := by
      by_cases hib : i = b
      · subst i
        simp only [ite_true, if_neg (Ne.symm htb), if_neg (Ne.symm hab), add_zero]
        dsimp [z] at *
        linarith
      · by_cases hit : i = t
        · subst i
          simp only [if_neg htb, ite_true, if_neg hta, add_zero]
          dsimp [z] at *
          linarith
        · by_cases hia : i = a
          · subst i
            simp only [if_neg hab, if_neg (Ne.symm hta), ite_true, add_zero]
            dsimp [z] at *
            linarith
          · simp only [if_neg hib, if_neg hit, if_neg hia, add_zero]
            exact hbase i hib
    have hsum := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset I)) => hbound i)
    simp only [Finset.sum_add_distrib] at hsum
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hsum
    rw [hrange]
    unfold cost
    linarith

lemma center_cost (u : E → ℝ) (label : E → I) (hs : Function.Surjective label)
    (hcard : 3 ≤ Fintype.card I) {ε : ℝ} (hε : 0 ≤ ε) :
    cost (blockSample u label ε) u = (Fintype.card I : ℝ) * ε := by
  unfold cost
  simp_rw [center_distance u label hs hcard hε]
  simp

/-- The center is the unique ambient Fermat--Weber point, modulo constant shifts. -/
theorem partition_median_iff (u x : E → ℝ) (label : E → I)
    (hs : Function.Surjective label) (hcard : 3 ≤ Fintype.card I)
    {ε : ℝ} (hε : 0 ≤ ε) :
    IsMedian (blockSample u label ε) x ↔ ProjectivelyEqual x u := by
  constructor
  · intro hx
    have h := hx u
    rw [center_cost u label hs hcard hε] at h
    have hg := partition_gap u x label hs hcard ε
    exact (dist_zero_iff x u).mp (by linarith [dist_nonneg x u])
  · rintro ⟨c, hc⟩
    have hzero : tropicalDist x u = 0 := (dist_zero_iff x u).mpr ⟨c,hc⟩
    have hzero' : tropicalDist u x = 0 := by rw [dist_symm, hzero]
    have heq : ∀ i, tropicalDist x (blockSample u label ε i) =
        tropicalDist u (blockSample u label ε i) := by
      intro i
      have h₁ := dist_triangle x u (blockSample u label ε i)
      have h₂ := dist_triangle u x (blockSample u label ε i)
      rw [hzero] at h₁
      rw [hzero'] at h₂
      linarith
    have heqcost : cost (blockSample u label ε) x = cost (blockSample u label ε) u := by
      unfold cost
      simp_rw [heq]
    intro y
    rw [heqcost, center_cost u label hs hcard hε]
    have hg := partition_gap u y label hs hcard ε
    linarith [dist_nonneg y u]

end EssentialMedian
