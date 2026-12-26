module

public import BandGibbs.Forward

@[expose] public section

noncomputable section

open scoped BigOperators

namespace BandGibbsChallenge

open Classical

section

variable {V : Type} [Fintype V] {m : ℕ} (G : PrefixGraph V m) (B : Band V m)

private def everywhere : Band V m := fun _ _ => True

private def excess (k : Fin (m + 1)) (v : V) : ℝ :=
  bandForward G everywhere k v - bandForward G B k v

private def exitsInto (i : Fin m) (v : V) : ℝ :=
  ∑ u, if B i.castSucc u ∧ ¬ B i.succ v then
    bandForward G B i.castSucc u * G.edge i u v else 0

private theorem weight_nonneg (hG : BoundedRows G) (k : Fin (m + 1)) (p : Path V k.val) :
    0 ≤ prefixProduct G k p :=
  Finset.prod_nonneg (fun _ _ => hG.1 _ _ _)

private theorem forward_nonneg (hG : BoundedRows G) (k : Fin (m + 1)) (v : V) :
    0 ≤ bandForward G B k v := by
  unfold bandForward
  apply Finset.sum_nonneg
  intro p _
  split_ifs <;> simp [weight_nonneg G hG]

private theorem excess_nonneg (hG : BoundedRows G) (k : Fin (m + 1)) (v : V) :
    0 ≤ excess G B k v := by
  apply sub_nonneg.mpr
  unfold bandForward
  apply Finset.sum_le_sum
  intro p _
  by_cases h : p 0 = G.start ∧ p (Fin.last k.val) = v
  · have hall : PrefixInside (everywhere : Band V m) k p := fun _ => trivial
    by_cases hb : PrefixInside B k p
    · simp [h.1, h.2, hb, hall]
    · simpa [h.1, h.2, hb, hall] using weight_nonneg G hG k p
  · have hnone (D : Band V m) : ¬ (p 0 = G.start ∧ p (Fin.last k.val) = v ∧ PrefixInside D k p) :=
      fun hh => h ⟨hh.1, hh.2.1⟩
    simp only [hnone, ite_false, le_refl]

private theorem forward_vanishes (k : Fin (m + 1)) (u : V) (h : ¬ B k u) :
    bandForward G B k u = 0 := by
  unfold bandForward
  apply Finset.sum_eq_zero
  intro p _
  have hnone : ¬ (p 0 = G.start ∧ p (Fin.last k.val) = u ∧ PrefixInside B k p) := by
    intro hp
    apply h
    have hb := hp.2.2 (Fin.last k.val)
    have hk : (⟨(Fin.last k.val).val, by omega⟩ : Fin (m + 1)) = k := Fin.ext rfl
    rwa [hk, hp.2.1] at hb
  simp [hnone]

private theorem excess_step (i : Fin m) (v : V) :
    excess G B i.succ v =
      (∑ u, excess G B i.castSucc u * G.edge i u v) + exitsInto G B i v := by
  simp only [excess, exitsInto, band_forward_step, everywhere, sub_mul,
    Finset.sum_sub_distrib]
  by_cases hv : B i.succ v
  · simp [hv]
  · have he :
        (∑ u, if B i.castSucc u ∧ ¬ B i.succ v then
             bandForward G B i.castSucc u * G.edge i u v else 0) =
        ∑ u, bandForward G B i.castSucc u * G.edge i u v := by
      apply Finset.sum_congr rfl
      intro u _
      by_cases hu : B i.castSucc u
      · simp [hu, hv]
      · simp [hu, forward_vanishes G B i.castSucc u hu]
    rw [he]
    simp [hv]

private theorem excess_total_step (hG : BoundedRows G) (i : Fin m) :
    (∑ v, excess G B i.succ v) ≤ (∑ u, excess G B i.castSucc u) + ∑ v, exitsInto G B i v := by
  simp_rw [excess_step, Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  apply add_le_add_left
  simp_rw [← Finset.mul_sum]
  exact Finset.sum_le_sum (fun u _ =>
    mul_le_of_le_one_right (excess_nonneg G B hG i.castSucc u) (hG.2 i u))

end

theorem first_exit_upper {V : Type} [Fintype V] {m : ℕ}
    (G : PrefixGraph V m) (B : Band V m) (hG : BoundedRows G) (hstart : B 0 G.start) :
    0 ≤ total G - insideMass G B ∧ total G - insideMass G B ≤ exitBound G B := by
  have hzero (v : V) : excess G B 0 v = 0 := by
    simp only [excess, band_forward_zero]
    by_cases h : G.start = v
    · subst v
      simp [hstart, everywhere]
    · simp [h]
  let before (k : Fin (m + 1)) := (Finset.univ : Finset (Fin m)).filter (fun i => i.val < k.val)
  let atExit (i : Fin m) := ∑ v, exitsInto G B i v
  have hsum (k : Fin (m + 1)) : (∑ v, excess G B k v) ≤ ∑ i ∈ before k, atExit i := by
    induction k using Fin.induction with
    | zero =>
      simp [hzero, before]
    | succ i ih =>
      have hset : before i.succ = insert i (before i.castSucc) := by
        ext j
        have hEq : j = i ↔ j.val = i.val := Fin.val_inj.symm
        simp only [before, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_succ,
          Finset.mem_insert, Fin.val_castSucc, hEq]
        omega
      have hnot : i ∉ before i.castSucc := by simp [before]
      rw [hset, Finset.sum_insert hnot]
      have h := (excess_total_step G B hG i).trans (add_le_add_left ih (atExit i))
      simpa [add_comm] using h
  have full : total G = insideMass G (everywhere : Band V m) := by
    simp [total, insideMass, Inside, everywhere]
  have term :
      total G - insideMass G B =
        ∑ v, if G.accepts v then excess G B (Fin.last m) v else 0 := by
    rw [full, terminal_band_forward, terminal_band_forward, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro v _
    by_cases hv : G.accepts v <;> simp [hv, excess]
  constructor
  · rw [term]
    exact Finset.sum_nonneg (by
      intro v _
      split_ifs <;> simp [excess_nonneg G B hG])
  · rw [term]
    calc
      _ ≤ ∑ v, excess G B (Fin.last m) v := Finset.sum_le_sum (by
        intro v _
        split_ifs <;> simp [excess_nonneg G B hG])
      _ ≤ ∑ i ∈ before (Fin.last m), atExit i := hsum _
      _ = exitBound G B := by
        have he : before (Fin.last m) = Finset.univ := by
          ext i
          simp [before]
        rw [he]
        unfold exitBound
        simp only [atExit, exitsInto]
        apply Finset.sum_congr rfl
        intro i _
        exact Finset.sum_comm

theorem early_threshold_below_posterior {V : Type} [Fintype V] {m : ℕ}
    (G : PrefixGraph V m) (B : Band V m) (hG : BoundedRows G) (hstart : B 0 G.start)
    (hZ : 0 < total G) :
    0 ≤ earlyProbability G B ∧ earlyProbability G B ≤ insideMass G B / total G := by
  have hBand : 0 ≤ insideMass G B := by
    rw [terminal_band_forward]
    apply Finset.sum_nonneg
    intro v _
    split_ifs <;> simp [forward_nonneg G B hG]
  have h := first_exit_upper G B hG hstart
  have hpos : 0 < insideMass G B + exitBound G B := by linarith [h.2]
  unfold earlyProbability earlyThreshold
  split_ifs with hi
  · exact ⟨div_nonneg hBand hpos.le, div_le_div_of_nonneg_left hBand hZ (by linarith [h.2])⟩
  · exact ⟨le_rfl, div_nonneg hBand hZ.le⟩

end BandGibbsChallenge
