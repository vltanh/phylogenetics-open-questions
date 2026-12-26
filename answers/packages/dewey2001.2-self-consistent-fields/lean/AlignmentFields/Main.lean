module

public import AlignmentFields.Defs

@[expose] public section

open AlignmentFields
open scoped BigOperators

namespace AlignmentFieldsChallenge

theorem expected_score_change {A : Type*} [Fintype A] (p q score : A → ℝ)
    (hp : ∑ a, p a = 1) (hq : ∑ a, q a = 1)
    (lo hi : ℝ) (bounds : ∀ a, lo ≤ score a ∧ score a ≤ hi) :
    |(∑ a, p a * score a) - ∑ a, q a * score a| ≤
      (hi - lo) * ((∑ a, |p a - q a|) / 2) := by
  let mid := (lo + hi) / 2
  have hcenter : (∑ a, p a * score a) - ∑ a, q a * score a =
      ∑ a, (p a - q a) * (score a - mid) := by
    simp only [sub_mul, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hp, hq]
    ring
  rw [hcenter]
  calc
    _ ≤ ∑ a, |(p a - q a) * (score a - mid)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ a, ((hi - lo) / 2) * |p a - q a| := by
      apply Finset.sum_le_sum
      intro a _
      obtain ⟨ha, hb⟩ := bounds a
      have hm : |score a - mid| ≤ (hi - lo) / 2 := by
        apply abs_le.mpr
        dsimp [mid]
        constructor <;> linarith
      rw [abs_mul, mul_comm]
      gcongr
    _ = _ := by rw [← Finset.mul_sum]; ring

private theorem expected_score_oscillation {A : Type*} [Fintype A] (p q score : A → ℝ)
    (hp : ∑ a, p a = 1) (hq : ∑ a, q a = 1)
    (d : ℝ) (bounds : ∀ a b, |score a - score b| ≤ d) :
    |(∑ a, p a * score a) - ∑ a, q a * score a| ≤ d * ((∑ a, |p a - q a|) / 2) := by
  classical
  have hn : (Finset.univ.image score).Nonempty := by
    by_contra! h
    have hu : (Finset.univ : Finset A) = ∅ := Finset.image_eq_empty.mp h
    rw [hu, Finset.sum_empty] at hp
    norm_num at hp
  let lo := (Finset.univ.image score).min' hn
  let hi := (Finset.univ.image score).max' hn
  have hbounds (a : A) : lo ≤ score a ∧ score a ≤ hi := by
    have ha : score a ∈ Finset.univ.image score := Finset.mem_image_of_mem _ (Finset.mem_univ a)
    exact ⟨Finset.min'_le _ _ ha, Finset.le_max' _ _ ha⟩
  have hspan : hi - lo ≤ d := by
    obtain ⟨a, _, ha⟩ := Finset.mem_image.mp (Finset.max'_mem _ hn)
    obtain ⟨b, _, hb⟩ := Finset.mem_image.mp (Finset.min'_mem _ hn)
    have hd := le_trans (le_abs_self _) (bounds a b)
    simpa only [ha, hb] using hd
  refine (expected_score_change p q score hp hq lo hi hbounds).trans ?_
  exact mul_le_mul_of_nonneg_right hspan (by positivity)

theorem log_field_change {r m : ℕ} {n : Fin r → ℕ} (w : Scores r)
    (q q' : RowLaws m n) (i : Fin r) (p : RowPath m n i)
    (d : Fin r → Fin r → Fin m → ℝ) (hd : oscillatorBounds (n := n) w d) :
    |logField w q i p - logField w q' i p| ≤
      ∑ j ∈ Finset.univ.erase i, (∑ s, d i j s) * totalVariation q q' j := by
  have hterm (s : Fin m) (j : Fin r) (hij : i ≠ j) :
      |(∑ z : RowPath m n j, q.prob j z * interaction w i j (slotValue p s) (slotValue z s)) -
        ∑ z : RowPath m n j, q'.prob j z * interaction w i j (slotValue p s) (slotValue z s)| ≤
      d i j s * totalVariation q q' j :=
    expected_score_oscillation _ _ _ (q.total j) (q'.total j) _
      (fun a b => hd.2 i j s (slotValue p s) (slotValue p s) (slotValue a s) (slotValue b s) hij)
  unfold logField
  simp only [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ s : Fin m, ∑ j ∈ Finset.univ.erase i, d i j s * totalVariation q q' j := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ => ?_)
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj => ?_)
      simpa only [Finset.sum_sub_distrib] using hterm s j (Finset.ne_of_mem_erase hj).symm
    _ = _ := by rw [Finset.sum_comm]; simp only [Finset.sum_mul]

theorem log_field_change_oscillation {r m : ℕ} {n : Fin r → ℕ} (w : Scores r)
    (q q' : RowLaws m n) (i : Fin r) (p p' : RowPath m n i)
    (d : Fin r → Fin r → Fin m → ℝ) (hd : oscillatorBounds (n := n) w d) :
    |(logField w q i p - logField w q' i p) -
      (logField w q i p' - logField w q' i p')| ≤
      2 * ∑ j ∈ Finset.univ.erase i, (∑ s, d i j s) * totalVariation q q' j := by
  have hp := log_field_change w q q' i p d hd
  have hp' := log_field_change w q q' i p' d hd
  have htriangle (a b : ℝ) : |a - b| ≤ |a| + |b| := by
    simpa only [sub_eq_add_neg, abs_neg] using abs_add_le a (-b)
  exact (htriangle _ _).trans (by linarith)


private theorem pair_match_pos {r : ℕ} (w : Scores r) (i j : Fin (r + 1)) (p : PairPath) :
    0 < matchProduct w i j p := by
  unfold matchProduct
  refine List.prod_pos ?_
  intro factor hf
  obtain ⟨k, _, rfl⟩ := List.mem_map.mp hf
  split
  · exact w.match_pos _ _ _ _
  · norm_num

private theorem pair_gap_pos {r : ℕ} (w : Scores r) (i j : Fin (r + 1)) (p : PairPath) :
    0 < gapProduct w i j p := by
  unfold gapProduct
  refine List.prod_pos ?_
  intro factor hf
  obtain ⟨k, _, rfl⟩ := List.mem_map.mp hf
  dsimp
  split
  · exact w.gap_pos _ _ _ _ _ _
  · norm_num

theorem logarithmic_row_gain {r m : ℕ} {n : Fin r → ℕ} (w : Scores r)
    (q q' : RowLaws m n) (i : Fin r)
    (hupdate : q'.prob i = normalize (logUnnormalized w q) i) :
    (∑ p, q'.prob i p * (Real.log (centerWeight w p) + logField w q i p -
        Real.log (q'.prob i p))) -
      (∑ p, q.prob i p * (Real.log (centerWeight w p) + logField w q i p -
        Real.log (q.prob i p))) =
      ∑ p, q.prob i p * (Real.log (q.prob i p) - Real.log (q'.prob i p)) := by
  let weight := logUnnormalized w q i
  let z := ∑ p, weight p
  have hcenter (p : RowPath m n i) : 0 < centerWeight w p := mul_pos
    (pair_match_pos w 0 i.succ p.val) (pair_gap_pos w 0 i.succ p.val)
  have hw (p : RowPath m n i) : 0 < weight p := mul_pos (hcenter p) (Real.exp_pos _)
  have hz : 0 < z := by
    classical
    have hn : (Finset.univ : Finset (RowPath m n i)).Nonempty := by
      by_contra! h
      have htotal := q.total i
      rw [h, Finset.sum_empty] at htotal
      norm_num at htotal
    exact Finset.sum_pos (fun p _ => hw p) hn
  have hlog (p : RowPath m n i) : Real.log (centerWeight w p) + logField w q i p =
      Real.log (q'.prob i p) + Real.log z := by
    rw [hupdate]
    change _ = Real.log (weight p / z) + Real.log z
    rw [Real.log_div (hw p).ne' hz.ne', sub_add_cancel]
    change _ = Real.log (centerWeight w p * Real.exp (logField w q i p))
    rw [Real.log_mul (hcenter p).ne' (Real.exp_pos _).ne', Real.log_exp]
  simp_rw [hlog, add_sub_cancel_left, ← Finset.sum_mul]
  rw [q'.total i, one_mul]
  have hs :
      (∑ p, q.prob i p * (Real.log (q'.prob i p) + Real.log z - Real.log (q.prob i p))) =
        Real.log z - ∑ p, q.prob i p * (Real.log (q.prob i p) - Real.log (q'.prob i p)) := by
    simp only [mul_sub, mul_add, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.sum_mul, q.total i, one_mul]
    ring
  rw [hs, sub_sub_cancel]

theorem arithmetic_slot_change {r m : ℕ} {n : Fin r → ℕ} (hr : 0 < r)
    (w : Scores r) (q q' : RowLaws m n) (i : Fin r) (s : Fin m) (x : Fin (n i))
    (lo hi : ℝ) (bounds : ∀ j y, i ≠ j →
      lo ≤ Real.exp (interaction (n := n) w i j (some x) y) ∧
      Real.exp (interaction (n := n) w i j (some x) y) ≤ hi) :
    |arithSlot w q i s x - arithSlot w q' i s x| ≤
      ((hi - lo) * ∑ j ∈ Finset.univ.erase i, totalVariation q q' j) / (r : ℝ) := by
  have hterm (j : Fin r) (hj : j ∈ Finset.univ.erase i) :=
    expected_score_change (q.prob j) (q'.prob j)
      (fun p => Real.exp (interaction w i j (some x) (slotValue p s)))
      (q.total j) (q'.total j) lo hi (fun p => bounds j (slotValue p s)
        (Finset.ne_of_mem_erase hj).symm)
  unfold arithSlot
  rw [← sub_div, add_sub_add_left_eq_sub, abs_div, abs_of_nonneg (show (0 : ℝ) ≤ r by positivity)]
  apply div_le_div_of_nonneg_right _ (by exact_mod_cast hr.le)
  simp only [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj => ?_)
  simpa only [Finset.sum_sub_distrib, totalVariation] using hterm j hj

end AlignmentFieldsChallenge
