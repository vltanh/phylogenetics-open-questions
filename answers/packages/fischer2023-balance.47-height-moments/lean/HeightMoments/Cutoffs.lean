module

public import HeightMoments.Branching
import all HeightMoments.Defs
import all HeightMoments.Branching

public noncomputable section
namespace HeightMoments
open scoped BigOperators

theorem cdf_fork (M : Model) (k h : ℕ) :
    cdf M (k+2) (h+1) = ∑ i ∈ Finset.Ico 1 (k+2),
      split M (k+2) i * (cdf M i h * cdf M (k+2-i) h) := by
  conv_lhs => unfold cdf; rw [average_fork]
  apply Finset.sum_congr rfl
  intro i hi
  have hb := Finset.mem_Ico.mp hi
  congr 1
  have inner (l : Tree) : (average M (k+2-i) (fun r =>
      if (l.fork r).height ≤ h+1 then 1 else 0)) =
        cdf M (k+2-i) h * (if l.height ≤ h then 1 else 0) := by
    by_cases hl : l.height ≤ h
    · have hf : (fun r : Tree => if (l.fork r).height ≤ h+1 then (1 : ℚ) else 0) =
          (fun r => if r.height ≤ h then 1 else 0) := by
        funext r
        have he : (l.fork r).height ≤ h+1 ↔ r.height ≤ h := by
          simp only [Tree.height]
          rw [show 1+max l.height r.height ≤ h+1 ↔ max l.height r.height ≤ h by omega,
            max_le_iff]
          simp [hl]
        simp only [he]
      rw [hf]
      simp [cdf,hl]
    · have hf : (fun r : Tree => if (l.fork r).height ≤ h+1 then (1 : ℚ) else 0) =
          (fun _ => 0) := by
        funext r
        have he : ¬ (l.fork r).height ≤ h+1 := by
          simp only [Tree.height]
          have hm := le_max_left l.height r.height
          omega
        simp [he]
      rw [hf, average_const M _ (by omega)]
      simp [hl]
  simp_rw [inner]
  rw [average_mul]
  change cdf M (k+2-i) h * cdf M i h = _
  exact mul_comm _ _

private theorem roots_as_range (k : ℕ) (g : ℕ → ℚ) :
    (∑ i ∈ Finset.Ico 1 (k+2), g i) = ∑ i ∈ Finset.range (k+1), g (i+1) := by
  rw [← sum_root_sizes k g]
  exact Fin.sum_univ_eq_sum_range (fun i => g (i+1)) (k+1)

theorem cat_pos (k : ℕ) : 0 < cat k := by
  have ht := total_pos .uniform (show 0<k+1 by omega)
  rwa [uniform_total, ← cat_eq] at ht

theorem published_cutoff (M : Model) (h k : ℕ) :
    cutoff M (h+1) (k+1) =
      (∑ i ∈ Finset.range (k+1), cutoff M h i * cutoff M h (k-i)) /
      (if M = .yule then (k+1 : ℚ) else 1) := by
  cases M with
  | yule =>
    simp only [cutoff, show Model.yule ≠ Model.uniform by decide, if_true, if_false, one_mul]
    rw [cdf_fork, roots_as_range, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i hi
    have hi' := Finset.mem_range.mp hi
    have hchild : k+2-(i+1) = k-i+1 := by omega
    simp only [split, hchild, show k+2-1=k+1 by omega, Nat.cast_add, Nat.cast_one]
    ring
  | uniform =>
    simp only [cutoff, show Model.uniform ≠ Model.yule by decide, if_true, if_false, div_one]
    rw [cdf_fork, roots_as_range, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    have hi' := Finset.mem_range.mp hi
    have hchild : k+2-(i+1) = k-i+1 := by omega
    have hk : (cat (k+1) : ℚ) ≠ 0 := by exact_mod_cast (cat_pos (k+1)).ne'
    simp only [split, hchild, show k+2-(i+1)-1=k-i by omega,
      show k+2-1=k+1 by omega, Nat.add_sub_cancel]
    field_simp
    <;> ring

theorem common_denominator (N k h : ℕ) (hk : k < N) :
    ∃ a : ℕ, (a : ℚ) = (N-1).factorial * cutoff .yule h k := by
  let a : ℕ := ∑ t ∈ allTrees (k+1), if t.height ≤ h then t.weight .yule else 0
  have ha : cutoff .yule h k = (a : ℚ)/(k.factorial : ℚ) := by
    simp only [cutoff, show Model.yule ≠ Model.uniform by decide, if_false, one_mul, cdf,
      average, yule_total]
    congr 1
    unfold a
    push_cast
    exact Finset.sum_congr rfl (fun t _ => by by_cases hh : t.height≤h <;> simp [hh])
  obtain ⟨m,hm⟩ := Nat.factorial_dvd_factorial (show k≤N-1 by omega)
  have hn : (k.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  refine ⟨a*m,?_⟩
  rw [ha,hm]
  push_cast
  field_simp
  <;> ring

end HeightMoments
