module

public import CriticalCensus.Fourth

@[expose] public noncomputable section

namespace CriticalCensus

open MeasureTheory

private theorem coordinate_bounds {d H b h : ℕ} {F : Family d} (hp : independent F b H)
    (hh : H ≤ h) {Q : Fin (d+1) → Block d} (hQ : ∀ j, describes (Q j) F h [j])
    {s K : ℝ} (hK : 0 < K) (hb : ∀ j i,
      coordMoment (Q j) s i 2 ≤ K ∧ coordMoment (Q j) s i 4 ≤ K)
    {xs : Level (d+1)} {P : Block d} (hP : describes P F h xs) (i : Fin d) :
    coordMoment P s i 2 ≤ xs.length * K ∧
    coordMoment P s i 4 ≤ (xs.length : ℝ)^2 * (K + 3*K^2) := by
  induction xs generalizing P with
  | nil =>
    have hnil (f) : P.avg f = f [] := (hP f).symm.trans ((hp h hh).1 f)
    simp [coordMoment, hnil, fluctuation, blockCenter]
  | cons j xs ih =>
    obtain ⟨R, hR⟩ := finite_representation hp hh xs
    change describes P F h ([j] ++ xs) at hP
    obtain ⟨h₂, h₄⟩ := fourth_expansion hp hh hP (hQ j) hR s i
    obtain ⟨hj₂, hj₄⟩ := hb j i
    obtain ⟨hr₂, hr₄⟩ := ih hR
    have hn : 0 ≤ coordMoment R s i 2 := by
      unfold coordMoment
      exact (R.avg_const 0).symm.le.trans (R.avg_mono fun _ _ => sq_nonneg _)
    rw [h₂, h₄, List.length_cons, Nat.cast_succ]
    constructor
    · exact (add_le_add hj₂ hr₂).trans_eq (by ring)
    · have hm := mul_le_mul
        (mul_le_mul_of_nonneg_left hj₂ (by norm_num : (0:ℝ) ≤ 6)) hr₂ hn (by positivity)
      refine (add_le_add (add_le_add hj₄ hm) hr₄).trans ?_
      rw [← sub_nonneg]
      ring_nf
      positivity

private theorem norm_fourth {d : ℕ} (v : Vec d) : ‖v‖^4 ≤ ∑ i, (v i)^4 := by
  rcases isEmpty_or_nonempty (Fin d) with he | hn
  · have hv : v = 0 := Subsingleton.elim _ _
    simp [hv]
  obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image Finset.univ (fun j => ‖v j‖)
    Finset.univ_nonempty
  have hle : ‖v‖ ≤ ‖v i‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    fun j => hmax j (Finset.mem_univ _)
  refine (pow_le_pow_left₀ (norm_nonneg _) hle 4).trans ?_
  rw [Real.norm_eq_abs, (show Even (4 : ℕ) by decide).pow_abs]
  exact Finset.single_le_sum (f := fun j => (v j)^4) (fun _ _ => by positivity) hi

theorem fourth_bound {d H b h : ℕ} {F : Family d} (hp : independent F b H)
    (hh : H ≤ h) (s : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (xs : Level (d+1)) (P : Block d), describes P F h xs →
      P.avg (fun y => ‖fluctuation s P y‖^4) ≤ (xs.length:ℝ)^2 * C := by
  choose Q hQ using fun j : Fin (d+1) => finite_representation hp hh [j]
  let B := fun p : Fin (d+1) × Fin d =>
    max (coordMoment (Q p.1) s p.2 2) (coordMoment (Q p.1) s p.2 4)
  obtain ⟨M, hM⟩ := (Set.finite_range B).bddAbove
  let K := |M| + 1
  have hK : 0 < K := by unfold K; positivity
  have hb (j i) : coordMoment (Q j) s i 2 ≤ K ∧ coordMoment (Q j) s i 4 ≤ K :=
    max_le_iff.mp ((hM (Set.mem_range_self (j, i))).trans
      ((le_abs_self M).trans (le_add_of_nonneg_right zero_le_one)))
  refine ⟨d * (K + 3*K^2) + 1, by positivity, fun xs P hP => ?_⟩
  calc
    _ ≤ P.avg (fun y => ∑ i, (fluctuation s P y i)^4) :=
      P.avg_mono fun y _ => norm_fourth _
    _ = ∑ i, coordMoment P s i 4 := by
      simp only [coordMoment, FinLaw.avg, Finset.mul_sum]
      rw [Finset.sum_comm]
    _ ≤ ∑ _i : Fin d, (xs.length : ℝ)^2 * (K + 3*K^2) :=
      Finset.sum_le_sum fun i _ => (coordinate_bounds hp hh hQ hK hb hP i).2
    _ = (xs.length : ℝ)^2 * (d * (K + 3*K^2)) := by simp [mul_left_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (sq_nonneg _)

end CriticalCensus
