module

public import NNISPRGap.Trial

@[expose] public noncomputable section

namespace NNISPRGap

open Finset

open scoped Classical

theorem optimizer_bound {E X R : Type} [Fintype E] [Fintype R] {n N : ℕ} {D : Classes X R}
    (q : Scale n) (hr : Fintype.card R ≤ 2*n) (hm : Fintype.card E ≤ 2*n) (hN : 0 < N)
    {d : Fin N → X} (hd : good D q d) {f : Report E X} (hf : regular n D f)
    {a : E → ℝ} (ha : legal a) (h : likelihood f d a = peak f d) (i : E) :
    a i ≤ q.T := by
  have hp (x : X) : 0 ≤ site f a x :=
    sum_nonneg fun z _ => ite_nonneg ((assignment_law ha).1 z) le_rfl
  have hh : Real.exp (-128 * (n:ℝ)^2 * gap q N) ≤ Real.exp ((N:ℝ) * (-a i)) := by
    calc
      _ ≤ peak f d := trial_peak q hr hm hd hf
      _ = likelihood f d a := h.symm
      _ ≤ ∏ _ : Fin N, Real.exp (-a i) := by
        refine prod_le_prod₀ (fun j _ => hp (d j)) fun j _ => ?_
        refine (edge_bound ha hf.1 (d j) i).trans ?_
        linarith only [Real.add_one_le_exp (-a i)]
      _ = _ := by rw [prod_const, card_univ, Fintype.card_fin, Real.exp_natCast_mul]
  rw [Real.exp_le_exp, gap] at hh
  refine le_trans ?_ q.ceiling
  apply le_of_mul_le_mul_left _ (show 0 < (N:ℝ) by positivity)
  linarith only [hh]

/-- **Lemma 5** (`lem:fit`). Restriction of profile fits to the small positive cube. -/
theorem floored_peak {E X R : Type} [Fintype E] [Fintype R] {n N : ℕ} {D : Classes X R}
    (q : Scale n) (hr : Fintype.card R ≤ 2*n) (hm : Fintype.card E ≤ 2*n) (hN : 0 < N)
    {d : Fin N → X} (hd : good D q d) {f : Report E X} (hf : regular n D f) :
    ∃ a : E → ℝ, shortFit q a ∧ (∀ i, a i ≤ q.T) ∧
      Real.exp (-4*(N:ℝ)*q.s) * peak f d ≤ likelihood f d a := by
  obtain ⟨a, ha, hmax⟩ := (profile_max f d).1
  obtain ⟨_, _, ht, _, hs, _⟩ := scale_bounds q
  have hδ : q.δ ∈ Set.Icc (0:ℝ) (3/4) := ⟨q.dpos.le, by linarith only [q.ds, hs]⟩
  obtain ⟨hb, hcomp⟩ := floor_legal ha hδ
  have htop (i : E) : floorAt a q.δ i ≤ q.T :=
    max_le (optimizer_bound q hr hm hN hd hf ha hmax i) (q.ds.trans q.st)
  have hm' : (Fintype.card E:ℝ) ≤ 2 * (n:ℝ) := by exact_mod_cast hm
  have htot : total (floorAt a q.δ) ≤ q.H := by
    calc
      _ ≤ ∑ _ : E, q.T := sum_le_sum fun i _ => htop i
      _ ≤ 4 * (n:ℝ) * q.T := by
        rw [sum_const, card_univ, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right
          (by linarith only [hm', Nat.cast_nonneg (α := ℝ) n]) ht.le
      _ ≤ _ := q.th
  refine ⟨floorAt a q.δ, ⟨hb, fun i => le_max_right _ _, htot⟩, htop, ?_⟩
  have hmd : (Fintype.card E:ℝ) * q.δ ≤ 2 * q.s := by
    linarith only [q.floor, mul_le_mul_of_nonneg_right hm' q.dpos.le]
  have he : Real.exp (-4 * (N:ℝ) * q.s) ≤ (1-q.δ)^(Fintype.card E * N) := by
    calc
      _ ≤ Real.exp ((↑(Fintype.card E * N):ℝ) * (-2 * q.δ)) := by
        rw [Real.exp_le_exp, Nat.cast_mul]
        linarith only [mul_le_mul_of_nonneg_left hmd (Nat.cast_nonneg (α := ℝ) N)]
      _ = Real.exp (-2 * q.δ)^(Fintype.card E * N) := Real.exp_natCast_mul _ _
      _ ≤ _ := pow_le_pow_left₀ (Real.exp_nonneg _)
        (exp_loss ⟨q.dpos.le, by linarith only [q.ds, hs]⟩) _
  have hp : 0 ≤ peak f d := (Real.exp_nonneg _).trans (trial_peak q hr hm hd hf)
  refine (mul_le_mul_of_nonneg_right he hp).trans ?_
  rw [← hmax]
  exact compare_fit ha f d (by linarith only [hδ.2]) hcomp

end NNISPRGap
