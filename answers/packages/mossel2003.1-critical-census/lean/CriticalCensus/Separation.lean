module

public import CriticalCensus.Truncation
public import CriticalCensus.GrowingMode
public import CriticalCensus.Observable

@[expose] public noncomputable section

namespace CriticalCensus

open MeasureTheory

theorem bounded_second {q b : ℕ} {M : Channel q} {r K : ℝ} (hb : 2 ≤ b)
    (hM : Stochastic M) (hr : 0 < r) (hbr : 1 < (b:ℝ)*r) (hK : 0 < K)
    (u : Vec q) (hm : ∀ n : ℕ, ∀ a, ((M^n).mulVec u a)^2 ≤ r^n * K) :
    ∃ C : ℝ, 0 < C ∧ ∀ n i, second b M u n i ≤ r^n * C := by
  have hb' : 1 < (b:ℝ) := by exact_mod_cast (show 1 < b by omega)
  have hgap : 0 < (b:ℝ)*r - 1 := sub_pos.mpr hbr
  let C := K + ((b:ℝ)-1)*r*K / (b*r-1)
  have hK' : K ≤ C := le_add_of_nonneg_right (by positivity)
  have hp := hK.trans_le hK'
  have hC : C + ((b:ℝ)-1)*r*K ≤ b*r*C := by
    have h := (div_le_iff₀ hgap).mp (show ((b:ℝ)-1)*r*K / (b*r-1) ≤ C from
      le_add_of_nonneg_left hK.le)
    linarith
  refine ⟨C,hp,?_⟩
  intro n
  induction n with
  | zero =>
    intro i
    have h := (hm 0 i).trans (mul_le_mul_of_nonneg_left hK' (by positivity))
    rw [← (statistic_moments hb hM u 0 i).1] at h
    exact h
  | succ n ih =>
    intro i
    apply le_of_mul_le_mul_left _ (zero_lt_one.trans hb')
    rw [(statistic_moments hb hM u n i).2]
    have hs : (∑ j, M i j * second b M u n j) ≤ r ^ n * C := by
      refine (Finset.sum_le_sum (s := Finset.univ)
        (fun j _ => mul_le_mul_of_nonneg_left (ih j) (hM.1 i j))).trans ?_
      rw [← Finset.sum_mul, hM.2, one_mul]
    refine (add_le_add hs (mul_le_mul_of_nonneg_left (hm (n+1) i)
      (sub_nonneg.mpr hb'.le))).trans ?_
    rw [pow_succ]
    convert mul_le_mul_of_nonneg_left hC (pow_nonneg hr.le n) using 1 <;> ring

/-- **Lemma 14** (`lem:strict`). Separation by a growing eigenmode on the supercritical side. -/
theorem strict_separation {q b : ℕ} {M : Channel q} (hb : 2 ≤ b) (hM : Stochastic M)
    (hg : ¬ Below b M) :
    ∃ (i j : Fin q) (ε : ℝ), 0 < ε ∧ ∀ n : ℕ, ε ≤ distance b M n i j := by
  obtain ⟨u,v,i,j,r,c,K,hr,hbr,hc,hK,hmode⟩ := growing_mode hM hg
  obtain ⟨A,hA,ha⟩ := bounded_second hb hM hr hbr hK u
    (fun n a => (le_add_of_nonneg_right (sq_nonneg _)).trans ((hmode n).2 a))
  obtain ⟨B,hB,hbnd⟩ := bounded_second hb hM hr hbr hK v
    (fun n a => (le_add_of_nonneg_left (sq_nonneg _)).trans ((hmode n).2 a))
  let C := A + B
  have hC : 0 < C := add_pos hA hB
  let D := 1 + Real.sqrt (8 * (1+C)^2 / c)
  have hD : 0 < D := by unfold D; positivity
  have hbig : 8 * (1+C)^2 < D^2 * c := by
    apply (div_lt_iff₀ hc).mp
    have ht : Real.sqrt (8 * (1+C)^2 / c) < D := lt_add_of_pos_left _ zero_lt_one
    exact (Real.sqrt_lt (by positivity) hD.le).mp ht
  refine ⟨i,j,1 / D^2,by positivity,?_⟩
  intro n
  let S := Real.sqrt (r^n)
  have hS : 0 < S := Real.sqrt_pos.mpr (pow_pos hr n)
  have hs : S^2 = r^n := Real.sq_sqrt (by positivity)
  by_contra! htv
  have one (w : Vec q) (hu : ∀ a, second b M w n a ≤ r^n * C) :
      ((M^n).mulVec w i - (M^n).mulVec w j)^2 ≤ (2 * (1+C) * S / D)^2 := by
    rw [← sq_abs]
    apply pow_le_pow_left₀ (abs_nonneg _)
    rw [← (statistic_moments hb hM w n i).1, ← (statistic_moments hb hM w n j).1]
    refine (truncated_mean hM i j (statistic b n w) (mul_pos hD hS)).trans ?_
    refine (add_le_add (mul_le_mul_of_nonneg_left htv.le (by positivity : 0 ≤ 2 * (D*S)))
      (div_le_div_of_nonneg_right (add_le_add (hu i) (hu j)) (mul_pos hD hS).le)).trans ?_
    rw [← hs]
    exact le_of_eq (by field_simp; ring)
  have h1 := one u fun a => (ha n a).trans
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hB.le) (by positivity))
  have h2 := one v fun a => (hbnd n a).trans
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hA.le) (by positivity))
  have hsum := add_le_add h1 h2
  rw [(hmode n).1, ← hs] at hsum
  field_simp at hsum
  nlinarith

end CriticalCensus
