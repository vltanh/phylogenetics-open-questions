module

public import CoupledQuartets.Model
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases

@[expose] public section

noncomputable section

namespace CoupledQuartets


variable {q : ℕ} {p b : CFTable q}

lemma sum_cf (hp : isCF p) : ∑ k, ∑ i, p k i = (q : ℝ) := by
  simp [hp.2]

lemma affinity_lt (hp : isCF p) (hb : isCF b) (hne : p ≠ b) :
    affinity p b < (q : ℝ) := by
  have ll (k : Fin q) (i : Resolution) :
      √(p k i) * √(b k i) ≤ (p k i + b k i) / 2 := by
    nlinarith [sq_nonneg (√(p k i) - √(b k i)),Real.sq_sqrt (hp.1 k i),Real.sq_sqrt (hb.1 k i)]
  have strict (k : Fin q) (i : Resolution) (h : p k i ≠ b k i) :
      √(p k i) * √(b k i) < (p k i + b k i) / 2 := by
    have nd : √(p k i) - √(b k i) ≠ 0 :=
      sub_ne_zero.mpr ((Real.sqrt_inj (hp.1 k i) (hb.1 k i)).not.mpr h)
    nlinarith [sq_pos_of_ne_zero nd,Real.sq_sqrt (hp.1 k i),Real.sq_sqrt (hb.1 k i)]
  have eq : ∑ k, ∑ i, (p k i + b k i) / 2 = (q : ℝ) := by
    simp only [div_eq_mul_inv,← Finset.sum_mul,Finset.sum_add_distrib,hp.2,hb.2]
    norm_num
    ring
  obtain ⟨k,hk⟩ := Function.ne_iff.mp hne
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hk
  rw [← eq]
  exact Finset.sum_lt_sum
    (fun r _ => Finset.sum_le_sum fun j _ => ll r j)
    ⟨k,Finset.mem_univ _,Finset.sum_lt_sum (fun j _ => ll _ j)
      ⟨i,Finset.mem_univ _,strict k i hi⟩⟩

lemma affinity_continuous (p : CFTable q) : Continuous (affinity p) := by
  apply continuous_finsetSum
  intro k _
  apply continuous_finsetSum
  intro i _
  exact continuous_const.mul ((continuous_apply i).comp (continuous_apply k)).sqrt

lemma score_continuous (c : Counts q) : Continuous (score c) := by
  apply continuous_finsetProd
  intro k _
  apply continuous_finsetProd
  intro i _
  exact ((continuous_apply i).comp (continuous_apply k)).pow _

theorem profile_attained {q : ℕ} (I : Set (CFTable q)) (h : IsCompact I)
    (hne : I.Nonempty) (c : Counts q) :
    ∃ p ∈ I, score c p = profile I c ∧ ∀ b ∈ I, score c b ≤ score c p := by
  obtain ⟨p,hp,hbest⟩ := h.exists_isMaxOn hne (score_continuous c).continuousOn
  refine ⟨p,hp,?_,fun b hb => hbest hb⟩
  symm
  apply IsGreatest.csSup_eq
  refine ⟨⟨p,hp,rfl⟩,?_⟩
  rintro _ ⟨b,hb,rfl⟩
  exact hbest hb

lemma clip_row (d : Resolution → ℕ) (n : ℕ) (h : n ≤ ∑ i, d i) :
    ∃ c : Resolution → ℕ, (∀ i, c i ≤ d i) ∧ ∑ i, c i = n := by
  rw [Fin.sum_univ_three] at h
  let c : Resolution → ℕ := ![min n (d 0),min (n-d 0) (d 1),n-d 0-d 1]
  refine ⟨c,?_,?_⟩
  · intro i
    fin_cases i <;> simp [c]
    omega
  · rw [Fin.sum_univ_three]
    simp [c]
    omega

theorem rounded_counts {q : ℕ} (p : CFTable q) (hp : isCF p) (n : ℕ) :
    ∃ c : Counts q, rowTotal c n ∧ capacity p c ((n:ℝ)+2) := by
  have row (k : Fin q) : ∃ c : Resolution → ℕ,
      (∀ i, (c i:ℝ) ≤ ((n:ℝ)+2) * p k i) ∧ ∑ i, c i = n := by
    let d (i : Resolution) := ⌊((n:ℝ)+2) * p k i⌋₊
    have h : n ≤ ∑ i, d i := by
      have le : ∑ i, ((n:ℝ)+2)*p k i < ∑ i, ((d i:ℝ)+1) :=
        Finset.sum_lt_sum (fun i _ => (Nat.lt_floor_add_one _).le)
          ⟨0,Finset.mem_univ _,Nat.lt_floor_add_one _⟩
      rw [← Finset.mul_sum,hp.2,mul_one,Finset.sum_add_distrib,← Nat.cast_sum] at le
      norm_num [Resolution] at le
      have lt : (n:ℝ) < ↑(∑ i, d i) + (1:ℝ) := by rw [Nat.cast_sum]; linarith
      exact Nat.le_of_lt_succ (by exact_mod_cast lt)
    obtain ⟨c,hc,eq⟩ := clip_row d n h
    exact ⟨c,fun i => (Nat.cast_le.mpr (hc i)).trans
      (Nat.floor_le (mul_nonneg (by positivity) (hp.1 k i))),eq⟩
  choose c hc he using row
  exact ⟨c,he,hc⟩

end CoupledQuartets
