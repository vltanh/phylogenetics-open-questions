module

public import NNISPRGap.Model

@[expose] public noncomputable section

namespace NNISPRGap

open MeasureTheory

open Finset

theorem stationary_local_escape_bound {Ω : Type} [Fintype Ω]
    (P : Kernel Ω) (π : Distribution Ω) (hP : stochastic P)
    (hπ : pmf π) (hs : stationary P π)
    (x : Ω) (hx : 0 < π x) (B : Finset Ω) (hxB : x ∉ B) (ξ : ℝ)
    (hlocal : ∀ y, y ≠ x → y ∉ B → P x y = 0)
    (hsmall : ∀ y ∈ B, π y ≤ ξ * π x) :
    1 - P x x ≤ (B.card : ℝ) * ξ := by
  classical
  have htransition (y : Ω) (hy : y ∈ B) : P x y ≤ ξ := by
    apply (le_of_mul_le_mul_left _ hx)
    calc
      π x * P x y ≤ ∑ z, π z * P z y :=
        single_le_sum (fun z _ => mul_nonneg (hπ.1 z) ((hP z).1 y)) (mem_univ x)
      _ = π y := hs y
      _ ≤ π x * ξ := by simpa [mul_comm] using hsmall y hy
  have hdis : Disjoint B {x} := by simpa using hxB
  have hsum : (∑ y ∈ B, P x y) + P x x = 1 := by
    calc
      _ = ∑ y ∈ B ∪ {x}, P x y := by rw [sum_union hdis, sum_singleton]
      _ = ∑ y, P x y := by
        apply sum_subset (subset_univ _)
        intro y _ hy
        simp only [mem_union, mem_singleton, not_or] at hy
        exact hlocal y hy.2 hy.1
      _ = 1 := (hP x).2
  have hb : ∑ y ∈ B, P x y ≤ (B.card : ℝ) * ξ := by
    calc
      _ ≤ ∑ _ ∈ B, ξ := sum_le_sum htransition
      _ = _ := by simp
  linarith

private theorem run_nonnegative {Ω : Type} [Fintype Ω] [DecidableEq Ω]
    (P : Kernel Ω) (hP : stochastic P) (x : Ω) :
    ∀ (t : ℕ) (y : Ω), 0 ≤ run P x t y := by
  intro t
  induction t with
  | zero =>
    intro y
    simp [run]
    split <;> norm_num
  | succ t ih =>
    intro y
    exact sum_nonneg fun z _ => mul_nonneg (ih z) ((hP z).1 y)

private theorem run_sum {Ω : Type} [Fintype Ω] [DecidableEq Ω]
    (P : Kernel Ω) (hP : stochastic P) (x : Ω) (t : ℕ) :
    (∑ y, run P x t y) = 1 := by
  induction t with
  | zero => simp [run]
  | succ t ih =>
    simp only [run, advance]
    rw [sum_comm]
    simpa only [← mul_sum, (hP _).2, mul_one] using ih

private theorem step_le_one {Ω : Type} [Fintype Ω]
    (P : Kernel Ω) (hP : stochastic P) (x y : Ω) : P x y ≤ 1 := by
  simpa only [(hP x).2] using
    single_le_sum (s := univ) (fun z _ => (hP x).1 z) (mem_univ y)

private theorem run_stay_lower {Ω : Type} [Fintype Ω] [DecidableEq Ω]
    (P : Kernel Ω) (hP : stochastic P) (x : Ω) (ε : ℝ)
    (hε : 1 - ε ≤ P x x) (t : ℕ) :
    1 - (t : ℝ) * ε ≤ run P x t x := by
  have hexit : 0 ≤ ε := by linarith [step_le_one P hP x x]
  induction t with
  | zero => simp [run]
  | succ t ih =>
    have h1 : run P x t x * P x x ≤ run P x (t + 1) x :=
      single_le_sum (fun z _ => mul_nonneg (run_nonnegative P hP x t z) ((hP z).1 x))
        (mem_univ x)
    by_cases hsign : 0 ≤ 1 - (t : ℝ) * ε
    · have h2 := mul_le_mul_of_nonneg_right ih ((hP x).1 x)
      have h3 := mul_le_mul_of_nonneg_left hε hsign
      have h4 : 0 ≤ (t : ℝ) * ε ^ 2 := by positivity
      push_cast
      nlinarith only [h1, h2, h3, h4]
    · have h5 := run_nonnegative P hP x (t + 1) x
      push_cast
      linarith

theorem singleton_trap_distance {Ω : Type} [Fintype Ω] [DecidableEq Ω]
    (P : Kernel Ω) (π : Distribution Ω) (hP : stochastic P) (hπ : pmf π)
    (x : Ω) (ε : ℝ) (hε : 1 - ε ≤ P x x)
    (t : ℕ) :
    1 - (t : ℝ) * ε - π x ≤ tv (run P x t) π := by
  have hrest (f : Ω → ℝ) :
      (∑ y ∈ univ.erase x, f y) + f x = ∑ y, f y := sum_erase_add univ f (mem_univ x)
  have hdiff : (∑ y ∈ univ.erase x, (π y - run P x t y)) = run P x t x - π x := by
    rw [sum_sub_distrib]
    linarith [hrest π, hrest (run P x t), hπ.2, run_sum P hP x t]
  have hrestAbs : run P x t x - π x ≤ ∑ y ∈ univ.erase x, |run P x t y - π y| := by
    rw [← hdiff]
    exact sum_le_sum fun y _ => by simpa only [neg_sub, neg_neg] using neg_le_neg (neg_abs_le (run P x t y - π y))
  unfold tv
  linarith [run_stay_lower P hP x ε hε t, le_abs_self (run P x t x - π x), hrest (fun y => |run P x t y - π y|)]

/-- **Lemma 11** (`lem:slow`). Stationary escape bound through a light neighborhood. -/
theorem slow {Ω : Type} [Fintype Ω] [DecidableEq Ω] {n : ℕ} {w : Distribution Ω}
    {P : Kernel Ω} {u z : Ω} {B : Finset Ω} {g : ℝ}
    (hw : ∀ x, 0 < w x) (hP : stochastic P) (hs : stationary P (normalized w))
    (hu : u ∉ B) (hb : B.card ≤ 2*n)
    (hl : ∀ y, y ≠ u → y ∉ B → P u y = 0)
    (hn : ∀ y ∈ B, Real.log (w y) + g ≤ Real.log (w u))
    (hz : Real.log (w u) + g ≤ Real.log (w z)) (t : ℕ) :
    1 - (2 * (n:ℝ) * t + 1) * Real.exp (-g) ≤ tv (run P u t) (normalized w) := by
  have : Nonempty Ω := ⟨u⟩
  have hsum : 0 < ∑ x, w x := sum_pos (fun x _ => hw x) univ_nonempty
  have hπ : pmf (normalized w) := by
    refine ⟨fun x => (div_pos (hw x) hsum).le,?_⟩
    simp only [normalized, ← sum_div, div_self hsum.ne']
  have ratio {a b : Ω} (h : Real.log (w a) + g ≤ Real.log (w b)) :
      normalized w a ≤ Real.exp (-g) * normalized w b := by
    have h' := Real.exp_le_exp.mpr (show Real.log (w a) ≤ -g + Real.log (w b) by linarith)
    rw [Real.exp_log (hw a), Real.exp_add, Real.exp_log (hw b)] at h'
    unfold normalized
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right h' hsum.le
  have hesc := stationary_local_escape_bound P _ hP hπ hs u (div_pos (hw u) hsum)
    B hu _ hl (fun y hy => ratio (hn y hy))
  have hcard : (B.card:ℝ) ≤ 2*n := by exact_mod_cast hb
  have hstay : 1 - 2*(n:ℝ)*Real.exp (-g) ≤ P u u := by
    linarith [mul_le_mul_of_nonneg_right hcard (Real.exp_pos (-g)).le]
  have h0 : normalized w z ≤ 1 :=
    (single_le_sum (s := univ) (fun y _ => hπ.1 y) (mem_univ z)).trans_eq hπ.2
  have hu' : normalized w u ≤ Real.exp (-g) :=
    (ratio hz).trans (mul_le_of_le_one_right (Real.exp_pos (-g)).le h0)
  apply le_trans _ (singleton_trap_distance P _ hP hπ u _ hstay t)
  linarith


end NNISPRGap
