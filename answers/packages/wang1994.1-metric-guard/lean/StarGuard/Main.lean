module
public import StarGuard.Majority
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
public section
namespace StarGuard

theorem matching_optimum (t : Nat) :
    (∀ color, matchingCut t color ≤ t) ∧ matchingCut t Prod.snd = t := by
  constructor
  · intro color
    calc
      _ ≤ ∑ _ : Fin t, 1 := Finset.sum_le_sum (fun i _ => by
        split <;> decide)
      _ = _ := by simp
  · simp [matchingCut]

/-- The text defines at most n + 3k + kn leaves outside its padding family. -/
theorem guard_majority (k n : Nat) (hn : 0 < n) : n + 3*k + k*n < 5*n*(k+1)+1 := by
  have hk : k ≤ k*n := by simpa using Nat.mul_le_mul_left k hn
  nlinarith

/-- For fixed scores, positive padding or template diagonal forces a superlinear
target optimum along matchings. Otherwise the fresh optimal center is explicit. -/
theorem table_obstruction {A} (s : Score A) (a marker wild : A) (k : Nat) :
    (∀ α : ℝ, ∃ t : Nat, 0 < t ∧ ∀ (others : List (List A)) (c : List A),
      α*t < star s (wangLeaves a marker wild k (2*t) others) c) ∨
    (∀ n : Nat, 0 < n → ∀ others : List (List A), others.length ≤ n + 3*k + k*n →
      let T := template marker wild k n
      let X := wangLeaves a marker wild k n others
      fresh a T X ∉ X ∧ ∀ c, star s X (fresh a T X) ≤ star s X c) := by
  let γ := s.cost (some a) none
  let δ := 2*s.cost (some marker) (some marker) + (k+1 : Nat)*s.cost (some wild) (some wild)
  have ng : 0 ≤ γ := s.nonneg _ _
  have nd : 0 ≤ δ := add_nonneg (mul_nonneg (by norm_num) (s.nonneg _ _))
    (mul_nonneg (Nat.cast_nonneg _) (s.nonneg _ _))
  have cutoff (x α : ℝ) (hx : 0 < x) : ∃ t : Nat, 0 < t ∧ α < t*x := by
    obtain ⟨t,ht⟩ := exists_nat_gt (max (α/x) 0)
    have hpos : (0 : ℝ) < t := (le_max_right _ _).trans_lt ht
    exact ⟨t,by exact_mod_cast hpos, (div_lt_iff₀ hx).mp ((le_max_left _ _).trans_lt ht)⟩
  by_cases hg : 0 < γ
  · left
    intro α
    obtain ⟨t,ht,hα⟩ := cutoff γ α hg
    refine ⟨t,ht,fun others c => ?_⟩
    let h := 5*t*(k+1)
    have he : 5*(2*t)*(k+1) = 2*h := by dsimp [h]; ring
    have le : t ≤ h := by dsimp [h]; nlinarith
    have le' : (t : ℝ) ≤ h := by exact_mod_cast le
    have hpos : (0:ℝ) < t := by exact_mod_cast ht
    have low := guard_spread s a (template marker wild k (2*t)) c h others
    unfold wangLeaves
    rw [he]
    apply lt_of_lt_of_le _ low
    change α * t < (h : ℝ) * (h+1 : Nat) * γ
    push_cast
    have h1 := mul_le_mul_of_nonneg_right le' ng
    have h2 := mul_le_mul_of_nonneg_left le' (mul_nonneg (Nat.cast_nonneg h) ng)
    nlinarith [mul_lt_mul_of_pos_left hα hpos, mul_nonneg (Nat.cast_nonneg h) ng,
      mul_nonneg (sub_nonneg.mpr le') (mul_nonneg (Nat.cast_nonneg t) ng)]
  · by_cases hd : 0 < δ
    · left
      intro α
      obtain ⟨t,ht,hα⟩ := cutoff δ α hd
      refine ⟨t,ht,fun others c => ?_⟩
      let m := 5*(2*t)*(k+1)
      have le : t ≤ m := by dsimp [m]; nlinarith
      have hpos : (0:ℝ) < t := by exact_mod_cast ht
      have le' : (t:ℝ) ≤ m := by exact_mod_cast le
      have low := guard_diagonal s a (template marker wild k (2*t)) c m others
      rw [template_diagonal] at low
      change (m+1 : Nat) * ((2*t : Nat)*δ) ≤ 2*star s (wangLeaves a marker wild k (2*t) others) c at low
      push_cast at low
      nlinarith [mul_lt_mul_of_pos_left hα hpos,
        mul_nonneg (sub_nonneg.mpr le') (mul_nonneg (Nat.cast_nonneg t) nd),
        mul_nonneg (Nat.cast_nonneg t) nd]
    · right
      intro n hn others ho
      apply fresh_optimal
      · exact le_antisymm (le_of_not_gt hg) ng
      · rw [template_diagonal]
        change (n : ℝ)*δ = 0
        rw [le_antisymm (le_of_not_gt hd) nd, mul_zero]
      · exact ho.trans (Nat.le_of_lt (guard_majority k n hn))

end StarGuard
