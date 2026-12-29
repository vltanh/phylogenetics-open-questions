module
public import StarVariance.Contrast

set_option maxHeartbeats 1500000
@[expose] public section
namespace StarVariance

lemma avg_const (m : ℕ) (x : ℚ) : avg m (fun _ => x) = x := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [avg_step]
    convert ih using 2
    funext a
    simp only [smooth]
    ring

theorem moments (m : ℕ) :
    avg m (score m) = 0 ∧ avg m (fun x => (score m x)^2) = 2*m ∧
    avg m (fun x => (score m x)^4) = 12*(m:ℚ)^2-6*m := by
  induction m with
  | zero => norm_num [avg,singleWalk,zeroCounts,score]
  | succ m ih =>
    have h₁ : smooth (score (m+1)) = score m := by
      funext x
      simp [smooth,score,inc]
      ring
    have h₂ : smooth (fun x => (score (m+1) x)^2) = fun x => (score m x)^2 + 2 := by
      funext x
      simp [smooth,score,inc]
      ring
    have h₄ : smooth (fun x => (score (m+1) x)^4) =
        fun x => (score m x)^4 + (12*(score m x)^2 + (8*score m x + 6)) := by
      funext x
      simp [smooth,score,inc]
      ring
    constructor
    · rw [avg_step,h₁,ih.1]
    constructor
    · rw [avg_step,h₂,avg_add,avg_const,ih.2.1]
      push_cast
      ring
    · rw [avg_step,h₄,avg_add,avg_add,avg_add,avg_const,
        avg_mul _ 12 (fun x => (score m x)^2),avg_mul _ 8,ih.1,ih.2.1,ih.2.2]
      push_cast
      ring

lemma tail_nn (ε t : ℚ) (m : ℕ) (x : Counts) : 0 ≤ tail ε t m x := by
  unfold tail
  split <;> norm_num

theorem tail_mass (m : ℕ) (hm : 0 < m) :
    ∃ ε : ℚ, (ε = 1 ∨ ε = -1) ∧ 1/24 ≤ avg m (tail ε m m) := by
  have hp : 0 < (m:ℚ) := by exact_mod_cast hm
  have h : avg m (fun x => 24*m * (score m x)^2) ≤
      avg m (fun x => 24*(m:ℚ)^2 + ((score m x)^4 + 144*(m:ℚ)^2 *
        (tail 1 m m x + tail (-1) m m x))) := by
    apply avg_mono
    intro x _
    by_cases e : (m:ℚ) ≤ (score m x)^2
    · have g : 1 ≤ tail 1 m m x + tail (-1) m m x := by
        unfold tail
        rcases le_total 0 (score m x) with h|h
        · rw [ite_eq_left ⟨by simpa,e⟩]
          split <;> norm_num
        · rw [ite_eq_left (show 0 ≤ (-1) * score m x ∧ _ from ⟨by linarith,e⟩)]
          split <;> norm_num
      linarith only [sq_nonneg ((score m x)^2-12*m),sq_nonneg (m:ℚ),
        mul_le_mul_of_nonneg_left g (sq_nonneg (m:ℚ))]
    · linarith only [mul_le_mul_of_nonneg_left (le_of_not_ge e) hp.le,
        mul_nonneg (sq_nonneg (m:ℚ)) (add_nonneg (tail_nn 1 m m x) (tail_nn (-1) m m x)),
        sq_nonneg ((score m x)^2)]
  rw [avg_mul _ _ (fun x => (score m x)^2),avg_add,avg_add,avg_const,
    (moments m).2.1,(moments m).2.2,
    avg_mul _ _ (fun x => tail 1 m m x + tail (-1) m m x),avg_add] at h
  by_cases h₁ : 1/24 ≤ avg m (tail 1 m m)
  · exact ⟨1,Or.inl rfl,h₁⟩
  refine ⟨-1,Or.inr rfl,?_⟩
  by_contra! e
  linarith only [h,hp,mul_lt_mul_of_pos_left (add_lt_add (lt_of_not_ge h₁) e)
    (sq_pos_of_pos hp)]

end StarVariance
