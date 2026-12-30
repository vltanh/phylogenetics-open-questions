module

public import MigrationCounts.Marginal

@[expose] public noncomputable section

namespace MigrationCounts
open Finset

variable {D : Type*} [Fintype D] [DecidableEq D]
variable {R : Rates D} {n : ℕ} (C : Clock R n)

theorem new_row (R : Rates D) (f : Payoff D) (x : Counts D)
    (h : ∀ d, f (gain x (d,false)) + f (gain x (d,true)) = f x) (d : D) :
    rowGenerator R (gain x (d,false)) (d,false) f +
    rowGenerator R (gain x (d,true)) (d,true) f = 0 := by
  have hJ : (∑ j, R.jump d j * f (gain x (j,false))) +
      (∑ j, R.jump d j * f (gain x (j,true))) = (∑ j, R.jump d j) * f x := by
    rw [← sum_add_distrib, sum_mul]
    apply sum_congr rfl
    intro j _
    rw [← mul_add, h j]
  simp only [rowGenerator, rowRate, proposals, move, lose_gain, release, killed, other,
    Bool.not_false, Bool.not_true]
  have hF : gain x (d,false) (d,false) = x (d,false) + 1 := by simp [gain]
  have hT : gain x (d,true) (d,true) = x (d,true) + 1 := by simp [gain]
  have hFT : gain x (d,false) (d,true) = x (d,true) := by simp [gain]
  have hTF : gain x (d,true) (d,false) = x (d,false) := by simp [gain]
  simp only [hF, hT, hFT, hTF, Nat.add_sub_cancel]
  rw [← h d] at hJ ⊢
  linarith

theorem old_row (R : Rates D) (f : Payoff D) (hf : Consistent n f)
    (x : Counts D) (hx : size x < n) (d : D) (i : Tag D) (hi : 0 < x i) :
    rowGenerator R (gain x (d,false)) i f + rowGenerator R (gain x (d,true)) i f =
      rowGenerator R x i f := by
  have hl : size (lose x i) < n := by
    have := size_lose x i hi
    omega
  have hJ : (∑ j, R.jump i.1 j * f (gain (move x i j) (d,false))) +
      (∑ j, R.jump i.1 j * f (gain (move x i j) (d,true))) =
      ∑ j, R.jump i.1 j * f (move x i j) := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    rw [← mul_add, hf _ (by rwa [size_move _ _ _ hi])]
  have hm :
      rowGenerator R x i (fun y => f (gain y (d,false))) +
      rowGenerator R x i (fun y => f (gain y (d,true))) = rowGenerator R x i f := by
    unfold rowGenerator proposals
    rw [← hJ, ← hf _ hl d, ← hf _ hx d]
    ring
  rw [row_gain _ _ _ _ _ hi, row_gain _ _ _ _ _ hi, ← hm]
  rcases i with ⟨a,b⟩
  by_cases h : a = d
  · subst a
    cases b <;> simp [← hf _ hx d] <;> ring
  · simp [h]

theorem generator_gain (R : Rates D) (f : Payoff D) (x : Counts D) (i : Tag D) :
    generator R f (gain x i) =
      (∑ j, (x j : ℝ) * rowGenerator R (gain x i) j f) +
      rowGenerator R (gain x i) i f := by
  have he : ∀ j, (gain x i j : ℝ) * rowGenerator R (gain x i) j f =
      (x j : ℝ) * rowGenerator R (gain x i) j f +
      if j = i then rowGenerator R (gain x i) j f else 0 := by
    intro j
    by_cases hj : j = i
    · subst j
      simp [gain, add_mul]
    · simp [gain, hj]
  unfold generator
  simp only [he, sum_add_distrib, sum_ite_eq', mem_univ, ↓reduceIte]

theorem generator_consistency (R : Rates D) (f : Payoff D) (hf : Consistent n f) :
    Consistent n (generator R f) := by
  intro x hx d
  rw [generator_gain, generator_gain, add_add_add_comm, new_row _ _ _ (hf _ hx),
    add_zero, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rcases Nat.eq_zero_or_pos (x i) with hi | hi
  · simp [hi]
  rw [← mul_add, old_row _ _ hf _ hx _ _ hi]

theorem step_consistency (R : Rates D) (c : ℝ) (f : Payoff D) (hf : Consistent n f) :
    Consistent n (step R c f) := by
  intro x hx d
  rw [first_event, first_event, first_event, ← add_div, add_add_add_comm, ← mul_add, hf x hx d,
    generator_consistency _ _ hf x hx d]

theorem chain_consistency (R : Rates D) (c : ℝ) (f : Payoff D) (hf : Consistent n f) (k : ℕ) :
    Consistent n (chain R c k f) := by
  induction k with
  | zero => exact hf
  | succ k ih =>
    rw [chain, Function.iterate_succ_apply']
    exact step_consistency R c _ ih

theorem root_consistency {v : D → ℝ} {ρ : ℝ} (h : Dissipates R v ρ) (hc : ρ ≤ C.rate) :
    Consistent n (stationary R C.rate) := by
  have hb : Boundary n (fair (D := D)) := by
    refine ⟨fun x _ => ⟨?_, ?_⟩, fun x hx => by simp [fair, hx]⟩
    · unfold fair
      positivity
    · exact pow_le_one₀ (by norm_num) (by norm_num)
  have hs : Consistent n (fair (D := D)) := by
    intro x _ d
    rw [fair, fair, fair, size_gain, size_gain, pow_succ]
    ring
  intro x hx d
  have hl := root_convergence C h hc fair hb
  apply tendsto_nhds_unique ((hl (gain x (d,false)) (by rwa [size_gain])).add
    (hl (gain x (d,true)) (by rwa [size_gain])))
  simp only [fun k => chain_consistency R C.rate fair hs k x hx d]
  exact hl _ hx.le

end MigrationCounts
