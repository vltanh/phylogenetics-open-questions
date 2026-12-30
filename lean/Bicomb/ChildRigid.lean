module

public import Bicomb.ChildEdge
import all GroupElimination.Rigidity

@[expose] public noncomputable section
namespace Bicomb.ChildRule
open GroupElimination

variable {W V : Weights} {v w : ℕ → ℕ → ℝ} {N : ℕ}

theorem replace_kernel (hv : ChildRule W v N) (hn : 2 ≤ N)
    (hh : ∀ i j, i+j ≤ N-3 → W.q i j = V.q i j) : ChildRule V v N := by
  have he : ∀ i j, i+j < N-2 → W.q i j = V.q i j :=
    fun i j h => hh i j (by omega)
  refine ⟨hv.base,hv.nonneg,hv.symm,?_,?_⟩
  · intro i j hi hj h
    rw [← split_agree he hi hj (by omega),hv.down i j hi hj h]
  · intro s hs h
    obtain ⟨z,hz⟩ := hv.pair s hs h
    refine ⟨z,fun i j hi hj hij => ?_⟩
    rw [← split_agree he hi hj (by omega),
      ← clade_agree he (by decide : 0 < 2) i (by omega),
      ← clade_agree he (by decide : 0 < 2) j (by omega),hz i j hi hj hij]

private theorem extend (hv : ChildRule W v N) (hw : ChildRule W w N)
    {s : ℕ} (hn : s < N) (h : Agree v w s) (he : v 1 s = w 1 s) : Agree v w (s+1) := by
  intro i j hi hj hij
  induction i generalizing j with
  | zero => omega
  | succ i ih =>
    by_cases hi' : i = 0
    · have hjs : j = s := by omega
      simpa only [hi',hjs] using he
    have d := hv.difference hw h hn i j (by omega) hj (by omega)
    rw [he,ih (j+1) (by omega) (by omega) (by omega),sub_self,sub_self,zero_mul,add_zero,add_zero] at d
    exact sub_eq_zero.mp d

private theorem edge_le (hv : ChildRule W v N) (hw : ChildRule W w N)
    {k : ℕ} (hn : k+6 ≤ N) (a : Agree v w (k+4)) (b : Agree v w (k+5))
    (hp : 0 < w 1 (k+3)) : v 1 (k+5) ≤ w 1 (k+5) := by
  by_contra! h
  obtain ⟨h₁,h₂⟩ := opposite hv hw k hn b h
  obtain ⟨z,hz⟩ := hv.pair (k+4) (by omega) hn
  obtain ⟨r,hr⟩ := hw.pair (k+4) (by omega) hn
  unfold pairMass at h₁ h₂
  rw [hz 1 (k+3) (by decide) (by omega) (by omega),
    hr 1 (k+3) (by decide) (by omega) (by omega), a 1 (k+3) (by decide) (by omega) (by omega)] at h₁
  rw [hz 2 (k+2) (by decide) (by omega) (by omega),
    hr 2 (k+2) (by decide) (by omega) (by omega), a 2 (k+2) (by decide) (by omega) (by omega)] at h₂
  exact lt_asymm (lt_of_mul_lt_mul_right h₁ hp.le) (lt_of_mul_lt_mul_right h₂
    (hw.nonneg _ _ (by decide) (by omega)))

private theorem small (hv : ChildRule W v N) (hw : ChildRule W w N)
    (hn : 5 ≤ N) (hq : v 2 2 = w 2 2) (s : ℕ) (hs : 2 ≤ s) (h : s ≤ 5) : Agree v w s := by
  have two : Agree v w 2 := by
    intro i j hi hj hij
    obtain rfl : i = 1 := by omega
    obtain rfl : j = 1 := by omega
    exact hv.base.trans hw.base.symm
  have three : Agree v w 3 := by
    apply extend hv hw (by omega) two
    have d := hv.difference hw two (by omega) 1 1 (by decide) (by decide) rfl
    rw [hv.symm 2 1 (by decide) (by decide),hw.symm 2 1 (by decide) (by decide)] at d
    have h' : (v 1 2 - w 1 2) * (2 + split W 1 1) = 0 := by linear_combination d
    exact sub_eq_zero.mp ((mul_eq_zero.mp h').resolve_right
      (by linarith [split_nonneg W 1 1]))
  have four : Agree v w 4 := by
    apply extend hv hw (by omega) three
    have d := hv.difference hw three (by omega) 1 2 (by decide) (by decide) rfl
    rw [hq] at d
    have h' : (v 1 3 - w 1 3) * (1 + split W 1 2) = 0 := by linear_combination d
    exact sub_eq_zero.mp ((mul_eq_zero.mp h').resolve_right
      (by linarith [split_nonneg W 1 2]))
  have five : Agree v w 5 := by
    apply extend hv hw (by omega) four
    have d := hv.difference hw four (by omega) 1 3 (by decide) (by decide) rfl
    have e := hv.difference hw four (by omega) 2 2 (by decide) (by decide) rfl
    rw [hv.symm 3 2 (by decide) (by decide),hw.symm 3 2 (by decide) (by decide)] at e
    have h' : (v 1 4 - w 1 4) * (2 + 2*split W 1 3 - split W 2 2) = 0 := by
      linear_combination 2*d - e
    have hn' : split W 2 2 ≤ 1/5 := by
      rw [split,div_le_iff₀ (scale_pos W _)]
      norm_num [weight,scale_4]
      linarith [(moment_bounds W).2]
    exact sub_eq_zero.mp ((mul_eq_zero.mp h').resolve_right
      (by linarith [split_nonneg W 1 3]))
  interval_cases s <;> assumption

/-- Fixed child splitting weights and the parent quartet determine the parent rule. -/
theorem rigid (hv : ChildRule W v N) (hw : ChildRule W w N)
    (hn : 5 ≤ N) (hq : v 2 2 = w 2 2) (hp : ∀ j, 0 < j → 0 < w 1 j)
    (s : ℕ) (hs : 2 ≤ s) (h : s ≤ N) : Agree v w s := by
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    by_cases hsmall : s ≤ 5
    · exact small hv hw hn hq _ hs hsmall
    obtain ⟨k,rfl⟩ : ∃ k, s = k+6 := ⟨s-6,by omega⟩
    have a := ih (k+4) (by omega) (by omega) (by omega)
    have b := ih (k+5) (by omega) (by omega) (by omega)
    refine extend hv hw (by omega) b (le_antisymm (edge_le hv hw h a b (hp _ (by omega))) ?_)
    have a' : Agree w v (k+4) := fun i j hi hj he => (a i j hi hj he).symm
    have b' : Agree w v (k+5) := fun i j hi hj he => (b i j hi hj he).symm
    apply edge_le hw hv h a' b'
    rw [a 1 _ (by decide) (by omega) (by omega)]
    exact hp _ (by omega)

end Bicomb.ChildRule
