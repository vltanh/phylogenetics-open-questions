module

public import Bicomb.YuleEdge

@[expose] public noncomputable section

namespace Bicomb
open GroupElimination

namespace YuleRule

variable {v w : ℕ → ℕ → ℝ}

private def Agree (v w : ℕ → ℕ → ℝ) (s : ℕ) : Prop :=
  ∀ i j, 0 < i → 0 < j → i+j = s → v i j = w i j

private theorem extend (hv : ChildRule yule v) (hw : ChildRule yule w)
    {s : ℕ} (h : Agree v w s) (he : v 1 s = w 1 s) : Agree v w (s+1) := by
  intro i j hi hj hij
  induction i generalizing j with
  | zero => omega
  | succ i ih =>
    by_cases hi' : i = 0
    · have hjs : j = s := by omega
      simpa only [hi',hjs] using he
    have hpos : 0 < i := by omega
    have hs : i+j = s := by omega
    have a := hv.down i j hpos hj
    have b := hw.down i j hpos hj
    rw [hs, he, h i j hpos hj hs, ih (j+1) hpos (by omega) (by omega)] at a
    rw [hs] at b
    linarith

private theorem edge_le (hv : ChildRule yule v) (hw : ChildRule yule w)
    {k : ℕ} (a : Agree v w (k+4)) (b : Agree v w (k+5))
    (hp : 0 < w 1 (k+3)) (hq : 0 < w 2 (k+2)) : v 1 (k+5) ≤ w 1 (k+5) := by
  by_contra! h
  obtain ⟨h₁,h₂⟩ := opposite hv hw k b h
  obtain ⟨z,hz⟩ := hv.pair (k+4) (by omega)
  obtain ⟨r,hr⟩ := hw.pair (k+4) (by omega)
  unfold pairMass at h₁ h₂
  rw [hz 1 (k+3) (by decide) (by omega) (by omega),
    hr 1 (k+3) (by decide) (by omega) (by omega), a 1 (k+3) (by decide) (by omega) (by omega)] at h₁
  rw [hz 2 (k+2) (by decide) (by omega) (by omega),
    hr 2 (k+2) (by decide) (by omega) (by omega), a 2 (k+2) (by decide) (by omega) (by omega)] at h₂
  exact lt_asymm (lt_of_mul_lt_mul_right h₁ hp.le) (lt_of_mul_lt_mul_right h₂ hq.le)

private theorem identity (hv : ChildRule yule v) (s : ℕ) (hs : 2 ≤ s) :
    Agree v (split yule) s := by
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    match s with
    | 0 | 1 => omega
    | 2 =>
      intro i j hi hj hij
      obtain rfl : i = 1 := by omega
      obtain rfl : j = 1 := by omega
      exact hv.base.trans reference.base.symm
    | 3 =>
      exact extend hv reference (ih 2 (by decide) le_rfl) ((three hv).trans (three reference).symm)
    | 4 =>
      apply extend hv reference (ih 3 (by decide) (by decide))
      rw [four hv, four reference, quartet hv, quartet reference]
    | 5 =>
      apply extend hv reference (ih 4 (by decide) (by decide))
      rw [(five hv).1, (five reference).1, quartet hv, quartet reference]
    | k+6 =>
      have a := ih (k+4) (by omega) (by omega)
      have b := ih (k+5) (by omega) (by omega)
      have hp : 0 < split yule 1 (k+3) := split_pos (by decide) (by omega)
      have hq : 0 < split yule 2 (k+2) := split_pos (by decide) (by omega)
      refine extend hv reference b (le_antisymm (edge_le hv reference a b hp hq) ?_)
      have a' : Agree (split yule) v (k+4) := fun i j hi hj he => (a i j hi hj he).symm
      have b' : Agree (split yule) v (k+5) := fun i j hi hj he => (b i j hi hj he).symm
      apply edge_le reference hv a' b'
      · rwa [a 1 _ (by decide) (by omega) (by omega)]
      · rwa [a 2 _ (by decide) (by omega) (by omega)]

end YuleRule

/-- When the child trees have the Yule law, sampling consistency and cherry deletion
force the root split to have the Yule law as well. -/
theorem yule_rigid {v : ℕ → ℕ → ℝ} (h : ChildRule yule v) (i j : ℕ)
    (hi : 0 < i) (hj : 0 < j) : v i j = split yule i j :=
  YuleRule.identity h (i+j) (by omega) i j hi hj rfl

end Bicomb
