module

public import ReversibleGamma.Calibration

@[expose] public noncomputable section

namespace ReversibleGamma

private theorem exists_mode_overlap {Ω I : Type*} [Fintype Ω] [Fintype I]
    {π f : Ω → ℝ} {U : I → Ω → ℝ} (hu : Modes π U) (hf : weight π f f = 1) :
    ∃ i, weight π (U i) f ≠ 0 := by
  by_contra! h
  have hz : f = 0 := by
    funext x
    simpa [h] using (hu.expand f x).symm
  simp [hz, weight] at hf

lemma pair_decreasing (r : Rates) {d : ℝ} (hd : 0 < d) :
    StrictAntiOn (fun t => survival r.p r.shape (d*t)) (Set.Ici 0) := by
  intro x hx y _ hxy
  have hpos := add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hd.le (Set.mem_Ici.mp hx))
  have hpow := Real.rpow_lt_rpow_of_neg hpos (add_lt_add_right (mul_lt_mul_of_pos_left hxy hd) 1)
    (neg_lt_zero.mpr r.shape_pos)
  exact add_lt_add_right (mul_lt_mul_of_pos_left hpow (sub_pos.mpr r.mass_lt_one)) r.p

/-- A single pair with positive distance gives a common ordered spectral basis.
The unknown rate list in the first basis represents the second generator and
each of its spectral functions, including transitions on every edge.  Paper `lem:common`. -/
theorem common_modes {Ω I J : Type*} [Fintype Ω] [Fintype I] [Fintype J]
    (π : Ω → ℝ) (U : I → Ω → ℝ) (V : J → Ω → ℝ) (v : I → ℝ) (w : J → ℝ)
    (r s : Rates) (d e : ℝ) (hd : 0 < d) (he : 0 < e)
    (hv : ∀ i, 0 ≤ v i) (hw : ∀ j, 0 ≤ w j)
    (hu : Modes π U) (hz : Modes π V)
    (obs : pairTransition π U v r d = pairTransition π V w s e) :
    ∃ z : I → ℝ, (∀ i, ∃ j, z i = w j) ∧ (∀ j, ∃ i, z i = w j) ∧
      (∀ i k, v i < v k ↔ z i < z k) ∧
      (∀ h : ℝ → ℝ, action π U (h ∘ z) = action π V (h ∘ w)) ∧
      (∀ i, survival r.p r.shape (d * v i) = survival s.p s.shape (e * z i)) := by
  unfold pairTransition at obs
  choose j hj using fun i => exists_mode_overlap hz (hu.unit i)
  let z := w ∘ j
  have hn (i : I) : 0 ≤ z i := hw (j i)
  have matchPair (i : I) :
      survival r.p r.shape (d * v i) = survival s.p s.shape (e * z i) :=
    (mode_overlap _ _ _ _ _ hz hu obs.symm (j i) i (hj i)).symm
  have hs := pair_decreasing s he
  have assign (i : I) (k : J) (h : weight π (U i) (V k) ≠ 0) : z i = w k :=
    hs.injOn (hn i) (hw k) ((matchPair i).symm.trans (mode_overlap _ _ _ _ _ hu hz obs i k h))
  refine ⟨z, fun i => ⟨j i, rfl⟩, ?_, ?_, ?_, matchPair⟩
  · intro k
    obtain ⟨i, hi⟩ := exists_mode_overlap hu (hz.unit k)
    exact ⟨i, assign i k hi⟩
  · intro i k
    have h := (pair_decreasing r hd).lt_iff_gt (hv k) (hv i)
    rw [matchPair k, matchPair i] at h
    exact h.symm.trans (hs.lt_iff_gt (hn k) (hn i))
  · intro h
    exact by_overlap hu hz _ _ fun i k hi => congrArg h (assign i k hi)

end ReversibleGamma
