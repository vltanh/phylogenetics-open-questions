import BandLoss.Defs

namespace BandLoss

theorem Walk.first {R : ℕ} {keep : Node → Prop} {a b : Node} {s : ℤ}
    (h : Walk R keep a b s) : keep a := by
  cases h with
  | nil _ ha => exact ha
  | cons _ _ ha _ => exact ha

theorem Walk.last {R : ℕ} {keep : Node → Prop} {a b : Node} {s : ℤ}
    (h : Walk R keep a b s) : keep b := by
  induction h with
  | nil _ ha => exact ha
  | cons _ _ _ _ ih => exact ih

theorem Walk.mono {R : ℕ} {keep keep' : Node → Prop} {a b : Node} {s : ℤ}
    (h : Walk R keep a b s) (hm : ∀ v, keep v → keep' v) :
    Walk R keep' a b s := by
  induction h with
  | nil v hv => exact Walk.nil v (hm v hv)
  | cons v o hv _ ih => exact Walk.cons v o (hm v hv) ih

theorem Walk.single {R : ℕ} {keep : Node → Prop} (v : Node) (o : Op)
    (hv : keep v) (hw : keep (advance R v o)) :
    Walk R keep v (advance R v o) (weight R v o) := by
  simpa using Walk.cons v o hv (Walk.nil (advance R v o) hw)

theorem Walk.trans {R : ℕ} {keep : Node → Prop} {a b c : Node} {s t : ℤ}
    (h : Walk R keep a b s) (h' : Walk R keep b c t) :
    Walk R keep a c (s + t) := by
  induction h generalizing c t with
  | nil _ _ => simpa using h'
  | cons v o hv _ ih =>
      simpa [add_assoc] using Walk.cons v o hv (ih h')

/-- The usual potential telescoping proof, with local starts explicit. -/
theorem walk_potential {R : ℕ} {keep : Node → Prop} (P : Node → ℤ)
    (hstep : ∀ v, keep v → ∀ o, weight R v o ≤ P (advance R v o) - P v)
    {a b : Node} {s : ℤ} (h : Walk R keep a b s) : s ≤ P b - P a := by
  induction h with
  | nil _ _ => omega
  | cons v o hv _ ih =>
      have he := hstep v hv o
      omega

theorem advance_coordinates (R : ℕ) (v : Node) (hv : v.phase ≤ R) (o : Op) :
    (advance R v o).phase ≤ R ∧
    (advance R v o).x = v.x + (if o = .ins then 0 else 1) ∧
    y R (advance R v o) = y R v + (if o = .del then 0 else 1) := by
  cases o <;> by_cases h : v.phase = R <;>
    simp [advance, nextBlock, nextPhase, y, h, Nat.mul_add] <;> omega

/-- Euclidean division supplies a canonical state at each ordinary y-coordinate. -/
theorem coordinates_cover (R j : ℕ) :
    (j % (R + 1) ≤ R) ∧ (R + 1) * (j / (R + 1)) + j % (R + 1) = j := by
  have hmod := Nat.mod_lt j (by omega : 0 < R + 1)
  have hdiv := Nat.mod_add_div j (R + 1)
  constructor
  · omega
  · omega

theorem phaseValue_bounds {R : ℕ} {v : Node} (hv : v.phase ≤ R) :
    0 ≤ phaseValue v ∧ phaseValue v ≤ (R : ℤ) := by
  unfold phaseValue
  split_ifs <;> omega

theorem global_step {R : ℕ} (hR : 2 ≤ R) (v : Node) (hv : v.phase ≤ R)
    (o : Op) :
    weight R v o ≤ globalPotential (advance R v o) - globalPotential v := by
  rcases v with ⟨x, b, q, m⟩
  change q ≤ R at hv
  cases m <;> cases o <;> by_cases h : q = R <;>
    simp [weight, globalPotential, phaseValue, advance, nextBlock, nextPhase, h] <;>
    omega

theorem band_step {R : ℕ} (hR : 2 ≤ R) (v : Node) (hv : v.phase ≤ R)
    (o : Op) :
    weight R v o ≤ bandPotential R (advance R v o) - bandPotential R v := by
  rcases v with ⟨x, b, q, m⟩
  change q ≤ R at hv
  cases m <;> cases o <;> by_cases h : q = R <;>
    simp [weight, bandPotential, diag, y, phaseValue, advance, nextBlock,
      nextPhase, h, Nat.mul_add] <;> omega

theorem globalPotential_bounds {R k : ℕ} (hR : 2 ≤ R) (hk : 1 ≤ k)
    {v : Node} (hv : Legal R k v) :
    0 ≤ globalPotential v ∧ globalPotential v ≤ bestFull R k := by
  rcases hv with ⟨hq, hx, hy⟩
  have hp := phaseValue_bounds hq
  have hb : v.block ≤ k := by
    by_contra h
    have hkb : k + 1 ≤ v.block := by omega
    have hm := Nat.mul_le_mul_left (R + 1) hkb
    unfold y at hy
    nlinarith
  constructor
  · unfold globalPotential
    omega
  · by_cases he : v.block = k
    · have hz : v.phase = 0 := by
        unfold y at hy
        rw [he] at hy
        omega
      have hpz : phaseValue v = 0 := by simp [phaseValue, hz]
      simp only [globalPotential, hpz, he, add_zero, bestFull]
      omega
    · have hb' : v.block + 1 ≤ k := by omega
      unfold globalPotential bestFull
      omega

theorem score_full_upper {R k : ℕ} (hR : 2 ≤ R) (hk : 1 ≤ k)
    {s : ℤ} (hs : s ∈ Scores R k) : s ≤ bestFull R k := by
  rcases hs with ⟨a, b, _, hw⟩
  have hp := walk_potential (keep := Legal R k) globalPotential
    (fun v hv o => global_step hR v hv.1 o) hw
  have ha := globalPotential_bounds hR hk hw.first
  have hb := globalPotential_bounds hR hk hw.last
  omega

/-- The stronger endpoint-displacement bound does not require a band. -/
theorem score_drift_upper {R k : ℕ} (hR : 2 ≤ R)
    {a b : Node} {s : ℤ} (hw : Walk R (Legal R k) a b s) :
    s ≤ diag R b - diag R a + (R : ℤ) := by
  have hp := walk_potential (keep := Legal R k) (bandPotential R)
    (fun v hv o => band_step hR v hv.1 o) hw
  have pa := phaseValue_bounds hw.first.1
  have pb := phaseValue_bounds hw.last.1
  unfold bandPotential at hp
  omega

theorem score_strip_upper {R k w : ℕ} (hR : 2 ≤ R)
    {lo : ℤ} {a b : Node} {s : ℤ} (hw : Walk R (Strip R k lo w) a b s) :
    s ≤ (w : ℤ) + (R : ℤ) := by
  have hp := walk_potential (keep := Strip R k lo w) (bandPotential R)
    (fun v hv o => band_step hR v hv.1.1 o) hw
  have ha := hw.first
  have hb := hw.last
  have pa := phaseValue_bounds ha.1.1
  have pb := phaseValue_bounds hb.1.1
  unfold Strip at ha hb
  unfold bandPotential at hp
  omega

theorem bandScores_subset (R k w : ℕ) : BandScores R k w ⊆ Scores R k := by
  rintro s ⟨lo, a, b, hm, hw⟩
  exact ⟨a, b, hm, hw.mono (fun _ hv => hv.1)⟩

theorem score_band_upper {R k w : ℕ} (hR : 2 ≤ R) (hk : 1 ≤ k)
    {s : ℤ} (hs : s ∈ BandScores R k w) : s ≤ bestBand R k w := by
  have hf := score_full_upper hR hk (bandScores_subset R k w hs)
  rcases hs with ⟨lo, a, b, hm, hw⟩
  have hb := score_strip_upper hR hw
  unfold bestBand bestFull at *
  by_cases h : w ≤ k - 1
  · rw [min_eq_left h]
    omega
  · rw [min_eq_right (by omega : k - 1 ≤ w)]
    omega

end BandLoss
