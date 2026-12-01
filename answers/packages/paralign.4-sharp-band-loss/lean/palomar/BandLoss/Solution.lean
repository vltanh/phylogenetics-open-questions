import Mathlib

namespace BandLossChallenge

inductive Op where
  | pair
  | del
  | ins
  deriving DecidableEq, Repr

structure Node where
  x : ℕ
  block : ℕ
  phase : ℕ
  mode : Op
  deriving DecidableEq, Repr

def y (R : ℕ) (v : Node) : ℕ := (R + 1) * v.block + v.phase

def diag (R : ℕ) (v : Node) : ℤ := (y R v : ℤ) - (v.x : ℤ)

def nextBlock (R : ℕ) (v : Node) : ℕ :=
  if v.phase = R then v.block + 1 else v.block

def nextPhase (R : ℕ) (v : Node) : ℕ :=
  if v.phase = R then 0 else v.phase + 1

def advance (R : ℕ) (v : Node) : Op → Node
  | .pair => ⟨v.x + 1, nextBlock R v, nextPhase R v, .pair⟩
  | .del => ⟨v.x + 1, v.block, v.phase, .del⟩
  | .ins => ⟨v.x, nextBlock R v, nextPhase R v, .ins⟩

/-- Match +1, mismatch -R, and a gap run of length L costs R+L-2. -/
def weight (R : ℕ) (v : Node) : Op → ℤ
  | .pair => if v.phase = R then -(R : ℤ) else 1
  | .del => if v.mode = .del then -1 else 1 - (R : ℤ)
  | .ins => if v.mode = .ins then -1 else 1 - (R : ℤ)

/-- All vertices, including both endpoints, must satisfy `keep`.
Every finite affine alignment is a walk, with its first mode set to `pair`.
Opposite adjacent gap runs are allowed; the upper bounds therefore also hold
for conventions which forbid them.  The attaining walks have none. -/
inductive Walk (R : ℕ) (keep : Node → Prop) : Node → Node → ℤ → Prop
  | nil (v : Node) (hv : keep v) : Walk R keep v v 0
  | cons (v : Node) (o : Op) {z : Node} {s : ℤ}
      (hv : keep v) (tail : Walk R keep (advance R v o) z s) :
      Walk R keep v z (weight R v o + s)

def Legal (R k : ℕ) (v : Node) : Prop :=
  v.phase ≤ R ∧ v.x ≤ R * k ∧ y R v ≤ (R + 1) * k

def Strip (R k : ℕ) (lo : ℤ) (w : ℕ) (v : Node) : Prop :=
  Legal R k v ∧ lo ≤ diag R v ∧ diag R v ≤ lo + (w : ℤ)

def Scores (R k : ℕ) : Set ℤ :=
  {s | ∃ a b, a.mode = .pair ∧ Walk R (Legal R k) a b s}

/-- Union over every possible translated band of `w+1` diagonals. -/
def BandScores (R k w : ℕ) : Set ℤ :=
  {s | ∃ lo a b, a.mode = .pair ∧ Walk R (Strip R k lo w) a b s}

def phaseValue (v : Node) : ℤ :=
  if v.mode = .ins then 0 else (v.phase : ℤ)

def globalPotential (v : Node) : ℤ := (v.block : ℤ) + phaseValue v

def bandPotential (R : ℕ) (v : Node) : ℤ := diag R v + phaseValue v

def origin : Node := ⟨0, 0, 0, .pair⟩

def blockNode (R b q : ℕ) (mode : Op) : Node := ⟨R * b + q, b, q, mode⟩

def endNode (R t : ℕ) : Node := blockNode R t R .pair

def bestFull (R k : ℕ) : ℤ := (R : ℤ) + (k : ℤ) - 1

def bestBand (R k w : ℕ) : ℤ := (R : ℤ) + (min w (k - 1) : ℕ)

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

private def runNode (x b q : ℕ) (m : Op) : Node :=
  ⟨x + q, b, q, if q = 0 then m else .pair⟩

/-- A literal run of r paired A's, with arbitrary preceding mode. -/
private theorem pair_run (R x b r : ℕ) (m : Op) (hr : r ≤ R)
    (keep : Node → Prop) (hk : ∀ q, q ≤ r → keep (runNode x b q m)) :
    Walk R keep (runNode x b 0 m) (runNode x b r m) (r : ℤ) := by
  revert hr hk
  induction r with
  | zero =>
      intro hr hk
      simpa using Walk.nil (runNode x b 0 m) (hk 0 (by omega))
  | succ r ih =>
      intro hr hk
      have hr' : r ≤ R := by omega
      have hq : r ≠ R := by omega
      have hrun := ih hr' (fun q h => hk q (by omega))
      have hn : advance R (runNode x b r m) .pair = runNode x b (r + 1) m := by
        simp [advance, nextBlock, nextPhase, runNode, hq, Nat.add_assoc]
      have hc : weight R (runNode x b r m) .pair = 1 := by
        simp [weight, runNode, hq]
      have he : Walk R keep (runNode x b r m) (runNode x b (r + 1) m) 1 := by
        rw [← hn, ← hc]
        apply Walk.single
        · exact hk r (by omega)
        · rw [hn]
          exact hk (r + 1) (by omega)
      simpa using hrun.trans he

theorem diag_blockNode (R b q : ℕ) (m : Op) :
    diag R (blockNode R b q m) = (b : ℤ) := by
  simp [diag, y, blockNode, Nat.add_mul] <;> ring

theorem blockNode_strip {R k w b q : ℕ} (hb : b < k) (hq : q ≤ R) (hw : b ≤ w)
    (m : Op) : Strip R k 0 w (blockNode R b q m) := by
  have hx : R * b + q ≤ R * k := by
    calc
      R * b + q ≤ R * (b + 1) := by nlinarith
      _ ≤ R * k := Nat.mul_le_mul_left R (by omega)
  have hy : (R + 1) * b + q ≤ (R + 1) * k := by
    calc
      (R + 1) * b + q ≤ (R + 1) * (b + 1) := by nlinarith
      _ ≤ (R + 1) * k := Nat.mul_le_mul_left (R + 1) (by omega)
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨hq, hx, hy⟩
  · rw [diag_blockNode]
    omega
  · rw [diag_blockNode]
    omega

/-- The witness aligns t+1 A-blocks and skips precisely the t intervening C's. -/
theorem witness_walk {R k w t : ℕ} (hR : 2 ≤ R) (ht : t < k) (hw : t ≤ w) :
    Walk R (Strip R k 0 w) origin (endNode R t) ((R : ℤ) + (t : ℤ)) := by
  revert ht hw
  induction t with
  | zero =>
      intro ht hw
      have hp := pair_run R 0 0 R .pair (le_refl R) (Strip R k 0 w)
        (fun q hq => by
          simpa [runNode, blockNode] using
            blockNode_strip (R := R) (k := k) (w := w) (b := 0)
              (by omega) hq (by omega) (if q = 0 then Op.pair else Op.pair))
      simpa [runNode, endNode, blockNode, origin] using hp
  | succ t ih =>
      intro ht hw
      have hprev := ih (by omega : t < k) (by omega : t ≤ w)
      let s : Node := blockNode R (t + 1) 0 .ins
      have hs : advance R (endNode R t) .ins = s := by
        simp [advance, nextBlock, nextPhase, endNode, blockNode, s, Nat.mul_add]
      have hc : weight R (endNode R t) .ins = 1 - (R : ℤ) := by
        simp [weight, endNode, blockNode]
      have hsg : Strip R k 0 w s := by
        exact blockNode_strip ht (by omega) hw .ins
      have hgap : Walk R (Strip R k 0 w) (endNode R t) s (1 - (R : ℤ)) := by
        rw [← hs, ← hc]
        apply Walk.single
        · exact hprev.last
        · rw [hs]
          exact hsg
      have hp := pair_run R (R * (t + 1)) (t + 1) R .ins (le_refl R)
        (Strip R k 0 w) (fun q hq => by
          simpa [runNode, blockNode] using
            blockNode_strip ht hq hw (if q = 0 then Op.ins else Op.pair))
      have hp' : Walk R (Strip R k 0 w) s (endNode R (t + 1)) (R : ℤ) := by
        simpa [runNode, s, endNode, blockNode, show R ≠ 0 by omega] using hp
      have hh := (hprev.trans hgap).trans hp'
      convert hh using 1 <;> push_cast <;> ring

theorem band_attains {R k w : ℕ} (hR : 2 ≤ R) (hk : 1 ≤ k) :
    bestBand R k w ∈ BandScores R k w := by
  let t := min w (k - 1)
  have ht : t < k := by
    have h := min_le_right w (k - 1)
    dsimp [t]
    omega
  have hw : t ≤ w := min_le_left _ _
  refine ⟨0, origin, endNode R t, rfl, ?_⟩
  exact witness_walk hR ht hw

theorem full_attains {R k : ℕ} (hR : 2 ≤ R) (hk : 1 ≤ k) :
    bestFull R k ∈ Scores R k := by
  have h := bandScores_subset R k (k - 1) (band_attains (w := k - 1) hR hk)
  convert h using 1 <;> simp [bestBand, bestFull] <;> omega

/-- Exact unrestricted affine local-alignment optimum, for every block count. -/
theorem exact_full {R k : ℕ} (hR : 2 ≤ R) (hk : 1 ≤ k) :
    IsGreatest (Scores R k) (bestFull R k) := by
  exact ⟨full_attains hR hk, fun _ hs => score_full_upper hR hk hs⟩

/-- Exact optimum even when the diagonal band's translation is chosen optimally. -/
theorem exact_band {R k w : ℕ} (hR : 2 ≤ R) (hk : 1 ≤ k) :
    IsGreatest (BandScores R k w) (bestBand R k w) := by
  exact ⟨band_attains hR hk, fun _ hs => score_band_upper hR hk hs⟩

/-- The full optimum is recovered precisely when the band's diagonal span is at least k-1. -/
theorem exact_recovery_iff {R k w : ℕ} (hR : 2 ≤ R) (hk : 1 ≤ k) :
    bestBand R k w = bestFull R k ↔ k - 1 ≤ w := by
  unfold bestBand bestFull
  by_cases h : k - 1 ≤ w
  · rw [min_eq_right h]
    omega
  · rw [min_eq_left (by omega : w ≤ k - 1)]
    omega

/-- Exact inversion for every attainable integer target, including targets below zero. -/
theorem target_iff {R k w : ℕ} (hR : 2 ≤ R) (hk : 1 ≤ k) (T : ℤ)
    (hT : T ≤ bestFull R k) :
    (∃ s ∈ BandScores R k w, T ≤ s) ↔ T ≤ (R : ℤ) + (w : ℤ) := by
  constructor
  · rintro ⟨s, ⟨lo, a, b, hm, hw⟩, hTs⟩
    have hu := score_strip_upper hR hw
    omega
  · intro hTw
    refine ⟨bestBand R k w, band_attains hR hk, ?_⟩
    unfold bestBand bestFull at *
    by_cases h : w ≤ k - 1
    · rw [min_eq_left h]
      exact hTw
    · rw [min_eq_right (by omega : k - 1 ≤ w)]
      omega

/-- For a natural target T not exceeding the full optimum, the least span is T-R
with natural subtraction. This is a constructive minimum, not just a bound. -/
theorem minimum_span {R k T : ℕ} (hR : 2 ≤ R) (hk : 1 ≤ k)
    (hT : (T : ℤ) ≤ bestFull R k) :
    IsLeast {w : ℕ | ∃ s ∈ BandScores R k w, (T : ℤ) ≤ s} (T - R) := by
  constructor
  · exact (target_iff (w := T - R) hR hk T hT).2 (by omega)
  · intro w hw
    have h := (target_iff (w := w) hR hk T hT).1 hw
    omega

/-- Exact rational retained-score criterion; widths count diagonal span. -/
theorem retained_fraction_iff {R k w : ℕ} (hR : 2 ≤ R) (hk : 1 ≤ k)
    (α : ℚ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    α * (bestFull R k : ℚ) ≤ (bestBand R k w : ℚ) ↔
      α * (bestFull R k : ℚ) ≤ (R : ℚ) + (w : ℚ) := by
  by_cases h : w ≤ k - 1
  · simp [bestBand, min_eq_left h]
  · have hw : k - 1 ≤ w := by omega
    have hf : bestBand R k w = bestFull R k := (exact_recovery_iff hR hk).2 hw
    have hp : (0 : ℚ) ≤ (bestFull R k : ℚ) := by
      have hi : (0 : ℤ) ≤ bestFull R k := by unfold bestFull; omega
      exact_mod_cast hi
    have ha : α * (bestFull R k : ℚ) ≤ (bestFull R k : ℚ) := by nlinarith
    have hb : (bestFull R k : ℚ) ≤ (R : ℚ) + (w : ℚ) := by
      have hi : bestFull R k ≤ (R : ℤ) + (w : ℤ) := by unfold bestFull; omega
      exact_mod_cast hi
    rw [hf]
    exact iff_of_true ha (ha.trans hb)

/-- A finite reciprocal-factor obstruction, avoiding any unformalized asymptotics. -/
theorem reciprocal_loss (R w N : ℕ) (hR : 2 ≤ R) (hN : 1 ≤ N) :
    let k := N * (w + R) + 1
    (N : ℤ) * bestBand R k w < bestFull R k := by
  dsimp
  have hu : bestBand R (N * (w + R) + 1) w ≤ (R : ℤ) + (w : ℤ) := by
    unfold bestBand
    have hh := min_le_left w (N * (w + R) + 1 - 1)
    omega
  have hn : 0 ≤ (N : ℤ) := by omega
  have hm := mul_le_mul_of_nonneg_left hu hn
  unfold bestFull
  push_cast at *
  nlinarith

end BandLossChallenge
