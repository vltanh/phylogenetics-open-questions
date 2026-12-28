import NormalizedSP.Lattice

namespace NormalizedSP

/-- The actual finite prefix states of the input that satisfy the searched band. -/
noncomputable def inputBandStates {q : ℕ} (lengths : Fin (q + 1) → ℕ) (B : ℕ) :
    Finset ((i : Fin (q + 1)) → Fin (lengths i + 1)) := by
  classical
  exact Finset.univ.filter (fun p => inBand B (fun i => (p i).val))

/-- Record the reference coordinate and each other coordinate's shifted offset.
    This is an explicit injection, not an assumed rectangular-state model. -/
noncomputable def inputBandCode {q : ℕ} (lengths : Fin (q + 1) → ℕ) (B : ℕ)
    (p : inputBandStates lengths B) :
    Fin (lengths 0 + 1) × (Fin q → Fin (2 * B + 1)) := by
  classical
  have hb : inBand B (fun i => (p.val i).val) :=
    (Finset.mem_filter.mp p.property).2
  refine ⟨p.val 0, fun i => ⟨(p.val i.succ).val + B - (p.val 0).val, ?_⟩⟩
  have hu : ((p.val i.succ).val : ℤ) - (p.val 0).val ≤ B :=
    le_trans Int.le_natAbs (by exact_mod_cast hb i.succ 0)
  omega

theorem inputBandCode_injective {q : ℕ} (lengths : Fin (q + 1) → ℕ) (B : ℕ) :
    Function.Injective (inputBandCode lengths B) := by
  classical
  intro p r he
  have href : (p.val 0).val = (r.val 0).val := by
    exact congrArg (fun z => z.1.val) he
  have hp : inBand B (fun i => (p.val i).val) :=
    (Finset.mem_filter.mp p.property).2
  have hr : inBand B (fun i => (r.val i).val) :=
    (Finset.mem_filter.mp r.property).2
  apply Subtype.ext
  funext i
  apply Fin.ext
  refine Fin.cases href (fun j => ?_) i
  have hoff : (p.val j.succ).val + B - (p.val 0).val =
      (r.val j.succ).val + B - (r.val 0).val :=
    congrArg (fun z => (z.2 j).val) he
  have hpLow : ((p.val 0).val : ℤ) - (p.val j.succ).val ≤ B :=
    le_trans Int.le_natAbs (by exact_mod_cast hp 0 j.succ)
  have hrLow : ((r.val 0).val : ℤ) - (r.val j.succ).val ≤ B :=
    le_trans Int.le_natAbs (by exact_mod_cast hr 0 j.succ)
  omega

/-- The concrete banded input lattice has at most the advertised number of states. -/
theorem input_band_state_count {q : ℕ} (lengths : Fin (q + 1) → ℕ) (B : ℕ) :
    (inputBandStates lengths B).card ≤ stateCount (lengths 0) (q + 1) B := by
  classical
  have h := Fintype.card_le_of_injective (inputBandCode lengths B)
    (inputBandCode_injective lengths B)
  simpa [stateCount] using h

end NormalizedSP
