import NormalizedSP.Compression
import NormalizedSP.Conversion

namespace NormalizedSP

def totalWeight {q : ℕ} (weights : Fin q → ℕ) : ℕ := (List.ofFn weights).sum

theorem expand_length {R : Type*} (ys : List (ℕ × R)) :
    (expand ys).length = (ys.map Prod.fst).sum := by
  induction ys with
  | nil => rfl
  | cons y ys ih => rcases y with ⟨w, x⟩; simp [expand, ih]

theorem mem_expand {R : Type*} {ys : List (ℕ × R)} {w : ℕ} {x : R}
    (h : (w, x) ∈ ys) (hw : 0 < w) : x ∈ expand ys := by
  induction ys with
  | nil => simp at h
  | cons y ys ih =>
      rcases List.mem_cons.mp h with rfl | h
      · simp [expand, hw.ne']
      · have ht := ih h
        simp [expand, ht]

theorem columnWeight_expansion {A : Type*} [DecidableEq A] {q : ℕ}
    (weights : Fin q → ℕ) (c : Fin q → Option A) :
    columnWeight weights c = columnCost
      (expand (List.ofFn fun i => (weights i, c i))) := by
  exact (weighted_expansion discrete (fun x => by simp [discrete]) _).symm

theorem weighted_column_lower {A : Type*} [DecidableEq A] {q : ℕ}
    (weights : Fin q → ℕ) (hw : ∀ i, 0 < weights i)
    (c : Fin q → Option A) (i j : Fin q) (hneq : c i ≠ c j) :
    totalWeight weights - 1 ≤ columnWeight weights c := by
  let ys := List.ofFn fun i => (weights i, c i)
  have hi : c i ∈ expand ys := mem_expand (List.mem_ofFn.mpr ⟨i, rfl⟩) (hw i)
  have hj : c j ∈ expand ys := mem_expand (List.mem_ofFn.mpr ⟨j, rfl⟩) (hw j)
  have hb := nonconstant_column_lower (expand ys) ⟨c i, hi, c j, hj, hneq⟩
  rw [expand_length] at hb
  simpa [ys, totalWeight, columnWeight_expansion, List.map_ofFn, Function.comp_def] using hb

def weightedProject {A : Type*} [DecidableEq A] {q : ℕ}
    (weights : Fin q → ℕ) (c : Fin q → Option A) (i j : Fin q) : DriftStep :=
  ⟨advances (c i), advances (c j), columnWeight weights c⟩

theorem weighted_project_legal {A : Type*} [DecidableEq A] {q : ℕ}
    (weights : Fin q → ℕ) (hw : ∀ i, 0 < weights i)
    (c : Fin q → Option A) (i j : Fin q) :
    LegalStep (totalWeight weights) (weightedProject weights c i j) := by
  refine ⟨?_, ?_, ?_⟩
  · cases h : c i <;> simp [weightedProject, advances, h]
  · cases h : c j <;> simp [weightedProject, advances, h]
  · intro h
    apply weighted_column_lower weights hw c i j
    intro he
    exact h (by simp [weightedProject, he])

theorem weighted_trace_cost {A : Type*} [DecidableEq A] {q : ℕ}
    (weights : Fin q → ℕ) (cs : List (Fin q → Option A)) (i j : Fin q) :
    traceCost (cs.map fun c => weightedProject weights c i j) = columnsWeight weights cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
      simpa only [traceCost, List.map_cons, List.sum_cons, weightedProject, columnsWeight]
        using congrArg (fun v => columnWeight weights c + v) ih

theorem weighted_trace_drift {A : Type*} [DecidableEq A] {q : ℕ}
    (weights : Fin q → ℕ) (cs : List (Fin q → Option A)) (i j : Fin q) :
    drift (cs.map fun c => weightedProject weights c i j) =
      ((spellColumns cs i).length : ℤ) - (spellColumns cs j).length := by
  induction cs with
  | nil => simp [drift, spellColumns]
  | cons c cs ih =>
      simp only [List.map_cons, drift, List.sum_cons, weightedProject, spellColumns,
        List.length_append, Nat.cast_add] at *
      cases hi : c i <;> cases hj : c j <;>
        simp [hi, hj, advances] at * <;> omega

/-- Every actual weighted alignment of cost K lies in the normalized band. -/
theorem weighted_alignment_band {A : Type*} [DecidableEq A] {q : ℕ}
    (weights : Fin q → ℕ) (hw : ∀ i, 0 < weights i) (K : ℕ)
    (hm : 2 ≤ totalWeight weights) (cs : List (Fin q → Option A))
    (hcost : columnsWeight weights cs ≤ K) :
    AllowedPrefixes (inBand (K / (totalWeight weights - 1))) (fun _ => 0) cs := by
  intro pre post he i j
  have hb := prefix_band (totalWeight weights) K hm
    (pre.map fun c => weightedProject weights c i j)
    (post.map fun c => weightedProject weights c i j)
    (by
      intro s hs
      rw [← List.map_append] at hs
      obtain ⟨c, _, rfl⟩ := List.mem_map.mp hs
      exact weighted_project_legal weights hw c i j)
    (by
      rw [← List.map_append, weighted_trace_cost, ← he]
      exact hcost)
  simpa [weighted_trace_drift, prefixState] using hb

end NormalizedSP
