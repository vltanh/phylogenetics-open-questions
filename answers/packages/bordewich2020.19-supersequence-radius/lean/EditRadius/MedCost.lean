module

public import EditRadius.Space
public import EditRadius.Starts
public import EditRadius.MedianSearch
public import EditRadius.Minimum

@[expose] public noncomputable section

namespace EditRadius

open Finset

/-- **Equation 13** (`eq:mednodes`). Bounds on distinct candidates and visited states in the template search. -/
theorem median_nodes {I : Type} [Fintype I] (T : I → Word) (A : Finset ℕ) (i₀ : I) (d : ℕ)
    (insideT : ∀ i, inside A (T i)) (diam : ∀ i j, lev (T i) (T j) ≤ d) :
    (medCandidates (T i₀) T A (2*d)).card ≤ medWork (T i₀) T A (2*d) ∧
    medWork (T i₀) T A (2*d) ≤ medBound (2*d) A.card := by
  constructor
  · unfold medCandidates medWork
    exact card_biUnion_le.trans (sum_le_sum fun _ _ => card_image_le)
  let : Nonempty I := ⟨i₀⟩
  let W := T i₀
  let r := 2*d
  let z := fun i => shortTrace W A (T i)
  have size (i : I) : (z i).length ≤ r :=
    (trace_spec (W := W) (insideT i)).2.2.trans_le
      ((diam i₀ i).trans (Nat.le_mul_of_pos_left d (by decide)))
  have count : (templates W T A r).card ≤ templateBound r A.card :=
    template_bound W r _ A (eligible_count W r z size)
  let B := divisor (D r) (exponentLimit r) r * hitBound r
  calc
    _ ≤ ∑ _ ∈ templates W T A r, (B+1)^r := by
      unfold medWork
      refine sum_le_sum fun ss _ => ?_
      have moves := locate_bound (nodeFor W r z ss) T (D r) (exponentLimit r) r (hitBound r)
        (fun _ i => hits_count r (z i) (size i))
      exact visits_bound _ B moves r ∅
    _ = (templates W T A r).card * (B+1)^r := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ count

end EditRadius
