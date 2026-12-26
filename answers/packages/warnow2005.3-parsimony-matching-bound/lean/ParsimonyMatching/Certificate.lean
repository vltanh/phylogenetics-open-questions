module

public import ParsimonyMatching.Blocks
public import ParsimonyMatching.Panel

@[expose] public noncomputable section

open ParsimonyMatching Finset

namespace ParsimonyMatchingProof

/-- `thm:matching` The constrained optimum in the binary change model. -/
theorem binary_matching_optimum {X : Type} [Fintype X] [DecidableEq X]
    (weight : Finset X → ℚ) (edges required : Finset (Finset X))
    (y : Finset X) (p : Finset (Finset ↥y))
    (hx : 5 ≤ Fintype.card X) (hy : 3 ≤ y.card)
    (hedge : ∀ u ∈ edges, u.card = 2 ∧ 0 < weight u)
    (hf : ∃ full, feasible required y p full) :
    ∃ m full, m ⊆ allowed edges required y p ∧ isMatching m ∧
      (∀ m', m' ⊆ allowed edges required y p → isMatching m' →
        weightOf weight m' ≤ weightOf weight m) ∧
      feasible required y p full ∧
      binaryScore weight edges full = 2 * weightOf weight edges - weightOf weight m ∧
      ∀ g, feasible required y p g → binaryScore weight edges full ≤ binaryScore weight edges g := by
  obtain ⟨m,full,hs,hm,hopt,hf,_,he,hmin⟩ :=
    exact_matching_bound weight edges required y p hx hy hedge hf
  refine ⟨m,full,hs,hm,hopt,hf,?_⟩
  simp_rw [fun g => binary_score_eq weight edges g hx (fun _ h => (hedge _ h).1)]
  exact ⟨he,hmin⟩

/-- `prop:recode` Summing indicator minima from the edge changes of a multistate assignment. -/
theorem recoding_edges {X : Type} [Fintype X] [DecidableEq X]
    {State : Type} [Fintype State] [DecidableEq State]
    (full : Finset (Finset X)) (leaf : X → State) (left right : Finset X → State)
    (hreal : ∀ a, changeRealizes full (univ.filter fun x => leaf x = a)
      ((edgeSet full).filter fun e => ¬(left e = a ↔ right e = a))) :
    (∑ a : State, (binaryLength full (univ.filter fun x => leaf x = a) : ℚ)) / 2 ≤
      ∑ e ∈ edgeSet full, if left e = right e then (0 : ℚ) else 1 := by
  let induced := fun a => ∑ e ∈ edgeSet full,
    if left e = a ↔ right e = a then (0:ℚ) else 1
  refine indicator_score_bound _ _ induced ?_ ?_
  · intro a
    have h := length_ub (hreal a)
    have he : induced a =
        (((edgeSet full).filter fun e => ¬(left e = a ↔ right e = a)).card : ℚ) := by
      rw [← sum_boole]
      simp [induced]
    rw [he]; exact_mod_cast h
  unfold induced
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun e _ => ?_
  rw [indicator_edge_identity]
  split <;> simp

/-- `prop:cuts` Arbitrary nonnegative cut charges can be certified edgewise. -/
theorem recoding_cuts {State Cut Edge : Type} [DecidableEq State]
    (edges : Finset Edge) (cuts : Finset Cut) (left right : Edge → State)
    (encode : Cut → State → Bool) (cost lower : Cut → ℚ) (weight : ℚ)
    (hn : ∀ c ∈ cuts, 0 ≤ cost c)
    (hp : ∀ a b : State, a ≠ b →
      (∑ c ∈ cuts, if encode c a = encode c b then 0 else cost c) ≤ weight)
    (hl : ∀ c ∈ cuts, lower c ≤
      ∑ e ∈ edges, if encode c (left e) = encode c (right e) then (0:ℚ) else 1) :
    (∑ c ∈ cuts, cost c * lower c) ≤
      weight * ∑ e ∈ edges, if left e = right e then (0 : ℚ) else 1 := by
  refine (sum_le_sum fun c hc => mul_le_mul_of_nonneg_left (hl c hc) (hn c hc)).trans ?_
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_le_sum fun e _ => ?_
  by_cases h : left e = right e
  · simp [h]
  simpa [h,mul_ite] using hp _ _ h

end ParsimonyMatchingProof
