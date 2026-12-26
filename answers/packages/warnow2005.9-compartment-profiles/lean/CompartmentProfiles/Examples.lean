module
public import CompartmentProfiles.Scenario

@[expose] public noncomputable section

open scoped BigOperators Topology
open CompartmentProfiles CompartmentProfiles.Tree Finset

namespace CompartmentProfilesProof

/-- `single` Any predetermined choices at the two ambiguous sites permit a strict quartet reversal. -/
theorem archetype_quartet_reversal (a b : Bool) :
    (∀ t, reversalExact a b t = (![6, 5, 6] : Fin 3 → ℕ) t) ∧
    (∀ t, reversalSingle a b t = (![4, 5, 6] : Fin 3 → ℕ) t) := by
  cases a <;> cases b <;> constructor <;> intro t <;> fin_cases t <;>
    simp [reversalExact,reversalSingle,Fin.sum_univ_succ] <;> decide

lemma ternary_min (f : Fin 3 → ℕ) :
    finiteMinimum f = min (f 0) (min (f 1) (f 2)) := by
  apply le_antisymm
  · exact le_min (min_le_at _ _) (le_min (min_le_at _ _) (min_le_at _ _))
  apply le_min_at
  intro i
  fin_cases i <;> simp only [Fin.zero_eta,Fin.mk_one,Fin.reduceFinMk] <;> omega

lemma profile_values :
    freeTripleProfile false false = 2 ∧ freeTripleProfile false true = 2 ∧
    freeTripleProfile true false = 2 ∧ freeTripleProfile true true = 3 := by
  simp only [freeTripleProfile,ternary_min]
  decide

/-- `two` Simultaneous topology choice produces a binary profile without an additive representation. -/
theorem smallest_binary_coupling :
    freeTripleProfile false false = 2 ∧ freeTripleProfile false true = 2 ∧
      freeTripleProfile true false = 2 ∧ freeTripleProfile true true = 3 ∧
      ¬ ∃ (a : ℝ) (f g : Bool → ℝ),
        ∀ x y, (freeTripleProfile x y : ℝ) = a + f x + g y := by
  obtain ⟨h1,h2,h3,h4⟩ := profile_values
  refine ⟨h1,h2,h3,h4,?_⟩
  rintro ⟨a,f,g,h⟩
  have u := h false false
  have v := h true true
  have s := h true false
  have t := h false true
  rw [h1] at u
  rw [h4] at v
  rw [h3] at s
  rw [h2] at t
  push_cast at *
  linarith

/-- `relax` Repeating one triple pattern attains one extra step per site. -/
theorem local_choice_sharp (n : ℕ) :
    let T := fun t : Fin 3 => rootedTriple (leaf 0) (leaf 1) (leaf 2) t
    let X := freeColumns 0
    (∀ t, treeScore X (T t) = 1) ∧
    (∑ _ : Fin n, unitMessage X (T 0) true) =
      finiteMinimum (fun t => ∑ _ : Fin n, unitMessage X (T t) true) + n := by
  intro T X
  have hv : ∀ t, unitMessage X (T t) true = if t = 2 then 1 else 2 := by
    intro t
    fin_cases t <;> decide
  refine ⟨fun t => ?_,?_⟩
  · fin_cases t <;> decide
  · simp [ternary_min,hv]
    omega

end CompartmentProfilesProof
