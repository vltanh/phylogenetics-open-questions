module
public import AlloppPrior.Histories

@[expose] public section

open scoped Classical

namespace AlloppPrior
open scoped BigOperators

/-- A donor-parent pair with different endpoints records its orientation without ambiguity. -/
theorem orientPair_injective {A : Type*} (p : A × A) (hp : p.1 ≠ p.2) :
    Function.Injective (orientPair p) := by
  intro b c h
  cases b <;> cases c
  · rfl
  · exact (hp (congrArg Prod.fst h)).elim
  · exact (hp (congrArg Prod.fst h).symm).elim
  · rfl

/-- Distinct choices of the observable donor orientations give distinct marked networks. -/
theorem markingVector_injective {I : Type*} (p : I → ℕ × ℕ) :
    Function.Injective (markingVector p) := by
  classical
  intro b c h
  funext i
  have hi := congrFun h i.1
  simp only [markingVector, dite_eq_left i.2] at hi
  exact orientPair_injective (p i.1) i.2 hi

/-- Every orientation of the paired donor endpoints is represented. -/
theorem markingVector_complete {I : Type*} (p v : I → ℕ × ℕ)
    (hv : ∀ i, v i = p i ∨ v i = ((p i).2, (p i).1)) :
    ∃ b : OrientationIndex p → Bool, markingVector p b = v := by
  classical
  let b : OrientationIndex p → Bool := fun i => if v i.1 = p i.1 then false else true
  refine ⟨b, ?_⟩
  funext i
  by_cases hi : (p i).1 ≠ (p i).2
  · simp only [markingVector, dite_eq_left hi, b]
    by_cases he : v i = p i
    · simp [he, orientPair]
    · have he' : v i = ((p i).2, (p i).1) := (hv i).resolve_left he
      rw [ite_eq_right he]
      exact he'.symm
  · have heq : (p i).1 = (p i).2 := not_ne_iff.mp hi
    simp only [markingVector, dite_eq_right hi]
    rcases hv i with he | he
    · exact he.symm
    · exact (show p i = ((p i).2, (p i).1) from Prod.ext heq heq.symm).trans he.symm

/-- This is 2^(H-s), where s counts the hybrid donor-foot sibling pairs. -/
theorem distinct_markings {I : Type*} [Fintype I] (p : I → ℕ × ℕ) :
    (Finset.univ.image (markingVector p)).card = 2 ^ Fintype.card (OrientationIndex p) := by
  classical
  rw [Finset.card_image_of_injective _ (markingVector_injective p)]
  simp

/-- Counting marked lifts multiplies the shared density by the exact fibre size. -/
theorem quotient_density {I : Type*} [Fintype I] (p : I → ℕ × ℕ) (density : ℝ) :
    (∑ _b : OrientationIndex p → Bool, density) =
      (2 : ℝ) ^ Fintype.card (OrientationIndex p) * density := by
  classical
  simp [nsmul_eq_mul]

/-- Parent-time constraints are insensitive to which donor leg is called left. -/
theorem orientPair_temporal {A : Type*} [LinearOrder A] (p : A × A) (b : Bool) (h : A) :
    (h < (orientPair p b).1 ∧ h < (orientPair p b).2) ↔ (h < p.1 ∧ h < p.2) := by
  cases b <;> simp [orientPair, and_comm]

/-- Parent incidence, hence every parent's indegree in the backward graph, is preserved. -/
theorem orientPair_incidence {A : Type*} [DecidableEq A] (p : A × A) (b : Bool) (x : A) :
    (if (orientPair p b).1 = x then 1 else 0 : ℕ) +
      (if (orientPair p b).2 = x then 1 else 0 : ℕ) =
    (if p.1 = x then 1 else 0) + (if p.2 = x then 1 else 0) := by
  cases b <;> simp [orientPair, Nat.add_comm]

/-- Marginalization over the finite orientation fibres preserves total integrated mass. -/
theorem fibre_mass_preserved {A B : Type*} [Fintype A] [Fintype B] [DecidableEq B]
    (w : A → ℝ) (key : A → B) : (∑ b, fibreMass w key b) = ∑ a, w a := by
  unfold fibreMass
  rw [Finset.sum_comm]
  simp

/-- Exact reweighting to any desired supported origin-count law, with no unknown constant. -/
theorem retarget_fibre {A B : Type*} [Fintype A] [DecidableEq B]
    (w : A → ℝ) (key : A → B) (old target : B → ℝ) (b : B)
    (hold : fibreMass w key b = old b) (hb : old b ≠ 0) :
    fibreMass (retarget w key old target) key b = target b := by
  unfold fibreMass retarget
  calc
    (∑ x, if key x = b then w x * target (key x) / old (key x) else 0) =
        ∑ x, (if key x = b then w x else 0) * target b / old b := by
      apply Finset.sum_congr rfl
      intro x hx
      by_cases h : key x = b <;> simp [h]
    _ = (∑ x, if key x = b then w x else 0) * target b / old b := by
      rw [← Finset.sum_div, ← Finset.sum_mul]
    _ = old b * target b / old b := by rw [← fibreMass, hold]
    _ = target b := by field_simp

/-- The retargeted prior is normalized across all its different dimensions. -/
theorem retarget_normalized {A B : Type*} [Fintype A] [Fintype B] [DecidableEq B]
    (w : A → ℝ) (key : A → B) (old target : B → ℝ)
    (hold : ∀ b, fibreMass w key b = old b) (hpos : ∀ b, old b ≠ 0)
    (htarget : ∑ b, target b = 1) : (∑ x, retarget w key old target x) = 1 := by
  rw [← fibre_mass_preserved (retarget w key old target) key]
  have h : (∑ b, fibreMass (retarget w key old target) key b) = ∑ b, target b := by
    apply Finset.sum_congr rfl
    intro b hb
    exact retarget_fibre w key old target b (hold b) (hpos b)
  exact h.trans htarget

/-- The conditional law is retained in every count class with positive target mass. -/
theorem retarget_conditionals {A B : Type*}
    (w : A → ℝ) (key : A → B) (old target : B → ℝ) (x : A)
    (hold : old (key x) ≠ 0) (htarget : target (key x) ≠ 0) :
    retarget w key old target x / target (key x) = w x / old (key x) := by
  unfold retarget
  field_simp

end AlloppPrior
