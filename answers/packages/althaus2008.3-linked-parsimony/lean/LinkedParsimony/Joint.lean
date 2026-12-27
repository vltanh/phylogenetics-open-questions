module

public import LinkedParsimony.Histories
public import LinkedParsimony.Trees

set_option autoImplicit false

@[expose] public section

namespace LinkedParsimony

variable {A : Type*}

lemma bit_exact {r : ℕ} (cs : List CoordinateCost) (h : cs.length = r)
    (f : Cube r → ℚ) (x : Cube r) :
    bitStep cs h f x = minimum (fun y => f y + bitFee cs h y x) := by
  subst r
  exact transform_exact cs f x

/-- `thm:joint` Linked optimization with literal switched tree labellings at every site. -/
theorem linked_optimum [Fintype A] [Nonempty A] {r : ℕ} (a : A)
    (first : Cube r → Tree A) (sites : List (LinkedSite A r)) :
    ∃ x, realized a first sites x (minimum (linkedValue a first sites)) ∧
      ∀ y z, realized a first sites y z → minimum (linkedValue a first sites) ≤ z := by
  have h (x : Cube r) : realized a first sites x (linkedValue a first sites x) ∧
      ∀ z, realized a first sites x z → linkedValue a first sites x ≤ z := by
    induction sites generalizing x with
    | nil => exact (message_characterization (first x) (fun _ _ => 0) a _).mp rfl
    | cons u us ih =>
      let K := bitFee u.costs u.arity
      let v := linkedValue a first us
      let D (y) := v y + K y x
      let w := message (u.trees x) (fun _ _ => 0) a
      obtain ⟨i,m⟩ := (message_characterization (u.trees x) (fun _ _ => 0) a w).mp rfl
      have eq : linkedValue a first (u :: us) x = minimum D + w := by
        rw [linkedValue,bit_exact]
      rw [eq]
      constructor
      · obtain ⟨y,e⟩ := minimum_attained D
        exact ⟨y,v y,w,(ih y).1,i,congrArg (· + w) e.symm⟩
      intro z R
      rw [realized] at R
      obtain ⟨y,p,c,b,t,rfl⟩ := R
      exact add_le_add ((minimum_le D y).trans (add_le_add (ih y |>.2 p b) le_rfl)) (m _ t)
  obtain ⟨x,e⟩ := minimum_attained (linkedValue a first sites)
  exact ⟨x,e ▸ (h x).1,fun y z k => (minimum_le _ y).trans ((h y).2 _ k)⟩

end LinkedParsimony
