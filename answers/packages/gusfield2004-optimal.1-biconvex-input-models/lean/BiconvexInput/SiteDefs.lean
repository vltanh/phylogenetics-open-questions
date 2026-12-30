module

public import BiconvexInput.Defs

@[expose] public section
namespace BiconvexInput

def conflict {A V : Type*} (M : A → V → Prop) (x y : V) : Prop :=
  (∃ a, M a x ∧ M a y) ∧ (∃ a, M a x ∧ ¬ M a y) ∧ (∃ a, ¬ M a x ∧ M a y)

abbrev Records {L R : Type*} (E : BiGraph L R) :=
  (L ⊕ R) ⊕ {c : L × R // E c.1 c.2}

def includePair {L R : Type*} (E : BiGraph L R) (d : Option (L × R)) : BiGraph L R :=
  fun x y => E x y ∨ d = some (x,y)

def sites {L R : Type*} (E : BiGraph L R) (d : Option (L × R)) :
    Records E → L ⊕ R → Prop
  | .inl (.inl a), .inl x => x = a
  | .inl (.inl a), .inr y => d = some (a,y)
  | .inl (.inr _), .inl _ => False
  | .inl (.inr b), .inr y => y = b
  | .inr e, .inl x => x = e.val.1
  | .inr e, .inr y => y = e.val.2

def siteCell {L R : Type*} (E : BiGraph L R) (c : L × R) : Records E × (L ⊕ R) :=
  (.inl (.inl c.1),.inr c.2)

noncomputable def siteOracle {L R : Type*} (E : BiGraph L R) (d : Option (L × R))
    (c : Records E × (L ⊕ R)) : Bool := by
  classical
  exact decide (sites E d c.1 c.2)

end BiconvexInput
