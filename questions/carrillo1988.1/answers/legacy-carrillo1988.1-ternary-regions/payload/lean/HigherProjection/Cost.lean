module
public import HigherProjection.Gadget
public section
namespace HigherProjection
variable {V : Type*} [Fintype V]

private def selected (x : V → Bool) (b : Bool) : Option V ≃ {q : Wire V // encode x q=b} where
  toFun
    | none => ⟨if b then .hi else .lo,by cases b <;> rfl⟩
    | some v => ⟨.atom v (x v==b),by cases eq : x v <;> cases b <;> simp [encode,val,eq]⟩
  invFun q := match q.1 with | .atom v _ => some v | _ => none
  left_inv a := by cases a with
                   | none => cases b <;> rfl
                   | some v => rfl
  right_inv q := by
    rcases q with ⟨q,h⟩
    apply Subtype.ext
    cases q with
    | lo => cases b <;> simp_all [encode] <;> simp [encode] at h
    | hi => cases b <;> simp_all [encode] <;> simp [encode] at h
    | atom v sign => cases hv : x v <;> cases b <;> cases sign <;> simp_all [encode,val] <;> simp [encode,val,hv] at h

/-- Every additional allowed path has the same two-column unit sum-of-pairs score. -/
theorem alternative_cost (F : List (Clause V)) (m : Wire V → Bool) (mid : middle F m) :
    twoColumnCost m = 2*(Fintype.card V+1)^2 := by
  classical
  obtain ⟨x,⟨_,rfl⟩,_⟩ := (intermediate_iff _ _).mp mid
  have count (b : Bool) : Fintype.card {q : Wire V // encode x q=b} = Fintype.card V+1 := by
    rw [← Fintype.card_congr (selected x b)]
    simp
  simp [twoColumnCost,count,pow_two,Nat.mul_assoc]

end HigherProjection
