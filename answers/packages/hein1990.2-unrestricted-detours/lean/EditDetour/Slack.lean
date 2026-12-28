module
public import EditDetour.Graph
public section
namespace EditDetour

private theorem direct {A} [DecidableEq A] {r x y z d} (f : @Fork A _ r x y z d) :
    ∃ n ≤ d, Arm x y n := by
  induction f with
  | nil => exact ⟨0,by omega,.nil⟩
  | left a _ ih => obtain ⟨n,hn,h⟩ := ih; exact ⟨_,by simp [armCost]; omega,.emit a none h⟩
  | right b _ ih => obtain ⟨n,hn,h⟩ := ih; exact ⟨_,by omega,.skip b h⟩
  | emit c a b _ _ ih =>
    obtain ⟨n,hn,h⟩ := ih
    cases a with
    | none =>
      cases b with
      | none => exact ⟨n,by simp [armCost]; omega,h⟩
      | some b => exact ⟨_,by simp [armCost]; omega,.skip b h⟩
    | some a =>
      cases b with
      | none => exact ⟨_,by simp [armCost]; omega,.emit a none h⟩
      | some b =>
        refine ⟨_,?_,.emit a (some b) h⟩
        simp only [armCost]
        split_ifs <;> simp_all <;> omega

theorem one_slack {A} [DecidableEq A] (X Y : List A → Prop) (D : Nat)
    (lower : ∀ x y, X x → Y y → D ≤ edit x y) (z : List A) :
    (∃ x y, X x ∧ Y y ∧ edit z x + edit z y ≤ D+1) ↔
      ∃ x y d, X x ∧ Y y ∧ Fork true x y z d ∧ d ≤ D+1 := by
  rw [unrestricted]
  constructor
  · rintro ⟨x,y,v,d,hx,hy,sub,f,h⟩
    obtain ⟨n,hd,a⟩ := direct f
    have hD := (lower x y hx hy).trans (((pair_optimum x y).2 _ a).trans hd)
    have eq := sub.eq_of_length_le (by omega)
    subst v
    exact ⟨x,y,d,hx,hy,f,by omega⟩
  · rintro ⟨x,y,d,hx,hy,f,hd⟩
    exact ⟨x,y,z,d,hx,hy,.refl _,f,by omega⟩

private theorem empty_regular {A} [DecidableEq A] {x y z : List A} {d}
    (f : Fork true x y z d) (h : x = []) (j : y = []) : z = [] := by
  induction f with
  | nil => rfl
  | left a _ _ => cases h
  | right b _ _ => cases j
  | emit c a b ok _ _ =>
    cases a <;> cases b <;> simp_all [prepend]

theorem two_slack {A} [DecidableEq A] (a : A) :
    Fork false [] [] [a] 2 ∧ ∀ d, ¬ Fork true [] [] [a] d := by
  refine ⟨.emit a none none (by simp) .nil,?_⟩
  intro d h
  cases empty_regular h rfl rfl

end EditDetour
