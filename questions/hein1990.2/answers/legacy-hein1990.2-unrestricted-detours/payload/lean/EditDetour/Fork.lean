module
public import EditDetour.Defs
public section
namespace EditDetour

theorem pair_optimum {A} [DecidableEq A] (z x : List A) :
    Arm z x (edit z x) ∧ ∀ c, Arm z x c → edit z x ≤ c := by
  have empty (x : List A) : ∃ n, Arm [] x n := by
    induction x with
    | nil => exact ⟨0,.nil⟩
    | cons a xs ih => obtain ⟨_,h⟩ := ih; exact ⟨_,.skip a h⟩
  have any (z : List A) : ∃ n, Arm z x n := by
    induction z with
    | nil => exact empty x
    | cons c zs ih => obtain ⟨_,h⟩ := ih; exact ⟨_,.emit c none h⟩
  exact ⟨Nat.sInf_mem (s := {n | Arm z x n}) (any z), fun _ h => Nat.sInf_le h⟩

private theorem extract {A} [DecidableEq A] {r x y z n} (f : @Fork A _ r x y z n) :
    ∃ p q, Arm z x p ∧ Arm z y q ∧ n = p+q := by
  induction f with
  | nil => exact ⟨0,0,.nil,.nil,rfl⟩
  | left a _ ih => obtain ⟨p,q,h,j,rfl⟩ := ih; exact ⟨_,_,.skip a h,j,by omega⟩
  | right a _ ih => obtain ⟨p,q,h,j,rfl⟩ := ih; exact ⟨_,_,h,.skip a j,by omega⟩
  | emit c a b _ _ ih =>
    obtain ⟨p,q,h,j,rfl⟩ := ih
    exact ⟨_,_,.emit c a h,.emit c b j,by omega⟩

private theorem sync {A} [DecidableEq A] {z x y : List A} {p q : Nat}
    (n : Nat) (bound : z.length+x.length+y.length ≤ n) (h : Arm z x p) (j : Arm z y q) :
    Fork false x y z (p+q) := by
  induction n generalizing z x y p q with
  | zero =>
    have z0 : z = [] := List.length_eq_zero_iff.mp (by omega)
    have x0 : x = [] := List.length_eq_zero_iff.mp (by omega)
    have y0 : y = [] := List.length_eq_zero_iff.mp (by omega)
    subst z; subst x; subst y
    cases h with
    | nil => cases j with | nil => exact .nil
  | succ n ih =>
    cases h with
    | nil =>
      cases j with
      | nil => exact .nil
      | skip b j =>
        have e := (Fork.right b (ih (by simp_all <;> omega) Arm.nil j))
        simpa using e
    | skip a h =>
      have e := Fork.left a (ih (by simp_all <;> omega) h j)
      simpa [Nat.add_assoc] using e
    | emit c a h =>
      cases j with
      | skip b j =>
        have e := Fork.right b (ih (by simp_all <;> omega) (.emit c a h) j)
        convert e using 1 <;> omega
      | emit _ b j =>
        have e := @Fork.emit _ _ false _ _ _ _ c a b (by simp) (ih (by
          cases a <;> cases b <;> simp_all [prepend] <;> omega) h j)
        convert e using 1 <;> omega

theorem fork_optimum {A} [DecidableEq A] (z x y : List A) :
    Fork false x y z (edit z x + edit z y) ∧
      ∀ n, Fork false x y z n → edit z x + edit z y ≤ n := by
  refine ⟨sync _ (le_refl _) (pair_optimum z x).1 (pair_optimum z y).1,?_⟩
  intro n f
  obtain ⟨p,q,h,j,rfl⟩ := extract f
  exact Nat.add_le_add ((pair_optimum z x).2 _ h) ((pair_optimum z y).2 _ j)

private theorem remove {A} [DecidableEq A] {x y z : List A} {n} (f : Fork false x y z n) :
    ∃ v d, v.Sublist z ∧ Fork true x y v d ∧ n = d + 2*(z.length-v.length) := by
  induction f with
  | nil => exact ⟨[],0,.slnil,.nil,rfl⟩
  | left a _ ih =>
    obtain ⟨v,d,h,j,e⟩ := ih
    exact ⟨v,_,h,.left a j,by omega⟩
  | right b _ ih =>
    obtain ⟨v,d,h,j,e⟩ := ih
    exact ⟨v,_,h,.right b j,by omega⟩
  | emit c a b _ _ ih =>
    obtain ⟨v,d,h,j,e⟩ := ih
    cases a <;> cases b
    · refine ⟨v,d,h.cons c,j,?_⟩
      simp only [armCost,List.length_cons]
      have := h.length_le
      omega
    all_goals
      exact ⟨c::v,_,h.cons_cons c,.emit c _ _ (by simp) j,by simp only [List.length_cons]; omega⟩

private theorem expand {A} [DecidableEq A] {x y v : List A} {d} (f : Fork true x y v d) :
    ∀ {z}, v.Sublist z → Fork false x y z (d+2*(z.length-v.length)) := by
  induction f with
  | nil =>
    intro z _
    induction z with
    | nil => exact .nil
    | cons c zs ih =>
      have e := @Fork.emit _ _ false _ _ _ _ c none none (by simp) (ih (List.nil_sublist _))
      simpa [armCost, prepend, Nat.mul_add,Nat.add_comm] using e
  | left a _ ih =>
    intro z hz
    have e := Fork.left a (ih hz)
    convert e using 1 <;> omega
  | right b _ ih =>
    intro z hz
    have e := Fork.right b (ih hz)
    convert e using 1 <;> omega
  | @emit x y v d c a b _ f ih =>
    intro z hz
    induction z with
    | nil => cases hz
    | cons v' zs iz =>
      rcases List.sublist_cons_iff.mp hz with h | ⟨us,he,h⟩
      · have e := @Fork.emit _ _ false _ _ _ _ v' none none (by simp) (iz h)
        simp only [armCost,prepend] at e
        have := h.length_le
        have count : armCost c a + armCost c b + d + 2*((v'::zs).length - (c::v).length) =
            1+1+(armCost c a + armCost c b + d + 2*(zs.length-(c::v).length)) := by
          simp only [List.length_cons] at *
          omega
        rw [count]
        exact e
      · cases he
        have e := @Fork.emit _ _ false _ _ _ _ c a b (by simp) (ih h)
        simpa only [List.length_cons, Nat.add_sub_add_right, Nat.add_assoc] using e

/-- Complete near-between language for arbitrary nonempty or empty endpoint languages. -/
theorem unrestricted {A} [DecidableEq A] (X Y : List A → Prop) (z : List A) (B : Nat) :
    (∃ x y, X x ∧ Y y ∧ edit z x + edit z y ≤ B) ↔
      ∃ x y v d, X x ∧ Y y ∧ v.Sublist z ∧ Fork true x y v d ∧
        d+2*(z.length-v.length) ≤ B := by
  constructor
  · rintro ⟨x,y,hx,hy,hB⟩
    obtain ⟨v,d,sub,f,eq⟩ := remove (fork_optimum z x y).1
    exact ⟨x,y,v,d,hx,hy,sub,f,eq ▸ hB⟩
  · rintro ⟨x,y,v,d,hx,hy,sub,f,lower⟩
    exact ⟨x,y,hx,hy,((fork_optimum z x y).2 _ (expand f sub)).trans lower⟩

end EditDetour
