module

public import ExplicitCover.Steps

set_option autoImplicit false

@[expose] public section

namespace ExplicitCover
open ExplicitCover.Tree Finset

variable {T U V W : Tree} {p q : Pick} {A X Y : Finset ℕ} {x y z : ℕ}
    {S L R : List Pick} {b d : Bool}
variable {p' u v : Position} {o l r : Orientation}

def shift (p : Position) (o : Orientation) : Orientation := fun q => o (p ++ q)

def branch (d : Bool) (l r : Orientation) : Orientation
  | [] => d
  | false::p => l p
  | true::p => r p

@[simp] lemma shift_false : shift [false] (branch d l r) = l := rfl
@[simp] lemma shift_true : shift [true] (branch d l r) = r := rfl

lemma shift_append (p q : Position) (o : Orientation) :
    shift (p ++ q) o = shift q (shift p o) := by
  funext u
  simp [shift]

def tag (p : Position) (t : Position × Bool) : Position × Bool := (p ++ t.1, t.2)

lemma prefix_profile (T : Tree) (p q : Position) (A : Finset ℕ) (b : Bool) :
    T.profileFrom (p ++ q) A b = (T.profileFrom q A b).map (tag p) := by
  induction T generalizing q b with
  | tip => simp [profileFrom]
  | fork a c ha hc =>
    rw [profileFrom, profileFrom]
    split
    · cases b <;> simp [tag, ← hc]
    split
    · cases b <;> simp [tag, ← ha]
    simp [← ha, ← hc]

lemma profile_shift (T : Tree) (p : Position) (A : Finset ℕ) (b : Bool) :
    T.profileFrom p A b = (T.profile A b).map (tag p) := by
  simpa [profile] using prefix_profile T p [] A b

@[simp] lemma extends_append (o : Orientation) (l r : List (Position × Bool)) :
    Extends o (l ++ r) ↔ Extends o l ∧ Extends o r := by
  simp [Extends, or_imp, forall_and]

lemma extends_prefix (T : Tree) (p : Position) (A : Finset ℕ) (b : Bool) (o : Orientation) :
    Extends o (T.profileFrom p A b) ↔ Extends (shift p o) (T.profile A b) := by
  rw [profile_shift]
  constructor
  · exact fun h q k => h _ (List.mem_map_of_mem k)
  intro h q k
  obtain ⟨t,n,rfl⟩ := List.mem_map.mp k
  exact h t n

lemma extends_one (o : Orientation) (d b : Bool) :
    Extends o (if b then [([],d)] else []) ↔ (b = true → o [] = d) := by
  cases b <;> simp [Extends]

lemma extends_left (a : U.leaves ∩ A ≠ ∅) (e : V.leaves ∩ A = ∅) :
    Extends o ((fork U V).profile A b) ↔
    (b = true → o [] = false) ∧ Extends (shift [false] o) (U.profile A b) := by
  rw [profile, profileFrom, ite_eq_right a, ite_eq_left e,extends_append,extends_one,extends_prefix]
  rfl

lemma extends_right (a : U.leaves ∩ A = ∅) :
    Extends o ((fork U V).profile A b) ↔
    (b = true → o [] = true) ∧ Extends (shift [true] o) (V.profile A b) := by
  rw [profile, profileFrom, ite_eq_left a,extends_append,extends_one,extends_prefix]
  rfl

lemma extends_both (a : U.leaves ∩ A ≠ ∅) (e : V.leaves ∩ A ≠ ∅) :
    Extends o ((fork U V).profile A b) ↔
    Extends (shift [false] o) (U.profile A true) ∧
    Extends (shift [true] o) (V.profile A true) := by
  rw [profile, profileFrom, ite_eq_right a, ite_eq_right e, extends_append,extends_prefix,extends_prefix]
  rfl

lemma single_feasible (T : Tree) (A : Finset ℕ) (b : Bool) :
    ∃ o, Extends o (T.profile A b) := by
  induction T generalizing b with
  | tip x => exact ⟨fun _ => false,by simp [Extends, profile, profileFrom]⟩
  | fork a c ha hc =>
    by_cases u : a.leaves ∩ A = ∅
    · obtain ⟨s,h⟩ := hc b
      exact ⟨branch true s s,(extends_right u).mpr ⟨fun _ => rfl,h⟩⟩
    by_cases v : c.leaves ∩ A = ∅
    · obtain ⟨s,h⟩ := ha b
      exact ⟨branch false s s,(extends_left u v).mpr ⟨fun _ => rfl,h⟩⟩
    obtain ⟨s,h⟩ := ha true
    obtain ⟨t,k⟩ := hc true
    exact ⟨branch false s t,(extends_both u v).mpr ⟨h,k⟩⟩

lemma canonical_shift (T : Tree) (p q : Position) (o : Orientation) :
    T.canonicalFrom (p ++ q) o = T.canonicalFrom q (shift p o) := by
  induction T generalizing q with
  | tip => rfl
  | fork a b h k =>
    rw [canonicalFrom, canonicalFrom, List.append_assoc, List.append_assoc, h, k]
    rfl

abbrev lastLeaf (T : Tree) (o : Orientation) := (T.canonicalFrom [] o).2

lemma canonical_rule (U V : Tree) (o : Orientation) :
    let l := shift [false] o
    let r := shift [true] o
    (fork U V).canonical o = U.canonical l ++ V.canonical r ++
      [cross (lastLeaf U l) (lastLeaf V r) (o [])] ∧
    lastLeaf (fork U V) o = win (lastLeaf U l) (lastLeaf V r) (o []) := by
  have eq (T : Tree) (p : Position) : T.canonicalFrom p o = T.canonicalFrom [] (shift p o) := by
    simpa using canonical_shift T p [] o
  have l := eq U [false]
  have r := eq V [true]
  simp only [canonical,lastLeaf,canonicalFrom,List.nil_append,l,r]
  cases o [] <;> exact ⟨rfl,rfl⟩

end ExplicitCover
