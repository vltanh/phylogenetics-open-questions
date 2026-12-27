module
public import Mathlib.Tactic

@[expose] public section
namespace CompleteQuartets
open Finset

inductive Tree (X : Type*)
  | leaf (x : X)
  | fork (l r : Tree X)
  deriving DecidableEq

variable {X Y : Type*} [DecidableEq X] [DecidableEq Y]

def leaves : Tree X → Finset X
  | .leaf x => {x}
  | .fork l r => leaves l ∪ leaves r

def Proper : Tree X → Prop
  | .leaf _ => True
  | .fork l r => Proper l ∧ Proper r ∧ Disjoint (leaves l) (leaves r)

abbrev Vote (X : Type*) := Fin 4 ↪ X

def support (q : Vote X) := univ.map q

/-- The split 01|23 is the observed quartet. A clade separates this vote
exactly when the intersection contains one of its two endpoint pairs. -/
def cut (S : Finset X) (q : Vote X) : Prop :=
  (q 0∈S ∧ q 1∈S ∧ q 2∉S ∧ q 3∉S) ∨ (q 2∈S ∧ q 3∈S ∧ q 0∉S ∧ q 1∉S)

def shows (q : Vote X) : Tree X → Prop
  | .leaf x => cut {x} q
  | .fork l r => cut (leaves l ∪ leaves r) q ∨ shows q l ∨ shows q r

def leavesO : Option (Tree X) → Finset X
  | none => ∅
  | some t => leaves t

def showsO (q : Vote X) : Option (Tree X)→Prop
  | none => False
  | some t => shows q t

def properO : Option (Tree X)→Prop
  | none => True
  | some t => Proper t

def join : Option (Tree X) → Option (Tree X) → Option (Tree X)
  | none,t | t,none => t
  | some l,some r => some (.fork l r)

@[simp] theorem leaves_join (l r : Option (Tree X)) : leavesO (join l r)=leavesO l ∪ leavesO r := by
  cases l <;> cases r <;> simp [leavesO,join,leaves]

theorem root_shows (q : Vote X) (t : Option (Tree X)) (h : cut (leavesO t) q) : showsO q t := by
  cases t with
  | none => simp [leavesO,cut] at h
  | some t => cases t with | leaf => exact h | fork => exact Or.inl h

@[simp] theorem shows_join (q : Vote X) (l r : Option (Tree X)) :
    showsO q (join l r) ↔ showsO q l ∨ showsO q r ∨ cut (leavesO l ∪ leavesO r) q := by
  cases l with
  | none =>
    cases r with
    | none => simp [join,showsO,leavesO,cut]
    | some r =>
      change shows q r ↔ False ∨ shows q r ∨ cut (∅ ∪ leaves r) q
      rw [empty_union]
      exact ⟨fun h=>Or.inr (Or.inl h),fun h=>h.elim False.elim (fun e=>e.elim id (root_shows q (some r)))⟩
  | some l =>
    cases r with
    | none =>
      change shows q l ↔ shows q l ∨ False ∨ cut (leaves l ∪ ∅) q
      rw [union_empty]
      exact ⟨Or.inl, fun h=>h.elim id (fun e=>e.elim False.elim (root_shows q (some l)))⟩
    | some r =>
      change (_ ∨ _ ∨ _) ↔ (_ ∨ _ ∨ _)
      tauto

theorem proper_join (l r : Option (Tree X)) (hl : properO l) (hr : properO r)
    (hd : Disjoint (leavesO l) (leavesO r)) : properO (join l r) := by
  cases l <;> cases r <;> simp_all [join,properO,leavesO,Proper]

def comb : List X → Option (Tree X)
  | [] => none
  | x::xs => join (some (.leaf x)) (comb xs)

@[simp] theorem leaves_comb (xs : List X) : leavesO (comb xs)=xs.toFinset := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [comb,leaves_join,ih]; simp [leavesO,leaves]

theorem proper_comb (xs : List X) (hn : xs.Nodup) : properO (comb xs) := by
  induction xs with
  | nil => trivial
  | cons x xs ih =>
    obtain ⟨nt,nd⟩ := List.nodup_cons.mp hn
    exact proper_join _ _ trivial (ih nd) (by rw [leaves_comb]; simpa [leavesO,leaves] using nt)

/-- One chosen quartet on each four-subset. Row order only selects the
matching by placing the two requested pairs at positions 01 and 23. -/
structure Complete (X : Type*) [DecidableEq X] [Fintype X] where
  rows : Finset (Vote X)
  unique : ∀ ⦃q q' : Vote X⦄, q∈rows → q'∈rows → support q=support q' → q=q'
  total : ∀ S : Finset X, S.card=4 → ∃ q∈rows,support q=S

noncomputable def score [Fintype X] (B : Complete X) (t : Option (Tree X)) : ℕ := by
  classical
  exact (B.rows.filter (fun q=>showsO q t)).card

end CompleteQuartets
