module

public import NetworkPrecision.Traverse

set_option autoImplicit false

@[expose] public section

namespace NetworkPrecision
noncomputable section
open Finset

open MeasureTheory ProbabilityTheory
open scoped Classical ENNReal NNReal

variable {n : ℕ} {X : Type} {N : BinaryNetwork n X} {i v p q w : Vertex n}
variable [Fintype X] [DecidableEq X] {u : Noise n (Fintype.card X)}
  {x y : Lineage X} {xs : Forest X} {b : Reticulation N → Bool}
  {t : Vertex n → Vertex n → ℝ} {st : State n X}
variable {γ : Vertex n → ℝ}

variable {C : Finset X} {a : X} {vs : List (Vertex n)}


omit [Fintype X] [DecidableEq X] in
lemma pick_mem (h : picked N b v w) : w ∈ N.parents v := by
  rcases N.cases v with ⟨e,_⟩|⟨p,e,_⟩|⟨p,q,e,_⟩
  · simp [picked,e] at h
  · simp [picked,e] at h
    simp [e,← h]
  · unfold picked at h
    split at h <;> simp [e] at h <;> simp [e,← h]

omit [Fintype X] [DecidableEq X] in
lemma pick_older (h : picked N b v w) : v < w := N.older _ _ (pick_mem h)

omit [Fintype X] [DecidableEq X] in
lemma up_root (N : BinaryNetwork n X) (b : Reticulation N → Bool) (v : Vertex n) :
    up N b v (Fin.last n) := by
  induction v using (wellFounded_gt (α := Vertex n)).induction with
  | h v ih =>
    rcases N.cases v with ⟨_,rfl,_⟩|⟨p,e,_⟩|⟨p,q,e,_⟩
    · exact .refl
    · have a : picked N b v p := by simp [picked,e]
      exact .head a (ih _ (pick_older a))
    · have a : picked N b v (if first N b v then p else q) := by
        unfold picked
        split <;> simp [e]
      exact .head a (ih _ (pick_older a))

def history (N : BinaryNetwork n X) (b : Reticulation N → Bool) (v : Vertex n) : Clades X :=
  univ.filter (fun C => C ≠ ∅ ∧ ∃ w, up N b w v ∧ descendants N b w = C)

omit [DecidableEq X] in
lemma below : a ∈ descendants N b v ↔ up N b (N.leaf a) v := by simp [descendants]

lemma old : C ∈ history N b v ↔ C ≠ ∅ ∧ ∃ w, up N b w v ∧ descendants N b w = C := by
  simp [history]

lemma root_history (N : BinaryNetwork n X) (b : Reticulation N → Bool) :
    history N b (Fin.last n) = display N b := by
  ext C
  simp [history, display, up_root N b]

lemma local_history (d : C = descendants N b v) (h : C ≠ ∅) : C ∈ history N b v :=
  old.mpr ⟨h,v,.refl,d.symm⟩

lemma parent_history (h : picked N b v w) (hc : C ∈ history N b v) :
    C ∈ history N b w := by
  obtain ⟨d,i,r,e⟩ := old.mp hc
  exact old.mpr ⟨d,i,r.tail h,e⟩

lemma before_history (h : C ∈ history N b v) (h' : C ≠ descendants N b v) :
    ∃ w, picked N b w v ∧ C ∈ history N b w := by
  obtain ⟨d,i,r,e⟩ := old.mp h
  rcases r.cases_tail with rfl|⟨w,j,k⟩
  · exact False.elim (h' e.symm)
  · exact ⟨w,k,old.mpr ⟨d,i,j,e⟩⟩

def solid (xs : Forest X) :=
  ∀ l ∈ xs, l.leaves ≠ ∅ ∧ l.leaves ∈ l.clades

def pack (xs : Forest X) (a : X) := ∃ l ∈ xs, a ∈ l.leaves

def store (xs : Forest X) (C : Finset X) := ∃ l ∈ xs, C ∈ l.clades

def con (xs : Forest X) :=
  match xs with
  | [x,y] => [merge x y]
  | _ => xs

omit [Fintype X] in
lemma con_info (r : solid xs) (h : xs.length ≤ 2) :
    (con xs).length ≤ 1 ∧ solid (con xs) ∧
    (∀ a, pack (con xs) a ↔ pack xs a) ∧
    ∀ C, store (con xs) C ↔ store xs C ∨ C ≠ ∅ ∧ (∀ a, a ∈ C ↔ pack xs a) := by
  match xs with
  | [] =>
    refine ⟨by simp [con],r,fun _ => Iff.rfl,fun C => ⟨Or.inl,?_⟩⟩
    rintro (j|⟨d,h⟩)
    · exact j
    exact False.elim (d (by ext a; simpa [pack] using h a))
  | [x] =>
    have a := r x (by simp)
    refine ⟨by simp [con],r,fun _ => Iff.rfl,fun C => ⟨Or.inl,?_⟩⟩
    rintro (j|⟨_,h⟩)
    · exact j
    have e : C = x.leaves := by ext i; simpa [pack] using h i
    exact ⟨x,by simp [con],e.symm ▸ a.2⟩
  | [x,y] =>
    obtain ⟨nx,_⟩ := r x (by simp)
    have n : x.leaves ∪ y.leaves ≠ ∅ := by simp [nx]
    simp only [con]
    refine ⟨by simp,by simp [solid,merge,Finset.ne_empty_iff_nonempty.mp nx],fun a => by simp [pack,merge],?_⟩
    intro C
    have e : (∀ a, a ∈ C ↔ pack [x,y] a) ↔ C = x.leaves ∪ y.leaves := by
      rw [Finset.ext_iff]
      simp [pack]
    rw [e]
    simp [store,merge]
    grind
  | _::_::_::_ => simp at h

end
end NetworkPrecision
