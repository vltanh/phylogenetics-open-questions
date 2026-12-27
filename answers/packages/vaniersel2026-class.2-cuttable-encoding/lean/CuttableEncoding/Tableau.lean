module

public import CuttableEncoding.Defs
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Combinatorics.Pigeonhole
public import Mathlib.Algebra.Group.Fin.Basic
public import Mathlib.Tactic.Ring

set_option autoImplicit false

@[expose] public section

namespace CuttableEncodingProof

open CuttableEncoding

namespace Tableau

abbrev Word (d k : ℕ) := Fin d → Fin (2^k)
abbrev Letter (k : ℕ) := Fin (2^k)
abbrev Stream (k : ℕ) := ℕ → Letter k
abbrev Table (k : ℕ) := ℕ → ℕ → Equiv.Perm (Letter k)

variable {k d : ℕ}

def extend (x : Word d k) : Stream k := fun i => if h : i < d then x ⟨i,h⟩ else 0

def read (x : Stream k) (d : ℕ) : Word d k := fun i => x i

lemma read_extend (x : Word d k) (i : Fin d) : extend x i = x i := dite_eq_left i.isLt

def row (p : Table k) (x : Stream k) : ℕ → Stream k
  | 0 => x
  | r+1 => fun i => p r i (row p x r i) + row p x r (i+1)

lemma next_row (p : Table k) (x : Stream k) (r i : ℕ) :
    row p x (r+1) i = p r i (row p x r i) + row p x r (i+1) := rfl

def side (p : Table k) (x : Stream k) : Stream k := fun i => row p x i 0

def agree (m : ℕ) (x y : Stream k) := ∀ i < m, x i = y i

def tailEq (t : ℕ) (x y : Stream k) := ∀ i ≥ t, x i = y i

lemma row_agree {p : Table k} {x y : Stream k} {m : ℕ} (e : agree m x y)
    (u i : ℕ) (h : u + i < m) : row p x u i = row p y u i := by
  induction u generalizing i with
  | zero => exact e i (by omega)
  | succ u ih =>
    rw [next_row,next_row,ih i (by omega),ih (i+1) (by omega)]

lemma side_agree {p : Table k} {x y : Stream k} {m : ℕ} (e : agree m (side p x) (side p y)) :
    agree m x y := by
  have allrows (i u : ℕ) (h : i+u < m) : row p x u i = row p y u i := by
    induction i generalizing u with
    | zero => exact e u (by omega)
    | succ i ih =>
      have f := ih (u+1) (by omega)
      rw [next_row,next_row,ih u (by omega)] at f
      exact add_left_cancel f
  exact fun i h => allrows i 0 h

lemma row_tail {p : Table k} {x y : Stream k} {t : ℕ} (e : tailEq t x y)
    (u : ℕ) : tailEq t (row p x u) (row p y u) := by
  induction u with
  | zero => exact e
  | succ u ih =>
    intro i hi
    rw [next_row,next_row,ih i hi,ih (i+1) (by omega)]

lemma row_from {p : Table k} {x y : Stream k} {m u : ℕ}
    (e : agree m (row p x u) (row p y u)) (v i : ℕ) (h : v+i < m) :
    row p x (u+v) i = row p y (u+v) i := by
  induction v generalizing i with
  | zero => exact e i (by omega)
  | succ v ih =>
    rw [← Nat.add_assoc, next_row,next_row,ih i (by omega),ih (i+1) (by omega)]

lemma prepare (p : ℕ → Equiv.Perm (Letter k)) (t : ℕ) (x z : Stream k) :
    ∃ y, tailEq t y x ∧ ∀ i < t, p i (y i) + y (i+1) = z i := by
  induction t generalizing x with
  | zero => exact ⟨x,fun _ _ => rfl,by simp⟩
  | succ t ih =>
    let a := (p t).symm (z t - x (t+1))
    let x' := Function.update x t a
    obtain ⟨y,hy,ey⟩ := ih x'
    have same (i : ℕ) (hi : t+1 ≤ i) : y i = x i :=
      (hy _ (by omega)).trans (Function.update_of_ne (by omega) _ _)
    refine ⟨y,same,fun i hi => ?_⟩
    by_cases h : i = t
    · subst i
      rw [same _ le_rfl,hy t le_rfl]
      simp [x',a]
    exact ey i (by omega)

lemma solve (p : Table k) (u t : ℕ) (x z : Stream k) :
    ∃ y, tailEq t y x ∧ agree t (row p y u) z := by
  induction u generalizing z with
  | zero =>
    refine ⟨fun i => if i < t then z i else x i,?_,?_⟩
    · exact fun i hi => ite_eq_right (by omega)
    exact fun i hi => ite_eq_left hi
  | succ u ih =>
    obtain ⟨w,hw,eq⟩ := prepare (p u) t (row p x u) z
    obtain ⟨y,hy,ey⟩ := ih w
    have full (i : ℕ) : row p y u i = w i := by
      by_cases hi : i < t
      · exact ey i hi
      exact (row_tail hy _ i (by omega)).trans (hw i (by omega)).symm
    refine ⟨y,hy,fun i hi => ?_⟩
    rw [next_row,full,full,eq i hi]

noncomputable def changeSide (p : Table k) (d : ℕ) : Word d k ≃ Word d k :=
  Equiv.ofBijective (fun x => read (side p (extend x)) d) (Finite.injective_iff_bijective.mp (by
    intro x y e
    have h : agree d (side p (extend x)) (side p (extend y)) :=
      fun i hi => congrFun e ⟨i,hi⟩
    funext i
    simpa [read_extend] using side_agree h i i.isLt))

lemma change_apply (p : Table k) (x : Word d k) (i : Fin d) :
    changeSide p d x i = row p (extend x) i 0 := rfl

lemma splice {p : Table k} {x y : Word d k} {t u : ℕ} (hm : t+u < d)
    (e : row p (extend x) u t = row p (extend y) u t) :
    ∃ a b : Word d k,
      (∀ i : Fin d, t ≤ i.val → a i = x i) ∧
      (∀ i : Fin d, u ≤ i.val → changeSide p d b i = changeSide p d y i) ∧
      (∀ i : Fin d, i.val ≤ t + u → a i = b i) := by
  obtain ⟨z,hz,ez⟩ := solve p u t (extend x) (row p (extend y) u)
  let a := read z d
  let f := changeSide p d
  let b := f.symm (fun i => if i.val < u then f a i else f y i)
  have fb (i : Fin d) : f b i = if i.val < u then f a i else f y i := by
    simp [b]
  refine ⟨a,b,fun i hi => (hz i hi).trans (read_extend x i),
    fun i hi => (fb i).trans (ite_eq_right (by omega)),?_⟩
  have rowmatch : agree (t+1) (row p z u) (row p (extend y) u) := by
    intro i hi
    by_cases h : i = t
    · subst i
      exact (row_tail hz u t le_rfl).trans e
    exact ez i (by omega)
  have inrange : agree d (extend a) z := fun i hi => read_extend a ⟨i,hi⟩
  have same : agree (t+u+1) (side p (extend a)) (side p (extend b)) := by
    intro i hi
    let j : Fin d := ⟨i,by omega⟩
    change f a j = f b j
    rw [fb]
    split
    · rfl
    change row p (extend a) i 0 = row p (extend y) i 0
    have hu : u ≤ i := by simp [j] at *; omega
    have h := row_from rowmatch (i-u) 0 (by omega)
    rw [Nat.add_sub_of_le hu] at h
    exact (row_agree inrange i 0 (by omega)).trans h
  intro i hi
  simpa [read_extend] using side_agree same i (by omega)

end Tableau

end CuttableEncodingProof
