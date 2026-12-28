module

public import GallCoverage.ChainDefs

set_option autoImplicit false

@[expose] public section

namespace GallCoverageProof

open GallCoverageDraft Chain Chain.Vertex

namespace Ladder

variable {r : ℕ}

def cut : Taxon r → ℕ
  | none => 0
  | some (.inl i) => i.val + 1
  | some (.inr _) => r+1

def turn (n i : ℕ) (a : Bool) := if i < n then !a else a

def send (n : ℕ) : Vertex r → Vertex r
  | row i a => row i (turn n i.val a)
  | gate i a => gate i (turn n i.val a)
  | wire i a => wire i (turn n (i.val+1) a)
  | root => root
  | entry => entry
  | fork a => fork a
  | tip i => tip i
  | leaf x => leaf x

lemma invol (n : ℕ) : Function.Involutive (send (r := r) n) := by
  intro v
  cases v <;> simp [send,turn] <;> split <;> simp

lemma undo (n : ℕ) (v w : Vertex r) : send n v = w ↔ v = send n w :=
  (invol n).eq_iff

lemma by_row (s : Bool) (d : Option (Taxon r)) (i : Fin r) (a : Bool) (v : Vertex r) :
    edge s d (row i.castSucc a) v ↔
      (if d = some (some (.inl i)) then v = wire i a else v = gate i a) ∨ v = wire i (!a) := by
  simp [edge,i.isLt]

lemma middle (x : Taxon r) (i : Fin r) (a : Bool) (v : Vertex r) :
    edge false (some x) (row i.castSucc a) v ↔
    edge true (some x) (send (cut x) (row i.castSucc a)) (send (cut x) v) := by
  rw [send,by_row,by_row]
  simp only [undo]
  by_cases e : x = some (.inl i)
  · subst x
    simp [send,cut,turn,or_comm]
  have eq : i.val < cut x ↔ i.val+1 < cut x := by
    rcases x with _|⟨j|z⟩
    · simp [cut]
    · simp only [cut]
      have : j ≠ i := fun q => e (by rw [q])
      omega
    simp only [cut]
    omega
  simp [e,send,turn,eq]
  split <;> simp_all

lemma tail (x : Taxon r) (a : Bool) (v : Vertex r) :
    edge false (some x) (row (Fin.last r) a) v ↔
    edge true (some x) (send (cut x) (row (Fin.last r) a)) (send (cut x) v) := by
  rw [send]
  rcases x with _|⟨i|z⟩ <;> simp only [edge,Fin.val_last,lt_self_iff_false,dite_eq_right,
    not_false_eq_true,undo] <;> simp [send,cut,turn]
  have e : ¬(r < i.val+1) := by omega
  simp [e]

lemma isomorphism (x : Taxon r) (u v : Vertex r) :
    edge false (some x) u v ↔ edge true (some x) (send (cut x) u) (send (cut x) v) := by
  cases u with
  | row i a => exact Fin.lastCases (tail x a v) (fun j => middle x j a v) i
  | gate i a =>
    rw [send]
    simp only [edge,undo]
    by_cases h : x = some (.inl i)
    · simp [h]
    have eq : i.val < cut x ↔ i.val+1 < cut x := by
      rcases x with _|⟨j|z⟩
      · simp [cut]
      · simp only [cut]
        have : j ≠ i := fun q => h (by rw [q])
        omega
      simp only [cut]
      omega
    simp [send,turn,eq]
    split <;> simp
  | root =>
    rw [send]
    rcases x with _|⟨i|z⟩ <;> simp only [edge,undo] <;> simp [send,cut,turn]
  | entry =>
    rw [send]
    rcases x with _|⟨i|z⟩ <;> simp only [edge,undo] <;> simp [send,cut,turn]
  | wire i a =>
    rw [send]
    simp only [edge,undo]
    simp [send,turn]
    split <;> simp
  | fork a => rw [send]; simp only [edge,undo]; simp [send]
  | tip a => rw [send]; simp only [edge,undo]; simp [send]
  | leaf a => rw [send]; simp [edge]

end Ladder

theorem chain_deletion (r : ℕ) (x : Chain.Taxon r) :
    Chain.Same (some x) := by
  exact ⟨(Ladder.invol (r:=r) (Ladder.cut x)).toPerm,fun _ => rfl,Ladder.isomorphism x⟩

end GallCoverageProof
