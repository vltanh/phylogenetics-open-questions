module

public import Mathlib

@[expose] public section

namespace PhylogeneticNumber

open scoped BigOperators

abbrev Vertex (n : ℕ) := Fin (n+1)
abbrev Row {ι : Type*} (states : ι → ℕ) := (j : ι) → Fin (states j)
abbrev Code (k : ℕ) := Row (fun _ : Fin k => 2)

structure Tree (n : ℕ) where
  parent : Fin n → Vertex n
  increasing : ∀ e, parent e < e.succ

def adjacent {n : ℕ} (T : Tree n) (u v : Vertex n) : Prop :=
  ∃ e : Fin n, (u = T.parent e ∧ v = e.succ) ∨ (v = T.parent e ∧ u = e.succ)

def connectedWithin {n : ℕ} {A : Type*} (T : Tree n) (value : Vertex n → A)
    (s : A) (u v : Vertex n) : Prop :=
  value u = s ∧ value v = s ∧
    Relation.ReflTransGen (fun x y => adjacent T x y ∧ value x = s ∧ value y = s) u v

def componentCount {n : ℕ} {A : Type*} [DecidableEq A]
    (T : Tree n) (value : Vertex n → A) (s : A) : ℕ :=
  (if value 0 = s then 1 else 0) +
    (Finset.univ.filter (fun e : Fin n => value e.succ = s ∧ value (T.parent e) ≠ s)).card

noncomputable def changing {n : ℕ} {A : Type*} (T : Tree n) (value : Vertex n → A) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun e => value (T.parent e) ≠ value e.succ

def hamming {k : ℕ} (a b : Code k) : ℕ :=
  (Finset.univ.filter (fun i => a i ≠ b i)).card

def binaryCap {n k : ℕ} (T : Tree n) (code : Vertex n → Code k) (ℓ : ℕ) : Prop :=
  ∀ i s, componentCount T (fun v => code v i) s ≤ ℓ

def saturated {n k : ℕ} (T : Tree n) (code : Vertex n → Code k)
    (P : Finset (Code k)) : Prop :=
  (∀ x, code x ∈ P) ∧
  (∀ x y, code x = code y → connectedWithin T code (code x) x y) ∧
  ∀ e, hamming (code (T.parent e)) (code e.succ) ≤ 1

end PhylogeneticNumber
