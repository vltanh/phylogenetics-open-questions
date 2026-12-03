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

def Phylogeny {ι : Type*} [DecidableEq ι] {states : ι → ℕ}
    (input : Finset (Row states)) (ℓ : ℕ) : Prop :=
  ∃ (n : ℕ) (T : Tree n) (lab : Vertex n → Row states),
    (∀ s ∈ input, ∃ v, lab v = s) ∧
    ∀ j s, componentCount T (fun v => lab v j) s ≤ ℓ

def hamming {k : ℕ} (a b : Code k) : ℕ :=
  (Finset.univ.filter (fun i => a i ≠ b i)).card

def binaryCap {n k : ℕ} (T : Tree n) (code : Vertex n → Code k) (ℓ : ℕ) : Prop :=
  ∀ i s, componentCount T (fun v => code v i) s ≤ ℓ

def saturated {n k : ℕ} (T : Tree n) (code : Vertex n → Code k)
    (P : Finset (Code k)) : Prop :=
  (∀ x, code x ∈ P) ∧
  (∀ x y, code x = code y → connectedWithin T code (code x) x y) ∧
  ∀ e, hamming (code (T.parent e)) (code e.succ) ≤ 1

def far {k : ℕ} (M : Finset (Code k)) (ℓ : ℕ) : Prop :=
  ∀ c ∈ M, ∀ d ∈ M, c ≠ d → 2*ℓ ≤ hamming c d

def width (ℓ : ℕ) : ℕ := 2*(2*ℓ*(ℓ-1)+5)

abbrev Test {m : ℕ} (r : Fin m → ℕ) :=
  {p : Sigma (fun j => Fin (r j) × Fin (r j)) // p.2.1 < p.2.2}

def marksBoth {m : ℕ} {r : Fin m → ℕ}
    (S : Finset (Row r)) (t : Test r) : Prop :=
  (∃ x ∈ S, x t.1.1 = t.1.2.1) ∧ ∃ y ∈ S, y t.1.1 = t.1.2.2

noncomputable def Tests {m : ℕ} {r : Fin m → ℕ} (S : Finset (Row r)) :=
  {t : Test r // marksBoth S t}

def targetStates {m k : ℕ} {r : Fin m → ℕ} (S : Finset (Row r)) : Fin k ⊕ Tests S → ℕ
  | .inl _ => 2
  | .inr _ => 3

def combine {m k : ℕ} {r : Fin m → ℕ} {S : Finset (Row r)}
    (p : Code k) (testValues : Tests S → Fin 3) : Row (targetStates S (k := k))
  | .inl i => p i
  | .inr j => testValues j

def testValue {m : ℕ} {r : Fin m → ℕ} {S : Finset (Row r)}
    (x : Row r) (t : Tests S) : Fin 3 :=
  if x t.1.1.1 = t.1.1.2.1 then 0 else if x t.1.1.1 = t.1.1.2.2 then 1 else 2

noncomputable def outputRows {m k : ℕ} {r : Fin m → ℕ}
    (S : Finset (Row r)) (P M : Finset (Code k)) (main : Code k) :
    Finset (Row (targetStates S (k := k))) := by
  classical
  exact (S.image (fun x => combine main (testValue x))) ∪
    ((M.erase main).image (fun p => combine p (fun _ => 0))) ∪
    ((M.erase main).image (fun p => combine p (fun _ => 1))) ∪
    ((P \ M).image (fun p => combine p (fun _ => 2)))

end PhylogeneticNumber
