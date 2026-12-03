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

namespace PhylogeneticNumberChallenge

open PhylogeneticNumber

/-- Lemma 1. Hamming saturation forces connected code fibers and
only the observed codes in the projection. -/
theorem saturatedProjection {n k : ℕ} (T : Tree n) (code : Vertex n → Code k)
    (P : Finset (Code k)) (ℓ : ℕ) (positive : 1 ≤ ℓ)
    (size : P.card = k*(2*ℓ-1)+1)
    (present : ∀ p ∈ P, ∃ v, code v = p)
    (cap : binaryCap T code ℓ) : saturated T code P := by
  sorry

/-- Lemma 2. A bounded-component saturated binary code tree exists
with ℓ distant marked fibers. The width is that of the two prefix blocks. -/
theorem constructScaffold (ℓ : ℕ) (large : 2 ≤ ℓ) :
    ∃ (P M : Finset (Code (width ℓ))),
      P.card = width ℓ*(2*ℓ-1)+1 ∧ M ⊆ P ∧ M.card = ℓ ∧
      far M ℓ ∧ Phylogeny P ℓ := by
  sorry

/-- Lemma 3. In a ternary coordinate the state-two witnesses exclude
a monochromatic path joining two distant marked fibers. -/
theorem separateMarkers {n k : ℕ} (T : Tree n) (code : Vertex n → Code k)
    (P M : Finset (Code k)) (ℓ : ℕ) (color : Vertex n → Fin 3)
    (reduced : saturated T code P) (marks : M ⊆ P)
    (bounded : M.card ≤ ℓ) (distance : far M ℓ)
    (cap : ∀ s, componentCount T color s ≤ ℓ)
    (witness : ∀ p ∈ P \ M, ∃ v, code v = p ∧ color v = 2)
    (x y : Vertex n) (mx : code x ∈ M) (my : code y ∈ M)
    (different : code x ≠ code y) (s : Fin 3) (bit : s ≠ 2) :
    ¬ connectedWithin T color s x y := by
  sorry

/-- Theorem 4. Correctness of the reduction, given the binary scaffold.
The quantifiers permit ancestral labels outside the output input set. -/
theorem reductionCorrect {m k : ℕ} {r : Fin m → ℕ} (S : Finset (Row r))
    (used : ∀ j (s : Fin (r j)), ∃ x ∈ S, x j = s)
    (nontrivial : Nonempty (Tests S)) (ℓ : ℕ) (budget : ℓ = S.card+2)
    (P M : Finset (Code k)) (main : Code k) (chosen : main ∈ M)
    (count : P.card = k*(2*ℓ-1)+1) (sub : M ⊆ P) (markCount : M.card = ℓ)
    (distance : far M ℓ) (fits : Phylogeny P ℓ) :
    Phylogeny (outputRows S P M main) ℓ ↔ Phylogeny S 1 := by
  sorry

end PhylogeneticNumberChallenge
