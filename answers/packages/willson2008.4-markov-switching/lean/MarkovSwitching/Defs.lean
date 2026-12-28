module

public import Mathlib

@[expose] public section

set_option autoImplicit false

open scoped BigOperators

namespace MarkovSwitching

/-- A finite directed graph with distinguished observations and an observed root. -/
structure Network (m n : ℕ) where
  arc : Finset (Fin n × Fin n)
  name : Fin m ↪ Fin n
  rootName : Fin m

def Network.root {m n : ℕ} (N : Network m n) : Fin n := N.name N.rootName

def Network.X {m n : ℕ} (N : Network m n) : Finset (Fin n) :=
  Finset.univ.image N.name

def Parents {n : ℕ} (A : Finset (Fin n × Fin n)) (v : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (fun u => (u, v) ∈ A)

def Children {n : ℕ} (A : Finset (Fin n × Fin n)) (u : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (fun v => (u, v) ∈ A)

def Path {n : ℕ} (A : Finset (Fin n × Fin n)) (u : Fin n) :
    List (Fin n) → Prop
  | [] => True
  | v :: tail => (u, v) ∈ A ∧ Path A v tail

def Reaches {n : ℕ} (A : Finset (Fin n × Fin n)) (u v : Fin n) : Prop :=
  ∃ tail : List (Fin n), Path A u tail ∧ (u :: tail).getLast (List.cons_ne_nil _ _) = v

def NormalWitness {m n : ℕ} (N : Network m n) (u : Fin n) : Prop :=
  ∃ tail : List (Fin n), Path N.arc u tail ∧
    (u :: tail).getLast (List.cons_ne_nil _ _) ∈ N.X ∧
    ∀ v ∈ tail, (Parents N.arc v).card = 1

def BaseNormal {m n : ℕ} (N : Network m n) : Prop :=
  (∀ v, Reaches N.arc N.root v) ∧
  (∀ u v, (u, v) ∈ N.arc → ¬ Reaches N.arc v u) ∧
  (∀ u v, (u, v) ∈ N.arc → ∀ w, w ≠ u → w ≠ v →
    Reaches N.arc u w → ¬ Reaches N.arc w v) ∧
  (∀ u, (Children N.arc u).card ≤ 1 → u ∈ N.X) ∧
  (∀ u, NormalWitness N u)

def Hybrids {m n : ℕ} (N : Network m n) : Finset (Fin n) :=
  Finset.univ.filter fun v => 2 ≤ (Parents N.arc v).card

def IsSwitch {m n : ℕ} (N : Network m n) (A : Finset (Fin n × Fin n)) : Prop :=
  A ⊆ N.arc ∧ (Parents A N.root).card = 0 ∧
  ∀ v ≠ N.root, (Parents A v).card = 1

noncomputable def switches {m n : ℕ} (N : Network m n) :
    Finset (Finset (Fin n × Fin n)) := by
  classical
  exact N.arc.powerset.filter (IsSwitch N)

abbrev Switch {m n : ℕ} (N : Network m n) := ↥(switches N)

noncomputable def Desc {m n : ℕ} (N : Network m n) (A : Finset (Fin n × Fin n))
    (v : Fin n) : Finset (Fin n) := by
  classical
  exact N.X.filter (Reaches A v)

noncomputable def H {n : ℕ} (A : Finset (Fin n × Fin n)) (a b : Fin n) : ℕ := by
  classical
  exact (Finset.univ.filter (fun v => Reaches A v a ∧ Reaches A v b)).card - 1

def Reattached {m n : ℕ} (N : Network m n)
    (A B : Finset (Fin n × Fin n)) (p q v : Fin n) : Prop :=
  IsSwitch N A ∧ IsSwitch N B ∧ p ≠ q ∧ (p, v) ∈ A ∧ (q, v) ∈ B ∧
  A.erase (p, v) = B.erase (q, v)

def ArcIso {m n k : ℕ} (N : Network m n) (M : Network m k)
    (A : Finset (Fin n × Fin n)) (B : Finset (Fin k × Fin k))
    (f : Fin n ≃ Fin k) : Prop :=
  f N.root = M.root ∧ (∀ i, f (N.name i) = M.name i) ∧
  ∀ u v, (u, v) ∈ A ↔ (f u, f v) ∈ B

def ObservedColumn (m : ℕ) := Fin m → Bool

noncomputable def emission {m n : ℕ} (N : Network m n) (rho : ℝ)
    (s : Switch N) (y : ObservedColumn m) : ℝ := by
  classical
  exact (∑ z : Fin n → Bool,
    if ∀ i, z (N.name i) = y i then
      ∏ e ∈ s.val, (if z e.1 = z e.2 then (1 + rho) / 2 else (1 - rho) / 2)
    else 0) / 2

noncomputable def transition {m n : ℕ} (N : Network m n) (eps : ℝ)
    (s t : Switch N) : ℝ := by
  classical
  exact if (Hybrids N).card = 0 then (if s = t then 1 else 0) else
    (if s = t then 1 - eps else 0) +
    (eps / (Hybrids N).card) * ∑ v ∈ Hybrids N,
      (if ∀ w ∈ Hybrids N, w ≠ v → Parents s.val w = Parents t.val w then
        (1 : ℝ) / (Parents N.arc v).card else 0)

noncomputable def future {m n : ℕ} (N : Network m n) (rho eps : ℝ)
    (s : Switch N) : List (ObservedColumn m) → ℝ
  | [] => 1
  | y :: ys => ∑ t : Switch N, transition N eps s t * emission N rho t y *
      future N rho eps t ys

noncomputable def wordLaw {m n : ℕ} (N : Network m n) (rho eps : ℝ) :
    List (ObservedColumn m) → ℝ
  | [] => 1
  | y :: ys => (∑ s : Switch N, emission N rho s y * future N rho eps s ys) /
      (switches N).card

def blockBound (m : ℕ) : ℕ :=
  let B := (m - 1) ^ (m - 1)
  (2 * B + 1) * ((B - 1)^2 + 1) + 1

end MarkovSwitching
