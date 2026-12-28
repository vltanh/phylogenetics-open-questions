module

public import Mathlib

@[expose] public section

open scoped BigOperators

namespace EskinNoisyPPH

abbrev Hap (m : ℕ) := Fin m → Bool
abbrev Phase (n m : ℕ) := Fin n → Bool → Hap m
abbrev Cost := WithTop ℕ
abbrev Calls (m : ℕ) := Fin m → Fin 3 → Cost
abbrev Input (n m : ℕ) := Fin n → Calls m

def call (a b : Bool) : Fin 3 :=
  if a = b then (if a then 1 else 0) else 2

def totalCost {n m : ℕ} (data : Input n m) (h : Phase n m) : Cost :=
  ∑ i, ∑ j, data i j (call (h i false j) (h i true j))

structure LabelledTree (n m v : ℕ) where
  root : Fin (v + 1)
  parent : Fin (v + 1) → Fin (v + 1)
  rootFixed : parent root = root
  reachesRoot : ∀ u, ∃ k : ℕ, (parent^[k]) u = root
  label : Fin (v + 1) → Hap m
  sample : Fin n → Bool → Fin (v + 1)
  changesOnce : ∀ (j : Fin m) u w,
    label u j ≠ label (parent u) j → label w j ≠ label (parent w) j → u = w

def allowsRoot {m : ℕ} (fixed : Option (Hap m)) (r : Hap m) : Prop :=
  ∀ expected, fixed = some expected → r = expected

def admitsTree {n m : ℕ} (fixed : Option (Hap m)) (h : Phase n m) : Prop :=
  ∃ (v : ℕ) (t : LabelledTree n m v),
    allowsRoot fixed (t.label t.root) ∧ ∀ i copy, t.label (t.sample i copy) = h i copy

def allowedOmission {m : ℕ} (fixed : Option (Hap m)) (j k : Fin m)
    (a : Bool × Bool) : Prop :=
  ∀ r, fixed = some r → a ≠ (r j, r k)

def occurs {n m : ℕ} (h : Phase n m) (j k : Fin m) (a : Bool × Bool) : Prop :=
  ∃ (i : Fin n) (copy : Bool), (h i copy j, h i copy k) = a

def pairTest {n m : ℕ} (fixed : Option (Hap m)) (h : Phase n m) (j k : Fin m) : Prop :=
  ∃ a, allowedOmission fixed j k a ∧ ¬ occurs h j k a

def allPairTests {n m : ℕ} (fixed : Option (Hap m)) (h : Phase n m) : Prop :=
  ∀ j k, j < k → pairTest fixed h j k

def relaxedTests {n m : ℕ} (fixed : Option (Hap m)) (h : Phase n m)
    (active : Finset (Fin m × Fin m)) : Prop :=
  ∀ j k, j < k → (j, k) ∈ active → pairTest fixed h j k

abbrev CallBits (n m : ℕ) := Fin n → Fin m → Fin 3 → Bool
abbrev Selectors (m : ℕ) := Fin m → Fin m → (Bool × Bool) → Bool

def cellClauses {n m : ℕ} (data : Input n m) (h : Phase n m)
    (z : CallBits n m) : Prop :=
  (∀ i j d, z i j d = true ↔ d = call (h i false j) (h i true j)) ∧
  (∀ i j d, z i j d = true → data i j d ≠ ⊤)

def selectorClauses {n m : ℕ} (fixed : Option (Hap m)) (h : Phase n m)
    (p : Selectors m) : Prop :=
  (∀ j k, j < k → ∃ a, allowedOmission fixed j k a ∧ p j k a = true) ∧
  (∀ j k a, j < k → allowedOmission fixed j k a → p j k a = true → ¬ occurs h j k a)

def violatedCost {n m : ℕ} (data : Input n m) (z : CallBits n m) : Cost :=
  ∑ i, ∑ j, ∑ d : Fin 3, if z i j d then data i j d else 0

structure EventTree (m : ℕ) where
  parent : Fin (m + 1) → Fin (m + 1)
  rootFixed : parent 0 = 0
  reachesRoot : ∀ u, ∃ k : ℕ, (parent^[k]) u = 0

def below {m : ℕ} (t : EventTree m) (u : Fin (m + 1)) (j : Fin m) : Prop :=
  ∃ k : ℕ, (t.parent^[k]) u = j.succ

noncomputable def eventLabel {m : ℕ} (t : EventTree m) (r : Hap m)
    (u : Fin (m + 1)) : Hap m := by
  classical
  exact fun j => if below t u j then !(r j) else r j

def costOnEdge {m : ℕ} (data : Calls m) (r : Hap m) (j : Fin m) (copies : ℕ) : Cost :=
  if copies = 0 then data j (call (r j) (r j))
  else if copies = 1 then data j 2
  else data j (call (!(r j)) (!(r j)))

noncomputable def placementCost {m : ℕ} (data : Calls m) (t : EventTree m) (r : Hap m)
    (u v : Fin (m + 1)) : Cost :=
  ∑ j, data j (call (eventLabel t r u j) (eventLabel t r v j))

noncomputable def subtreeScore {m : ℕ} (data : Calls m) (t : EventTree m) (r : Hap m) :
    ℕ → Fin (m + 1) → ℕ → Cost
  | 0, _, _ => 0
  | fuel + 1, node, copies =>
      let children := ((Finset.univ : Finset (Fin m)).filter fun j =>
        t.parent j.succ = node).toList
      let costs := children.foldl
        (fun previous j a => (Finset.range (a + 1)).inf fun b =>
          previous (a - b) + subtreeScore data t r fuel j.succ b + costOnEdge data r j b)
        (fun _ => 0)
      costs copies

noncomputable def treeScore {n m : ℕ} (data : Input n m) (t : EventTree m)
    (r : Hap m) : Cost :=
  ∑ i, subtreeScore (data i) t r (m + 1) 0 2

def homozygousCosts {n m : ℕ} (observed : Fin n → Hap m) : Input n m :=
  fun i j d => if d = call (observed i j) (observed i j) then 0 else 1

def doubleCopies {n m : ℕ} (observed : Fin n → Hap m) : Phase n m :=
  fun i _ => observed i

def firstCopies {n m : ℕ} (h : Phase n m) : Phase n m :=
  fun i _ => h i false

def zeroAnc (m : ℕ) : Hap m := fun _ => false

def anchored {n m : ℕ} (observed : Fin n → Hap m) (K : ℕ) :
    Fin (n + (K + 1)) → Hap m :=
  fun i => if hi : i.val < n then observed ⟨i.val, hi⟩ else zeroAnc m

end EskinNoisyPPH
