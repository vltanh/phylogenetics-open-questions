module

public import LineageMarginals.Defs

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace LineageMarginals




abbrev Table := ℕ → Configuration → ℚ

def matched (J : Junction) (i : ℕ) (x y : Configuration) : Prop :=
  x.project (J.separator i) = y.project (J.separator i)

def Coherent (J : Junction) (S : Finset ℕ) (t : ℕ → Configuration) : Prop :=
  (∀ i ∈ J.region.ids, t i ∈ support S (J.region.set i)) ∧
  ∀ i ∈ J.region.ids.erase J.root, matched J i (t i) (t (J.parent i))

def rowValue (J : Junction) (w m : Table) (i : ℕ) (x : Configuration) : ℚ :=
  w i x + ∑ j ∈ J.children i, m j (x.project (J.separator j))

def residual (J : Junction) (w m : Table) (i : ℕ) (x : Configuration) : ℚ :=
  rowValue J w m i x - m i (x.project (J.separator i))

def UpPass (J : Junction) (S : Finset ℕ) (w m : Table) : Prop :=
  ∀ i ∈ J.region.ids,
    (∀ x ∈ support S (J.region.set i), 0 ≤ residual J w m i x) ∧
    ∀ y ∈ support S (J.separator i), ∃ x ∈ support S (J.region.set i),
      x.project (J.separator i) = y ∧ residual J w m i x = 0

def DownPass (J : Junction) (S : Finset ℕ) (w m loss : Table) : Prop :=
  (∀ x ∈ support S (J.region.set J.root), loss J.root x = residual J w m J.root x) ∧
  ∀ i ∈ J.region.ids.erase J.root, ∀ x ∈ support S (J.region.set i),
    IsLeast {l | ∃ y ∈ support S (J.region.set (J.parent i)), matched J i x y ∧
      l = loss (J.parent i) y + residual J w m i x} (loss i x)

def totalRows (J : Junction) (w : Table) (t : ℕ → Configuration) :=
  ∑ i ∈ J.region.ids, w i (t i)

def priced (N : Network) (R : Regions) (label : ℕ → ℕ) (P : Finset Pin) (B : ℚ) : Table :=
  fun i x => if localAllowed N label R P i x then (localCost N R i x : ℚ) else B

def classOf (s t : ℕ) : ℕ := if t = s then 1 else 0

def classes (s : ℕ) (x : Configuration) (v : ℕ) :=
  (x.states v).image (classOf s)

def cappedSize (x : Configuration) (v : ℕ) := min 2 (x.states v).card

def classCost (N : Network) (s : ℕ) (x : Configuration) (v : ℕ) :=
  if v = N.root then 0
  else (classes s x v \ (N.parents v).biUnion (classes s x)).card

def classLabel (s : ℕ) (x : Configuration) (v : ℕ) : Prop :=
  classes s x v ⊆ {0,1} ∧ (classes s x v).Nonempty ∧
  (classes s x v).card ≤ cappedSize x v ∧ cappedSize x v ≤ 2 ∧
  (classes s x v = {1} → cappedSize x v = 1)

end LineageMarginals
