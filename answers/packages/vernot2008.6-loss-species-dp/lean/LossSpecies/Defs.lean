import Mathlib

set_option autoImplicit false

open scoped BigOperators

namespace LossSpecies

abbrev Taxa := Finset ℕ
abbrev Parts := List Taxa

structure Tree where
  size : ℕ
  root : Fin size
  child : Fin size → Finset (Fin size)
  label : Fin size → Option ℕ

def Edge (T : Tree) (v w : Fin T.size) : Prop := w ∈ T.child v

def Anc (T : Tree) (v w : Fin T.size) : Prop :=
  Relation.ReflTransGen (Edge T) v w

def StrictAnc (T : Tree) (v w : Fin T.size) : Prop :=
  Relation.TransGen (Edge T) v w

noncomputable def desc (T : Tree) (v : Fin T.size) : Taxa := by
  classical
  exact (Finset.univ.filter (Anc T v)).biUnion fun u => (T.label u).toFinset

def Shape (T : Tree) : Prop :=
  (∀ v, Anc T T.root v ∧ ¬ StrictAnc T v v) ∧
  (∀ v, ¬ Edge T v T.root) ∧
  (∀ p q v, Edge T p v → Edge T q v → p = q) ∧
  (∀ v, (T.child v).Nonempty → 2 ≤ (T.child v).card ∧ T.label v = none) ∧
  (∀ v, T.child v = ∅ → ∃ a, T.label v = some a)

def SpeciesOn (S : Tree) (X : Taxa) : Prop :=
  Shape S ∧ desc S S.root = X ∧
  ∀ u v a, S.label u = some a → S.label v = some a → u = v

def GeneOn (G : Tree) (X : Taxa) : Prop :=
  Shape G ∧ desc G G.root ⊆ X ∧
  ∀ v, (G.child v).Nonempty → (G.child v).card = 2

def charge (F : Taxa) : ℕ := if F = ∅ then 0 else 1

noncomputable def occ (P : Parts) (D : Taxa) : Taxa := by
  classical
  exact ((Finset.univ : Finset (Fin P.length)).filter
    (fun j => ¬ Disjoint (P.get j) D)).image Fin.val

def childIndices (P : Parts) : Taxa := Finset.range P.length

noncomputable def speciesParts (S : Tree) (v : Fin S.size) : Parts :=
  (S.child v).toList.map (desc S)

def Maps (S : Tree) (D : Taxa) (v : Fin S.size) : Prop :=
  D ⊆ desc S v ∧ ∀ c ∈ S.child v, ¬ D ⊆ desc S c

def LocalMap (A : Taxa) (P : Parts) (D : Taxa) : Prop :=
  D ⊆ A ∧ 2 ≤ (occ P D).card

inductive PCC where
  | exit (observed : Taxa)
  | fork (left right : PCC)

def PCC.support : PCC → Taxa
  | .exit observed => observed
  | .fork left right => left.support ∪ right.support

/-- Literal Section 5.2 recurrence, before the earlier compression. -/
inductive History : PCC → Taxa → ℕ → Prop
  | exit (F D : Taxa) : History (.exit D) F (charge F)
  | split (l r : PCC) (F Y L : Taxa) (a b : ℕ)
      (h : Disjoint l.support r.support) (hY : Y ⊆ F) (hL : L ⊆ Y)
      (hl : History l L a) (hr : History r (Y \ L) b) :
      History (.fork l r) F (charge (F \ Y) + a + b)
  | duplication (l r : PCC) (F Y : Taxa) (a b : ℕ)
      (h : ¬ Disjoint l.support r.support) (hY : Y ⊆ F)
      (hl : History l ((Y ∪ r.support) \ l.support) a)
      (hr : History r ((Y ∪ l.support) \ r.support) b) :
      History (.fork l r) F (charge (F \ Y) + a + b)

/-- A binary capacity history. The switch requires observed overlap at duplications. -/
inductive CapacityHistory (exactDups : Bool) : PCC → Taxa → ℕ → Prop
  | exit (D P : Taxa) (h : D ⊆ P) : CapacityHistory exactDups (.exit D) P (charge (P \ D))
  | split (l r : PCC) (P retained L R : Taxa) (a b : ℕ)
      (subset : retained ⊆ P) (union : L ∪ R = retained) (separate : Disjoint L R)
      (hl : CapacityHistory exactDups l L a) (hr : CapacityHistory exactDups r R b) :
      CapacityHistory exactDups (.fork l r) P (charge (P \ retained) + a + b)
  | duplication (l r : PCC) (P retained : Taxa) (a b : ℕ)
      (subset : retained ⊆ P) (needed : exactDups = true → ¬ Disjoint l.support r.support)
      (hl : CapacityHistory exactDups l retained a) (hr : CapacityHistory exactDups r retained b) :
      CapacityHistory exactDups (.fork l r) P (charge (P \ retained) + a + b)

inductive Build (G : Tree) (P : Parts) (mapped : Fin G.size → Prop) : Fin G.size → PCC → Prop
  | exit (v : Fin G.size) (h : ¬ mapped v) : Build G P mapped v (.exit (occ P (desc G v)))
  | fork (v l r : Fin G.size) (left right : PCC)
      (h : mapped v) (hne : l ≠ r) (hC : G.child v = {l, r})
      (hL : Build G P mapped l left) (hR : Build G P mapped r right) :
      Build G P mapped v (.fork left right)

noncomputable def pccMinimum (G : Tree) (P : Parts) (mapped : Fin G.size → Prop)
    (v : Fin G.size) : ℕ :=
  sInf { n : ℕ | ∃ problem, Build G P mapped v problem ∧
    History problem (childIndices P \ problem.support) n }

noncomputable def endpointScore (G : Tree) (P : Parts) (mapped : Fin G.size → Prop) : ℕ := by
  classical
  exact ∑ v : Fin G.size,
    if ¬ mapped v then 0
    else if P.length = 2 then
      if ∃ l r, l ≠ r ∧ G.child v = {l, r} ∧
        ¬ Disjoint (occ P (desc G l)) (occ P (desc G r)) then
        ∑ c ∈ G.child v, charge (occ P (desc G v) \ occ P (desc G c))
      else 0
    else if ∃ p, Edge G p v ∧ mapped p then 0
    else pccMinimum G P mapped v

noncomputable def localLoss (G : Tree) (A : Taxa) (P : Parts) : ℕ := by
  classical
  exact (Finset.univ.filter (fun v : Fin G.size =>
    desc G v ⊆ A ∧ (occ P (desc G v)).card = 1 ∧
    ∃ p, Edge G p v ∧ ¬ desc G p ⊆ A)).card +
    endpointScore G P (fun v => LocalMap A P (desc G v))

noncomputable def sourceAt (G S : Tree) (u : Fin S.size) : ℕ := by
  classical
  let P := speciesParts S u
  exact (Finset.univ.filter (fun v : Fin G.size =>
    ∃ p, Edge G p v ∧ ∃ a b,
      Maps S (desc G p) a ∧ Maps S (desc G v) b ∧
      StrictAnc S a u ∧ StrictAnc S u b)).card +
    endpointScore G P (fun v => Maps S (desc G v) u)

noncomputable def sourceLoss (G S : Tree) : ℕ := by
  classical
  exact ∑ u : Fin S.size, if (S.child u).Nonempty then sourceAt G S u else 0

noncomputable def totalSource (genes : List Tree) (S : Tree) : ℕ :=
  (genes.map (fun G => sourceLoss G S)).sum

noncomputable def totalLocal (genes : List Tree) (A : Taxa) (P : Parts) : ℕ :=
  (genes.map (fun G => localLoss G A P)).sum

def IsMinimum (cost : Set ℕ) (f : Option ℕ) : Prop :=
  match f with
  | none => ∀ n, n ∉ cost
  | some n => n ∈ cost ∧ ∀ m ∈ cost, n ≤ m

noncomputable def originPenalty (G S : Tree) : ℕ := by
  classical
  exact if 2 ≤ (desc G G.root).card ∧ ∃ c ∈ S.child S.root, desc G G.root ⊆ desc S c
    then 1 else 0

end LossSpecies
