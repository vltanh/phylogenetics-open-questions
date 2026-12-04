import Mathlib

set_option autoImplicit false

open scoped BigOperators

namespace LossSpeciesChallenge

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

def universe (P : Parts) : Taxa := Finset.range P.length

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

inductive Build (G : Tree) (P : Parts) (mapped : Fin G.size → Prop) : Fin G.size → PCC → Prop
  | exit (v : Fin G.size) (h : ¬ mapped v) : Build G P mapped v (.exit (occ P (desc G v)))
  | fork (v l r : Fin G.size) (left right : PCC)
      (h : mapped v) (hne : l ≠ r) (hC : G.child v = {l, r})
      (hL : Build G P mapped l left) (hR : Build G P mapped r right) :
      Build G P mapped v (.fork left right)

noncomputable def pccMinimum (G : Tree) (P : Parts) (mapped : Fin G.size → Prop)
    (v : Fin G.size) : ℕ :=
  sInf { n : ℕ | ∃ problem, Build G P mapped v problem ∧
    History problem (universe P \ problem.support) n }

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

def Partition (A : Taxa) (P : Parts) : Prop :=
  2 ≤ P.length ∧ (∀ B ∈ P, Finset.Nonempty B) ∧ P.Pairwise Disjoint ∧
  P.foldl (· ∪ ·) ∅ = A

abbrev Allowed := Taxa → Parts → Prop

def AllowedTree (allow : Allowed) (S : Tree) : Prop :=
  ∀ v, (S.child v).Nonempty → allow (desc S v) (speciesParts S v)

def IsMinimum (cost : Set ℕ) (f : Option ℕ) : Prop :=
  match f with
  | none => ∀ n, n ∉ cost
  | some n => n ∈ cost ∧ ∀ m ∈ cost, n ≤ m

noncomputable def Candidate (genes : List Tree) (allow : Allowed)
    (F : Taxa → Option ℕ) (A : Taxa) : Set ℕ :=
  { n | ∃ P, Partition A P ∧ allow A P ∧ (∀ B ∈ P, (F B).isSome) ∧
    n = totalLocal genes A P + (P.map (fun B => (F B).getD 0)).sum }

def Bellman (genes : List Tree) (allow : Allowed) (X : Taxa) (F : Taxa → Option ℕ) : Prop :=
  ∀ A, A.Nonempty → A ⊆ X →
    if A.card = 1 then F A = some 0 else IsMinimum (Candidate genes allow F A) (F A)

noncomputable def hierarchy (S : Tree) : Finset Taxa :=
  (Finset.univ : Finset (Fin S.size)).image (desc S)

noncomputable def optimalHierarchies (genes : List Tree) (allow : Allowed)
    (X : Taxa) (n : ℕ) : Finset (Finset Taxa) := by
  classical
  exact (X.powerset.powerset).filter (fun C =>
    ∃ S : Tree, SpeciesOn S X ∧ AllowedTree allow S ∧
      totalSource genes S = n ∧ hierarchy S = C)

noncomputable def countAt (genes : List Tree) (allow : Allowed)
    (F : Taxa → Option ℕ) (K : Taxa → ℕ) (A : Taxa) : ℕ := by
  classical
  exact ∑ parts ∈ A.powerset.powerset,
    let P := parts.toList
    if Partition A P ∧ allow A P ∧ (∀ B ∈ P, (F B).isSome) ∧
        F A = some (totalLocal genes A P + (P.map (fun B => (F B).getD 0)).sum)
    then ∏ B ∈ parts, K B else 0

def BellmanCounts (genes : List Tree) (allow : Allowed)
    (F : Taxa → Option ℕ) (K : Taxa → ℕ) (X : Taxa) : Prop :=
  ∀ A, A.Nonempty → A ⊆ X →
    if A.card = 1 then K A = 1 else K A = countAt genes allow F K A

structure Capacity (G : Tree) where
  before : Fin G.size → Taxa
  after : Fin G.size → Taxa
  dup : Fin G.size → Bool

noncomputable def capacityCost {G : Tree} (H : Capacity G) : ℕ :=
  ∑ v : Fin G.size, charge (H.before v \ H.after v)

def ValidCapacity {G : Tree} (H : Capacity G) (initial : Taxa) : Prop :=
  H.before G.root = initial ∧
  (∀ v, desc G v ⊆ H.after v ∧ H.after v ⊆ H.before v) ∧
  (∀ v, G.child v = ∅ → H.after v = desc G v) ∧
  ∀ v, (G.child v).Nonempty →
    if H.dup v then ∀ c ∈ G.child v, H.before c = H.after v
    else
      (G.child v).biUnion H.before = H.after v ∧
        ∀ c ∈ G.child v, ∀ d ∈ G.child v, c ≠ d →
          Disjoint (H.before c) (H.before d)

def SupportDup (G : Tree) (v : Fin G.size) : Prop :=
  ∃ c ∈ G.child v, ∃ d ∈ G.child v, c ≠ d ∧ ¬ Disjoint (desc G c) (desc G d)

def ExactDups {G : Tree} (H : Capacity G) : Prop :=
  ∀ v, H.dup v = true ↔ SupportDup G v

def Star (S : Tree) : Prop :=
  ∀ c ∈ S.child S.root, S.child c = ∅

noncomputable def originPenalty (G S : Tree) : ℕ := by
  classical
  exact if 2 ≤ (desc G G.root).card ∧ ∃ c ∈ S.child S.root, desc G G.root ⊆ desc S c
    then 1 else 0


theorem localDecomposition {X : Taxa} {G S : Tree}
    (hg : GeneOn G X) (hs : SpeciesOn S X) :
    sourceLoss G S =
      ∑ u : Fin S.size,
        if (S.child u).Nonempty then localLoss G (desc S u) (speciesParts S u) else 0 := by
  sorry

theorem bellmanOptimal {X : Taxa} {genes : List Tree} {allow : Allowed}
    {F : Taxa → Option ℕ}
    (hne : X.Nonempty) (hg : ∀ G ∈ genes, GeneOn G X)
    (hp : ∀ A P Q, P.Perm Q → (allow A P ↔ allow A Q))
    (hf : Bellman genes allow X F) :
    IsMinimum { n | ∃ S : Tree, SpeciesOn S X ∧ AllowedTree allow S ∧
      n = totalSource genes S } (F X) := by
  sorry

theorem optimalCount {X : Taxa} {genes : List Tree} {allow : Allowed}
    {F : Taxa → Option ℕ} {K : Taxa → ℕ}
    (hne : X.Nonempty) (hg : ∀ G ∈ genes, GeneOn G X)
    (hp : ∀ A P Q, P.Perm Q → (allow A P ↔ allow A Q))
    (hf : Bellman genes allow X F) (hk : BellmanCounts genes allow F K X) :
    K X = match F X with
      | none => 0
      | some n => (optimalHierarchies genes allow X n).card := by
  sorry

theorem sourceExpands {X : Taxa} {G S : Tree}
    (hg : GeneOn G X) (hs : SpeciesOn S X) :
    ∃ u : Fin S.size, Maps S (desc G G.root) u ∧
      ∃ H : Capacity G, ValidCapacity H (desc S u) ∧ capacityCost H ≤ sourceLoss G S ∧
        ∀ v, SupportDup G v → H.dup v = true := by
  sorry

theorem removeExtraDuplications {X initial : Taxa} {G : Tree} {H : Capacity G}
    (hg : GeneOn G X) (h : ValidCapacity H initial) :
    ∃ J : Capacity G, ValidCapacity J initial ∧ ExactDups J ∧
      capacityCost J ≤ capacityCost H := by
  sorry

theorem starFromCapacity {X : Taxa} {G S : Tree} {H : Capacity G}
    (hg : GeneOn G X) (hs : SpeciesOn S X) (hstar : Star S)
    (h : ValidCapacity H X) (hd : ExactDups H) :
    sourceLoss G S ≤ capacityCost H := by
  sorry

theorem starLossBound {X : Taxa} {G S T : Tree}
    (hg : GeneOn G X) (hs : SpeciesOn S X) (ht : SpeciesOn T X) (hstar : Star T) :
    sourceLoss G T ≤ sourceLoss G S + originPenalty G S := by
  sorry

theorem completeStarOptimal {X : Taxa} {genes : List Tree} {S T : Tree}
    (hg : ∀ G ∈ genes, GeneOn G X ∧ desc G G.root = X)
    (hs : SpeciesOn S X) (ht : SpeciesOn T X) (hstar : Star T) :
    totalSource genes T ≤ totalSource genes S := by
  sorry

end LossSpeciesChallenge
