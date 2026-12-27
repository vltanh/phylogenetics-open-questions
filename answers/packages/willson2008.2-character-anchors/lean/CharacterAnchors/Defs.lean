module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Logic.Relation

@[expose] public section

set_option autoImplicit false

namespace CharacterAnchors

abbrev Genome := Finset ℕ

structure Network (n : ℕ) where
  root : Fin n
  arcs : Finset (Fin n × Fin n)
  observed : Finset (Fin n)
  mutated : Fin n → Genome
  origin : Fin n → Genome

def Arc {n : ℕ} (N : Network n) (u v : Fin n) : Prop := (u, v) ∈ N.arcs

def Anc {n : ℕ} (N : Network n) (u v : Fin n) : Prop :=
  Relation.ReflTransGen (Arc N) u v

def Parents {n : ℕ} (N : Network n) (v : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (fun u => (u, v) ∈ N.arcs)

def Children {n : ℕ} (N : Network n) (u : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (fun v => (u, v) ∈ N.arcs)

def Normal {n : ℕ} (N : Network n) (v : Fin n) : Prop := (Parents N v).card ≤ 1

def Hybrid {n : ℕ} (N : Network n) (v : Fin n) : Prop := 2 ≤ (Parents N v).card

def Leaf {n : ℕ} (N : Network n) (v : Fin n) : Prop := Children N v = ∅

def NormalPath {n : ℕ} (N : Network n) (u v : Fin n) : Prop :=
  Relation.ReflTransGen (fun a b => Arc N a b ∧ Normal N b) u v

def GraphAxioms {n : ℕ} (N : Network n) : Prop :=
  (∀ v, Anc N N.root v ∧ ¬ Relation.TransGen (Arc N) v v) ∧
  (∀ u v, Arc N u v → ¬ ∃ w, w ≠ u ∧ w ≠ v ∧ Anc N u w ∧ Anc N w v) ∧
  N.root ∈ N.observed ∧
  (∀ v, (Children N v).card ≤ 1 → v ∈ N.observed) ∧
  (∀ v, ∃ x ∈ N.observed, NormalPath N v x)

def MutationalAxioms {n : ℕ} (N : Network n) : Prop :=
  (∀ v, N.origin v ⊆ N.mutated v) ∧
  (∀ u v, u ≠ v → Disjoint (N.origin u) (N.origin v)) ∧
  N.mutated N.root = ∅ ∧ N.origin N.root = ∅ ∧
  (∀ u v, Arc N u v → Normal N v → N.mutated v = N.mutated u ∪ N.origin v) ∧
  ∀ v, Hybrid N v →
    N.mutated v = N.origin v ∪
      (Parents N v).biUnion (fun p => N.mutated v ∩ N.mutated p) ∧
    ∀ p, Arc N p v → N.origin p ⊆ N.mutated v

def SimpleHomoplasy {n : ℕ} (N : Network n) : Prop := GraphAxioms N ∧ MutationalAxioms N

def PositiveNormals {n : ℕ} (N : Network n) : Prop :=
  ∀ v, v ≠ N.root → Normal N v → (N.origin v).Nonempty

def AtMostTwo {n : ℕ} (N : Network n) : Prop := ∀ v, (Parents N v).card ≤ 2

def SeparatedParents {n : ℕ} (N : Network n) : Prop :=
  ∀ p h, Arc N p h → Hybrid N h →
    Normal N p ∧ ∀ c, Arc N p c → c ≠ h → Normal N c

def ParentalLoss {n : ℕ} (N : Network n) : Prop :=
  ∀ p h, Arc N p h → Hybrid N h → N.mutated h ∩ N.mutated p ⊂ N.mutated p

def Temporal {n : ℕ} (N : Network n) : Prop :=
  ∃ t : Fin n → ℕ, (∀ u v, Arc N u v → t u < t v) ∧
    ∀ p q x, Arc N p x → Arc N q x → t p = t q

def support {n : ℕ} (N : Network n) (i : ℕ) : Finset (Fin n) :=
  N.observed.filter (fun v => i ∈ N.mutated v)

def privateSites {n : ℕ} (N : Network n) (x : Fin n) : Genome :=
  (N.mutated x).filter (fun i => support N i = {x})

def inherited {n : ℕ} (N : Network n) (x : Fin n) : Genome :=
  N.mutated x \ privateSites N x

def ParentPool {n : ℕ} (N : Network n) (x : Fin n) (Y : Finset (Fin n)) : Prop :=
  Y ⊆ N.observed ∧ x ∉ Y ∧ Parents N x ⊆ Y

def SoleCarrier {n : ℕ} (N : Network n) (x : Fin n)
    (Y : Finset (Fin n)) (p : Fin n) (i : ℕ) : Prop :=
  i ∈ inherited N x ∧ support N i ∩ Y = {p}

def normalCandidate {n : ℕ} (N : Network n) (x p : Fin n) : Prop :=
  (privateSites N x).Nonempty ∧ N.mutated p = inherited N x

def pairCandidate {n : ℕ} (N : Network n) (x p q : Fin n) : Prop :=
  p ≠ q ∧ inherited N x ⊆ N.mutated p ∪ N.mutated q

def newOrigin {n : ℕ} (B : Network n) (G : Genome) : Genome :=
  G \ B.observed.biUnion B.mutated

structure Extension (n : ℕ) where
  network : Network (n + 1)
  old : Fin n ↪ Fin (n + 1)
  leaf : Fin (n + 1)

def Extends {n : ℕ} (E : Extension n) (B : Network n)
    (G : Genome) (P : Finset (Fin n)) : Prop :=
  (∀ x, x = E.leaf ↔ ¬ ∃ v, E.old v = x) ∧
  E.network.root = E.old B.root ∧ Leaf E.network E.leaf ∧
  E.leaf ∈ E.network.observed ∧ E.network.mutated E.leaf = G ∧
  (∀ v, (E.old v ∈ E.network.observed ↔ v ∈ B.observed) ∧
    E.network.mutated (E.old v) = B.mutated v ∧
    E.network.origin (E.old v) = B.origin v ∧
    (Arc E.network (E.old v) E.leaf ↔ v ∈ P)) ∧
  ∀ u v, Arc E.network (E.old u) (E.old v) ↔ Arc B u v

def CanAttach {n : ℕ} (B : Network n) (G : Genome) (P : Finset (Fin n)) : Prop :=
  ∃ E : Extension n, Extends E B G P ∧ SimpleHomoplasy E.network ∧
    PositiveNormals E.network ∧ AtMostTwo E.network

def ActiveParents {n : ℕ} (N : Network n) : Prop :=
  ∀ p h, Arc N p h → Hybrid N h → (N.origin p).Nonempty

def LabeledFork {n : ℕ} (N : Network n) (x p q : Fin n) : Prop :=
  x ≠ p ∧ x ≠ q ∧ p ≠ q ∧
  (∃ i, support N i = {x, p}) ∧ (∃ j, support N j = {x, q}) ∧
  inherited N x = N.mutated p ∪ N.mutated q

def TerminalFork {n : ℕ} (N : Network n) (x p q : Fin n) : Prop :=
  Leaf N x ∧ Hybrid N x ∧ Parents N x = {p, q} ∧
  Children N p = {x} ∧ Children N q = {x}

def LastCommon {n : ℕ} (N : Network n) (Y : Finset (Fin n)) (u : Fin n) : Prop :=
  (∀ v ∈ Y, Anc N u v) ∧ ∀ z, (∀ v ∈ Y, Anc N z v) → Anc N z u

def Independent {n : ℕ} (B : Network n) (P : Finset (Fin n)) : Prop :=
  ∀ p ∈ P, ∀ q ∈ P, Anc B p q → p = q

end CharacterAnchors
