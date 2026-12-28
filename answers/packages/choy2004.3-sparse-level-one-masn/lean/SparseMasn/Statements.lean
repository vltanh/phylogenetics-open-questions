module

public import SparseMasn.Defs
public import Mathlib.Data.Nat.Find
public import Mathlib.Data.Finset.Prod

@[expose] public section

open Finset
open scoped BigOperators Classical
noncomputable section

namespace SparseMasn

variable {n v w : ℕ}

namespace Network

abbrev Below (N : Network n v) := Reaches N.Edge

def descendants (N : Network n v) (a : Fin v) : Finset (Fin v) :=
  univ.filter (N.Below a)

def ancestors (N : Network n v) (a : Fin v) : Finset (Fin v) :=
  univ.filter (fun x => N.Below x a)

structure Gall (N : Network n v) (s h : Fin v) (l m : List (Fin v)) : Prop where
  left : Follows N.Edge s (l ++ [h])
  right : Follows N.Edge s (m ++ [h])
  ne : l ≠ m
  disjoint : ∀ x ∈ l, x ∉ m

/-- Distinct hybrid sinks cannot have galls with two shared vertices. -/
def BlockLevelOne (N : Network n v) : Prop :=
  ∀ s h l m t g r q a b, N.Gall s h l m → N.Gall t g r q →
    a ∈ h :: (l.reverse ++ s :: m) → b ∈ h :: (l.reverse ++ s :: m) →
    a ∈ g :: (r.reverse ++ t :: q) → b ∈ g :: (r.reverse ++ t :: q) → a ≠ b → h = g

def On (s : Fin v) (l m : List (Fin v)) (a : Fin v) : Prop := a = s ∨ a ∈ l ∨ a ∈ m

def Legal (N : Network n v) (u : State v) (τ : Option (Fin v)) : Prop :=
  (u.2 = false ∧ τ = none) ∨ ∃ h, u.2 = true ∧ N.ArmTarget u.1 h ∧ τ = some h

def Live (N : Network n v) (u : State v) : Prop := ∃ τ, N.Legal u τ

def area (N : Network n v) (u : State v) : Set (Fin v) :=
  {x | N.Below u.1 x ∧ (u.2 = true → ∀ h, N.ArmTarget u.1 h → ¬N.Below h x)}

def Move (N : Network n v) (u i : State v) : Prop :=
  N.Live u ∧ N.Live i ∧ N.Edge u.1 i.1 ∧ N.area i ⊆ N.area u

def Pair (N : Network n v) (u a b : State v) : Prop :=
  N.Move u a ∧ N.Move u b ∧ a.1 ≠ b.1 ∧ Disjoint (N.area a) (N.area b)

def states (N : Network n v) : Grammar n v where
  literal u := if N.Live u then N.label u.1 else none
  descend u := (univ.filter (N.Move u)).toList
  join u := (univ.filter (fun a : State v × State v => N.Pair u a.1 a.2)).toList

abbrev rank (N : Network n v) (x : Fin v) : ℕ := #(N.ancestors x)

def arms (N : Network n v) (h : Fin v) : Finset (Fin v) :=
  univ.filter (fun x => N.ArmTarget x h)

def layer (N : Network n v) (x : Fin v) (k : ℕ) : Finset (Fin v) :=
  (N.ancestors x).filter (fun a => N.rank a = k)

def residue_set (N : Network n v) (b : ℕ) (y : Fin v) : Finset ℕ :=
  (N.parents y).biUnion fun x =>
    (range (N.rank y - N.rank x)).image fun i => (N.rank x + 1 + i) % b

def seeds (N : Network n v) (b r : ℕ) : Finset (Fin v) :=
  univ.filter (fun y => r ∈ N.residue_set b y)

def LocalEdge (N : Network n v) (B : Finset (Fin v)) (x y : Fin v) : Prop :=
  N.Edge x y ∧ y ∉ B

def nearby (N : Network n v) (B : Finset (Fin v)) (y : Fin v) : Finset (Fin v) :=
  univ.filter (fun x => Reaches (N.LocalEdge B) x y)

def Active (N : Network n v) (S : Finset (Fin v)) (x : Fin v) : Prop :=
  ∃ y ∈ S, N.Below x y

def exits (N : Network n v) (S : Finset (Fin v)) (x : Fin v) : Finset (Fin v) :=
  univ.filter (fun a => N.Edge x a ∧ N.Active S a)

def binary (N : Network n v) (S : Finset (Fin v)) : Finset (Fin v) :=
  univ.filter (fun x => #(N.exits S x) = 2)

def activeHybrids (N : Network n v) (S : Finset (Fin v)) : Finset (Fin v) :=
  univ.filter (fun h => N.Active S h ∧ N.Hybrid h)

def owner (N : Network n v) (h : Fin v) : Fin v :=
  if t : ∃ s l m, N.Gall s h l m then t.choose else N.root

def surplus (N : Network n v) (S : Finset (Fin v)) : Finset (Fin v) :=
  N.binary S \ (N.activeHybrids S).image N.owner

def owners (N : Network n v) (S : Finset (Fin v)) (x : Fin v) : Finset (Fin v) :=
  (univ.filter (fun h => N.Active S h ∧ N.ArmTarget x h)).image N.owner

def core (N : Network n v) (S : Finset (Fin v)) : Finset (Fin v) :=
  S ∪ N.surplus S

def marks (N : Network n v) (S : Finset (Fin v)) : Finset (Fin v) :=
  N.core S ∪ (N.core S).biUnion (N.owners S)

def Before (N : Network n v) (B : Finset (Fin v)) (x y : Fin v) : Prop :=
  x ∉ B ∧ N.Edge x y

def First (N : Network n v) (B : Finset (Fin v)) (x y : Fin v) : Prop :=
  Reaches (N.Before B) x y ∧ y ∈ B

/-- A separator with a unique first exit below each vertex and short local ancestry. -/
structure Partition (N : Network n v) (b : ℕ) (B : Finset (Fin v)) : Prop where
  size : b * #B ≤ 16 * v
  nearby : ∀ x, #(N.nearby B x) ≤ 2 * b
  unique : ∀ {x y z}, N.First B x y → N.First B x z → y = z

def Split (N : Network n v) (x : Fin v) : Prop := ∃ h l m, N.Gall x h l m

end Network

def Fork (G : Grammar n v) (u a b : State v) : Prop :=
  (a,b) ∈ G.join u ∨ (b,a) ∈ G.join u

def Closed (G : Grammar n v) : Prop :=
  ∀ {u a b}, Fork G u a b → G.Edge u a ∧ G.Edge u b

def Best (G : Grammar n v) (H : Grammar n w)
    (s : State v → State w → ℕ) : Prop :=
  ∀ u z, ∃ T, Optimal G H u z T ∧ s u z = T.leafCount

def optimum (G : Grammar n v) (H : Grammar n w) (u : State v) (z : State w) : ℕ :=
  Nat.findGreatest (fun k => ∃ T, Accepts G u T ∧ Accepts H z T ∧ k = T.leafCount) (2 ^ v)

def OpenArc (G : Grammar n v) (B : Finset (Fin v)) (x y : State v) : Prop :=
  x.1 ∉ B ∧ G.Edge x y

def Local (G : Grammar n v) (B : Finset (Fin v)) (u x : State v) : Prop :=
  Reaches (OpenArc G B) u x ∧ x.1 ∉ B

def Exit (G : Grammar n v) (B : Finset (Fin v)) (u x : State v) : Prop :=
  Reaches (OpenArc G B) u x ∧ x.1 ∈ B

def Sealed (G : Grammar n v) (B : Finset (Fin v)) (u : State v) : Prop :=
  ∀ x, ¬Exit G B u x

def Linear (G : Grammar n v) (B : Finset (Fin v)) : Prop :=
  ∀ {u a b}, u.1 ∉ B → Fork G u a b → Sealed G B a ∨ Sealed G B b

def LocalLabel (G : Grammar n v) (B : Finset (Fin v)) (u : State v) (i : Fin n) : Prop :=
  ∃ x, Local G B u x ∧ G.literal x = some i

def Apart (G : Grammar n v) (B : Finset (Fin v)) (H : Grammar n w) (C : Finset (Fin w))
    (u : State v) (z : State w) : Prop :=
  ∀ i, LocalLabel G B u i → ¬LocalLabel H C z i

def boundary (G : Grammar n v) (B : Finset (Fin v)) (u : State v) : Finset (State v) :=
  univ.filter (Exit G B u)

def localRows (G : Grammar n v) (B : Finset (Fin v)) (i : Fin n) : Finset (State v) :=
  univ.filter (fun x => LocalLabel G B x i)

def Escapes (G : Grammar n v) (B : Finset (Fin v)) (u : State v) (T : Tree n) : Prop :=
  ∃ x, Exit G B u x ∧ Accepts G x T

def LocalFork (G : Grammar n v) (B : Finset (Fin v)) (u a b : State v) : Prop :=
  ∃ x, Local G B u x ∧ Fork G x a b

def Side (G : Grammar n v) (B : Finset (Fin v)) (u x a : State v) : Prop :=
  ∃ b, LocalFork G B u a b ∧ Exit G B b x

def weight (G : Grammar n v) (B : Finset (Fin v)) (u x : State v)
    (f : State v → ℕ) : ℕ :=
  (univ.filter (Side G B u x)).sup f

def adjacentSides (G : Grammar n v) (B : Finset (Fin v)) (u x : State v) :
    Finset (State v) := univ.filter (fun a => ∃ b, Fork G u a b ∧ Exit G B b x)

def shortcut (G : Grammar n v) (B : Finset (Fin v)) (H : Grammar n w)
    (C : Finset (Fin w)) (s : State v → State w → ℕ) (u : State v) (z : State w) : ℕ :=
  max ((boundary G B u).sup (fun x => s x z)) <|
  max ((boundary H C z).sup (fun r => s u r)) <|
    ((boundary G B u) ×ˢ (boundary H C z)).sup fun p =>
      weight G B u p.1 (fun a => s a p.2) + weight H C z p.2 (fun c => s p.1 c)

def Border (B : Finset (Fin v)) (C : Finset (Fin w)) (u : State v) (z : State w) : Prop :=
  u.1 ∈ B ∨ z.1 ∈ C

def Retain (G : Grammar n v) (B : Finset (Fin v)) (H : Grammar n w)
    (C : Finset (Fin w)) (u : State v) (z : State w) : Prop :=
  Border B C u z ∨ ¬Apart G B H C u z

def resolve (G : Grammar n v) (B : Finset (Fin v)) (H : Grammar n w)
    (C : Finset (Fin w)) (s : State v → State w → ℕ) (u : State v) (z : State w) : ℕ :=
  if Retain G B H C u z then s u z else shortcut G B H C s u z

def Consistent (G : Grammar n v) (B : Finset (Fin v)) (H : Grammar n w)
    (C : Finset (Fin w)) (s : State v → State w → ℕ) : Prop :=
  ∀ u z, Retain G B H C u z → s u z = recurrence G H (resolve G B H C s) u z

def masked (G : Grammar n v) (B : Finset (Fin v)) (H : Grammar n w)
    (C : Finset (Fin w)) (u : State v) (z : State w) : ℕ :=
  if Retain G B H C u z then optimum G H u z else 0

def ports (B : Finset (Fin v)) : Finset (State v) := B ×ˢ univ

def proposals (G : Grammar n v) (B : Finset (Fin v)) (H : Grammar n w)
    (C : Finset (Fin w)) : ℕ :=
  ∑ i, #(localRows G B i) * #(localRows H C i)

def retained (G : Grammar n v) (B : Finset (Fin v)) (H : Grammar n w)
    (C : Finset (Fin w)) : Finset (State v × State w) :=
  univ.filter (fun t => Retain G B H C t.1 t.2)

def slots (G : Grammar n v) (B : Finset (Fin v)) (C : Finset (Fin w)) : ℕ :=
  (∑ u, #(boundary G B u)) * #(ports C)

def work (G : Grammar n v) (B : Finset (Fin v)) (H : Grammar n w)
    (C : Finset (Fin w)) : ℕ :=
  v + w + proposals G B H C + #(retained G B H C) + slots G B C + slots H C B

def stride (n : ℕ) : ℕ := Nat.findGreatest (fun i => i^3 ≤ n) n + 1

def Agreement (N : Network n v) (M : Network n w) (T : Tree n) : Prop :=
  N.Displays N.root none T ∧ M.Displays M.root none T ∧
  ∀ U, N.Displays N.root none U → M.Displays M.root none U → U.leafCount ≤ T.leafCount

abbrev Sides (v w : ℕ) := State v → State v → State w → ℕ

def Maintained (G : Grammar n v) (B : Finset (Fin v)) (C : Finset (Fin w))
    (s : State v → State w → ℕ) (A : Sides v w) : Prop :=
  ∀ u x z, z.1 ∈ C → A u x z =
    if x ∈ boundary G B u then
      if u.1 ∈ B then 0 else max
        ((adjacentSides G B u x).sup (fun a => s a z))
        ((G.descend u).toFinset.sup (fun a => A a x z))
    else 0

def query (G : Grammar n v) (B : Finset (Fin v)) (H : Grammar n w)
    (C : Finset (Fin w)) (s : State v → State w → ℕ) (A : Sides v w) (R : Sides w v)
    (u : State v) (z : State w) : ℕ :=
  if Retain G B H C u z then s u z else
    max ((boundary G B u).sup (fun x => s x z)) <|
      max ((boundary H C z).sup (fun r => s u r)) <|
        ((boundary G B u) ×ˢ (boundary H C z)).sup fun p => A u p.1 p.2 + R z p.2 p.1

def Filled (G : Grammar n v) (B : Finset (Fin v)) (H : Grammar n w)
    (C : Finset (Fin w)) (s : State v → State w → ℕ) (A : Sides v w) (R : Sides w v) : Prop :=
  Maintained G B C s A ∧ Maintained H C B (fun z u => s u z) R ∧
  ∀ u z, Retain G B H C u z → s u z = recurrence G H (query G B H C s A R) u z

end SparseMasn
