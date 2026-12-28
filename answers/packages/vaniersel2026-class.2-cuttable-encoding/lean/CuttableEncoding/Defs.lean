module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.List.Chain
public import Mathlib.Tactic.FinCases

set_option autoImplicit false

@[expose] public section

namespace CuttableEncoding

structure Graph (V : Type) where
  Adj : V → V → Prop
  symmetric : ∀ ⦃u v⦄, Adj u v → Adj v u
  loopless : ∀ v, ¬Adj v v

variable {V X : Type}

def Walk (R : V → V → Prop) (a b : V) (w : List V) : Prop :=
  w.head? = some a ∧ w.getLast? = some b ∧ w.IsChain R

def Reachable (R : V → V → Prop) (a b : V) : Prop :=
  ∃ w, Walk R a b w

def Shortest (R : V → V → Prop) (a b : V) (d : ℕ) : Prop :=
  (∃ w, Walk R a b w ∧ w.length = d + 1) ∧
    ∀ w, Walk R a b w → d + 1 ≤ w.length

def Degree (R : V → V → Prop) (a : V) (n : ℕ) : Prop :=
  ∃ s : Finset V, (∀ b, b ∈ s ↔ R a b) ∧ s.card = n

def Connected (R : V → V → Prop) : Prop :=
  ∀ a b, Reachable R a b

def Marked (label : X ↪ V) (a : V) : Prop :=
  ∃ x, label x = a

def SimplePath (R : V → V → Prop) (a b : V) (w : List V) : Prop :=
  Walk R a b w ∧ w.Nodup

def Interior (w : List V) : List V :=
  (w.drop 1).take (w.length - 2)

def LongRun (R : V → V → Prop) (label : X ↪ V) (L : ℕ) (w : List V) : Prop :=
  L + 1 ≤ w.length ∧ (∀ v ∈ w, Marked label v) ∧
  ∃ a b, SimplePath R a b w ∧
    Degree (fun u v => R u v ∧ Marked label v) a 1 ∧
    Degree (fun u v => R u v ∧ Marked label v) b 1

def Ends (w : List V) (a b : V) : Prop :=
  (w.head? = some a ∧ w.getLast? = some b) ∨
    (w.head? = some b ∧ w.getLast? = some a)

def Endpoint (R : V → V → Prop) (label : X ↪ V) (L : ℕ) (a : V) : Prop :=
  ∃ w b, LongRun R label L w ∧ Ends w a b

def Retained (R : V → V → Prop) (label : X ↪ V) (L : ℕ) (a : V) : Prop :=
  ∀ w, LongRun R label L w → a ∉ Interior w

def Consecutive (w : List V) (a b : V) : Prop :=
  ∃ pre post : List V, w = pre ++ a :: b :: post ∨ w = pre ++ b :: a :: post

def ForestAdj (R : V → V → Prop) (label : X ↪ V) (L : ℕ) (a b : V) : Prop :=
  R a b ∧ Retained R label L a ∧ Retained R label L b ∧
    ∀ w, LongRun R label L w → ¬ Consecutive w a b

def CycleAt {m : ℕ} (i : ℕ) : Fin (m + 3) :=
  ⟨i % (m + 3), Nat.mod_lt _ (by omega)⟩

def Cycle (R : V → V → Prop) {m : ℕ} (c : Fin (m + 3) ↪ V) : Prop :=
  ∀ i, R (c i) (c (CycleAt (i.val + 1)))

def Acyclic (R : V → V → Prop) : Prop :=
  ∀ (m : ℕ) (c : Fin (m + 3) ↪ V), ¬ Cycle R c

def Eligible (R : V → V → Prop) (label : X ↪ V) (L : ℕ)
    (a b : V) (d : ℕ) : Prop :=
  a ≠ b ∧ Retained R label L a ∧ Retained R label L b ∧
    (d < L ∨ (d = L ∧ ∀ w, LongRun R label L w → Ends w a b → w.length ≠ L + 1))

def SameCore {W : Type} (R : V → V → Prop) (S : W → W → Prop)
    (label : X ↪ V) (other : X ↪ W) : Prop :=
  ∃ f : V ≃ W, (∀ a b, R a b ↔ S (f a) (f b)) ∧
    ∀ x, f (label x) = other x

def CoreBinary (R : V → V → Prop) (label : X ↪ V) : Prop :=
  (∃ _x : X, True) ∧ Connected R ∧
    (∀ v, Marked label v → Degree R v 2) ∧
    (∀ v, ¬ Marked label v → Degree R v 3)

def Covers (R : V → V → Prop) (label : X ↪ V) (L : ℕ)
    (dist : X → X → ℕ) : Prop :=
  let F := ForestAdj R label L
  let B := Endpoint R label L
  (∀ v, Degree F v 3 → ∃ a : Fin 3 ↪ X,
      (∀ i, B (label (a i))) ∧
      ∀ i j : Fin 3, i ≠ j →
        Eligible R label L (label (a i)) (label (a j)) (dist (a i) (a j)) ∧
        ∃ w, SimplePath F (label (a i)) (label (a j)) w ∧ v ∈ w) ∧
  (∀ a b : X, a ≠ b → B (label a) → B (label b) →
    Reachable F (label a) (label b) →
    (∀ z : X, B (label z) → Reachable F (label a) (label z) → z = a ∨ z = b) →
    Eligible R label L (label a) (label b) (dist a b)) ∧
  (∀ p : X, Retained R label L (label p) → ¬ B (label p) →
    ∃ a b : X, a ≠ b ∧ B (label a) ∧ B (label b) ∧
      Eligible R label L (label p) (label a) (dist p a) ∧
      Eligible R label L (label p) (label b) (dist p b) ∧
      ∃ w, SimplePath F (label a) (label b) w ∧ label p ∈ w)

def ForestPromise (R : V → V → Prop) (label : X ↪ V) (L : ℕ)
    (dist : X → X → ℕ) : Prop :=
  (∀ v, Marked label v) ∨ (Acyclic (ForestAdj R label L) ∧ Covers R label L dist)

def Bridge (R : V → V → Prop) (a b : V) : Prop :=
  R a b ∧ ¬ Reachable (fun u v => R u v ∧
    ¬ ((u = a ∧ v = b) ∨ (u = b ∧ v = a))) a b

def Cuttable (R : V → V → Prop) (q : ℕ) : Prop :=
  ∀ (m : ℕ) (c : Fin (m + 3) ↪ V), Cycle R c →
    q ≤ m + 3 ∧ ∃ i : Fin (m + 3), ∀ j < q,
      ∃ v, Bridge R (c (CycleAt (i.val + j))) v

def Binary (R : V → V → Prop) (label : X ↪ V) : Prop :=
  Connected R ∧ (∀ v, Marked label v → Degree R v 1) ∧
    (∀ v, ¬ Marked label v → Degree R v 3)

def DisplaysSplit (R : V → V → Prop) (label : X ↪ V) (t : Fin 4 ↪ X) : Prop :=
  ∃ u w : List V, SimplePath R (label (t 0)) (label (t 1)) u ∧
    SimplePath R (label (t 2)) (label (t 3)) w ∧
    ∀ p, p ∈ u → p ∉ w

def PathWeight (f : V → V → ℕ) (w : List V) : ℕ :=
  ((w.zip w.tail).map fun (a, b) => f a b).sum

def HasWeightedMetric (R : V → V → Prop) (label : X ↪ V)
    (f : V → V → ℕ) (dist : X → X → ℕ) : Prop :=
  (∀ a b, f a b = f b a) ∧ (∀ a b, R a b → 0 < f a b) ∧
  ∀ a b : X,
    (∃ w, Walk R (label a) (label b) w ∧ PathWeight f w = dist a b) ∧
    ∀ w, Walk R (label a) (label b) w → dist a b ≤ PathWeight f w

end CuttableEncoding
