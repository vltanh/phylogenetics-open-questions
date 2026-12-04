import Mathlib

namespace CuttableRoot

universe u v
variable {A : Type u}

def Walk (R : A → A → Prop) (a b : A) (w : List A) : Prop :=
  w.head? = some a ∧ w.getLast? = some b ∧ w.IsChain R

def Reachable (R : A → A → Prop) (a b : A) : Prop :=
  ∃ w, Walk R a b w

def SameEdge (a b c d : A) : Prop :=
  (a = c ∧ b = d) ∨ (a = d ∧ b = c)

structure Graph (V : Type u) where
  Adj : V → V → Prop
  symmetric : Symmetric Adj
  loopless : Irreflexive Adj

variable {V : Type u}

def Graph.Connected (U : Graph V) : Prop :=
  ∀ a b, Reachable U.Adj a b

def Graph.Degree [Fintype V] (U : Graph V) (a : V) (n : ℕ) : Prop :=
  ∃ s : Finset V, (∀ b, b ∈ s ↔ U.Adj a b) ∧ s.card = n

def Graph.Binary [Fintype V] (U : Graph V) : Prop :=
  U.Connected ∧ (∃ a, U.Degree a 1) ∧ ∀ a, U.Degree a 1 ∨ U.Degree a 3

def Graph.Bridge (U : Graph V) (a b : V) : Prop :=
  U.Adj a b ∧ ¬ Reachable (fun x y => U.Adj x y ∧ ¬ SameEdge x y a b) a b

def Graph.Port (U : Graph V) (a : V) : Prop :=
  ∃ b, U.Bridge a b

def cycleIndex {m : ℕ} (k : ℕ) : Fin (m + 3) :=
  ⟨k % (m + 3), Nat.mod_lt _ (by omega)⟩

def Graph.IsCycle (U : Graph V) {m : ℕ} (c : Fin (m + 3) ↪ V) : Prop :=
  ∀ i, U.Adj (c i) (c (cycleIndex (i.val + 1)))

def Graph.Cuttable (U : Graph V) (q : ℕ) : Prop :=
  ∀ (m : ℕ) (c : Fin (m + 3) ↪ V), U.IsCycle c →
    q ≤ m + 3 ∧ ∃ i : Fin (m + 3), ∀ j < q, U.Port (c (cycleIndex (i.val + j)))

def Graph.SupportTree [Fintype V] (U T : Graph V) : Prop :=
  (∀ a b, T.Adj a b → U.Adj a b) ∧ T.Connected ∧
    (∀ (m : ℕ) (c : Fin (m + 3) ↪ V), ¬ T.IsCycle c) ∧
    ∀ a, T.Degree a 1 ↔ U.Degree a 1

def SubdividedAdj (U : Graph V) (a b : V) : Option V → Option V → Prop
  | none, none => False
  | none, some x => x = a ∨ x = b
  | some x, none => x = a ∨ x = b
  | some x, some y => U.Adj x y ∧ ¬ SameEdge x y a b

def ArcDegree {A : Type u} (D : A → A → Prop) (a : A) (n : ℕ) : Prop :=
  ∃ s : Finset A, (∀ b, b ∈ s ↔ D a b) ∧ s.card = n

def PrescribedTreeChild [Fintype V] (U : Graph V) (a b : V)
    (D : Option V → Option V → Prop) : Prop :=
  (∀ x y, SubdividedAdj U a b x y ↔ D x y ∨ D y x) ∧
  (∃ rank : Option V → ℕ, ∀ x y, D x y → rank x < rank y) ∧
  ArcDegree (fun x y => D y x) none 0 ∧ ArcDegree D none 2 ∧
  (∀ x, U.Degree x 1 → ArcDegree (fun u v => D v u) (some x) 1 ∧
      ArcDegree D (some x) 0) ∧
  (∀ x, U.Degree x 3 →
    (ArcDegree (fun u v => D v u) (some x) 1 ∧ ArcDegree D (some x) 2) ∨
    (ArcDegree (fun u v => D v u) (some x) 2 ∧ ArcDegree D (some x) 1)) ∧
  (∀ x y, D x y → ∃ z, D x z ∧ ArcDegree (fun u v => D v u) z 1)

def Graph.NonbridgeCode [LinearOrder V] (U : Graph V) :=
  {e : V × V // e.1 < e.2 ∧ U.Adj e.1 e.2 ∧ ¬ U.Bridge e.1 e.2}

def PaddedVertex [LinearOrder V] (U : Graph V) (q : ℕ) :=
  V ⊕ (U.NonbridgeCode × Fin q × Bool)

def pathVertex [LinearOrder V] (U : Graph V) (q : ℕ)
    (e : U.NonbridgeCode) (i : ℕ) : PaddedVertex U q :=
  if i = 0 then Sum.inl e.val.1
  else if h : i - 1 < q then Sum.inr (e, ⟨i - 1, h⟩, false)
  else Sum.inl e.val.2

def PaddedAdj [LinearOrder V] (U : Graph V) (q : ℕ) (x y : PaddedVertex U q) : Prop :=
  (∃ a b, U.Bridge a b ∧ SameEdge x y (Sum.inl a) (Sum.inl b)) ∨
  (∃ (e : U.NonbridgeCode) (i : ℕ), i ≤ q ∧
    SameEdge x y (pathVertex U q e i) (pathVertex U q e (i + 1))) ∨
  (∃ (e : U.NonbridgeCode) (i : Fin q),
    SameEdge x y (Sum.inr (e, i, false)) (Sum.inr (e, i, true)))

def innerVertices (w : List V) : List V :=
  (w.drop 1).take (w.length - 2)

def Displays {A : Type v} [LinearOrder A] (T : Graph A) (R : V → V → Prop)
    (labels : A → Option V) : Prop :=
  ∃ (f : A ↪ V) (p : A → A → List V),
    (∀ a x, labels a = some x → f a = x) ∧
    (∀ a b, a < b → T.Adj a b →
      Walk R (f a) (f b) (p a b) ∧ (p a b).Nodup ∧
      ∀ x, x ∈ innerVertices (p a b) → ∀ c, f c ≠ x) ∧
    ∀ a b c d, a < b → c < d → T.Adj a b → T.Adj c d →
      (a ≠ c ∨ b ≠ d) →
      ∀ x, x ∈ innerVertices (p a b) → x ∉ innerVertices (p c d)

end CuttableRoot
