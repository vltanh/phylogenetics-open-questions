module

public import Mathlib.Tactic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section
set_option autoImplicit false

open scoped BigOperators

namespace HorizontalHybrid
noncomputable section

structure Network where
  vertices : ℕ
  edges : ℕ
  endpoint : Fin edges → Fin vertices × Fin vertices
  hybrid : Finset (Fin edges)

abbrev Vertex (G : Network) := Fin G.vertices
abbrev Edge (G : Network) := Fin G.edges
abbrev RootVertex (G : Network) := Fin (G.vertices + 1)

def touches {G : Network} (e : Edge G) (v : Vertex G) : Prop :=
  (G.endpoint e).1 = v ∨ (G.endpoint e).2 = v

def joins {G : Network} (e : Edge G) (a b : Vertex G) : Prop :=
  G.endpoint e = (a, b) ∨ G.endpoint e = (b, a)

def Adj (G : Network) (a b : Vertex G) : Prop :=
  ∃ e, joins e a b

noncomputable def degree (G : Network) (v : Vertex G) : ℕ := by
  classical
  exact (Finset.univ.filter (fun e : Edge G => touches e v)).card

def cyclePairs {V : Type*} (c : List V) : List (V × V) :=
  c.zip (c.drop 1 ++ c.take 1)

def IsCycle (G : Network) (c : List (Vertex G)) : Prop :=
  c.Nodup ∧ 3 ≤ c.length ∧ ∀ ab ∈ cyclePairs c, Adj G ab.1 ab.2

def OnCycle {G : Network} (e : Edge G) (c : List (Vertex G)) : Prop :=
  ∃ ab ∈ cyclePairs c, joins e ab.1 ab.2

def HybridTriple {G : Network} (c : List (Vertex G)) (h u v : Vertex G) : Prop :=
  u ≠ v ∧
  (∃ e ∈ G.hybrid, OnCycle e c ∧ G.endpoint e = (u, h)) ∧
  (∃ e ∈ G.hybrid, OnCycle e c ∧ G.endpoint e = (v, h)) ∧
  ∀ e ∈ G.hybrid, OnCycle e c →
    G.endpoint e = (u, h) ∨ G.endpoint e = (v, h)

def IsSimpleBinaryCactus (G : Network) : Prop :=
  2 ≤ G.vertices ∧
  (∀ e, (G.endpoint e).1 ≠ (G.endpoint e).2) ∧
  (∀ e f : Edge G, joins e (G.endpoint f).1 (G.endpoint f).2 → e = f) ∧
  (∀ a b, Relation.ReflTransGen (Adj G) a b) ∧
  (∀ v, degree G v = 1 ∨ degree G v = 3) ∧
  (∀ c d, IsCycle G c → IsCycle G d → (∃ v, v ∈ c ∧ v ∈ d) →
      ∀ e, OnCycle e c ↔ OnCycle e d) ∧
  (∀ c, IsCycle G c → ∃ h u v, HybridTriple c h u v) ∧
  ∀ e ∈ G.hybrid, ∃ c, IsCycle G c ∧ OnCycle e c

def OutsideStep {G : Network} (c : List (Vertex G)) (v a b : Vertex G) : Prop :=
  (a = v ∨ a ∉ c) ∧ (b = v ∨ b ∉ c) ∧ Adj G a b

def ExcludedAt {G : Network} (c : List (Vertex G)) (v : Vertex G) (e : Edge G) : Prop :=
  ¬ OnCycle e c ∧
  (Relation.ReflTransGen (OutsideStep c v) v (G.endpoint e).1 ∨
   Relation.ReflTransGen (OutsideStep c v) v (G.endpoint e).2)

def Screen (G : Network) (e : Edge G) : Prop :=
  e ∉ G.hybrid ∧
  ∀ c h u v, IsCycle G c → HybridTriple c h u v →
    ¬ ExcludedAt c h e ∧ ¬ ExcludedAt c u e ∧ ¬ ExcludedAt c v e

def crown (G : Network) : RootVertex G := ⟨G.vertices, Nat.lt_succ_self _⟩

def embed {G : Network} (v : Vertex G) : RootVertex G :=
  ⟨v.val, Nat.lt_trans v.isLt (Nat.lt_succ_self _)⟩

structure Arc (G : Network) where
  parent : RootVertex G
  child : RootVertex G
  hybrid : Bool

def orientedArcs (G : Network) (root : Edge G) (dir : Edge G → Bool) : List (Arc G) :=
  (List.finRange G.edges).flatMap fun e =>
    let a := embed (G.endpoint e).1
    let b := embed (G.endpoint e).2
    if e = root then
      [⟨crown G, a, false⟩, ⟨crown G, b, decide (e ∈ G.hybrid)⟩]
    else if e ∈ G.hybrid then
      [⟨a, b, true⟩]
    else if dir e then
      [⟨a, b, false⟩]
    else
      [⟨b, a, false⟩]

def ReachStep {G : Network} (A : List (Arc G)) (u v : RootVertex G) : Prop :=
  ∃ a ∈ A, a.parent = u ∧ a.child = v

def indegree {G : Network} (A : List (Arc G)) (v : RootVertex G) : ℕ :=
  (A.filter fun a => decide (a.child = v)).length

def outdegree {G : Network} (A : List (Arc G)) (v : RootVertex G) : ℕ :=
  (A.filter fun a => decide (a.parent = v)).length

def IsRooted (G : Network) (A : List (Arc G)) : Prop :=
  indegree A (crown G) = 0 ∧ outdegree A (crown G) = 2 ∧
  (∀ v, Relation.ReflTransGen (ReachStep A) (crown G) v) ∧
  (∀ v, ¬ Relation.TransGen (ReachStep A) v v) ∧
  (∀ v : Vertex G, degree G v = 1 → indegree A (embed v) = 1 ∧ outdegree A (embed v) = 0) ∧
  ∀ v : Vertex G, degree G v = 3 →
    if ∃ e ∈ G.hybrid, (G.endpoint e).2 = v
    then indegree A (embed v) = 2 ∧ outdegree A (embed v) = 1
    else indegree A (embed v) = 1 ∧ outdegree A (embed v) = 2

def Ages (G : Network) (A : List (Arc G)) (age : RootVertex G → ℕ) : Prop :=
  (∀ v : Vertex G, degree G v = 1 → age (embed v) = 0) ∧
  ∀ a ∈ A, if a.hybrid then age a.parent = age a.child else age a.child < age a.parent

def AdmissibleRoot (G : Network) (e : Edge G) : Prop :=
  ∃ dir age, IsRooted G (orientedArcs G e dir) ∧ Ages G (orientedArcs G e dir) age

abbrev OrdinaryEdge (G : Network) := {e : Edge G // e ∉ G.hybrid}

def physicalLengths (G : Network) (f : OrdinaryEdge G → ℝ) (e : Edge G) : ℝ :=
  if h : e ∉ G.hybrid then f ⟨e, h⟩ else 0

structure Parameters (m r : ℕ) where
  length : Fin m → ℝ
  inheritance : Fin r → ℝ

def InBox {m r : ℕ} (a L : ℝ) (x : Parameters m r) : Prop :=
  (∀ e, x.length e ∈ Set.Icc a L) ∧
  ∀ h, x.inheritance h ∈ Set.Icc (0 : ℝ) 1

noncomputable def gap {m r : ℕ} (x y : Parameters m r) : ℝ :=
  6 * (∑ e, |x.length e - y.length e|) +
  4 * (∑ h, |x.inheritance h - y.inheritance h|)

abbrev QuartetTable (K : ℕ) := Fin K → Fin 3 → ℝ

def IsCF (K : ℕ) (c : QuartetTable K) : Prop :=
  (∀ q i, 0 ≤ c q i) ∧ ∀ q, ∑ i, c q i = 1

noncomputable def deviance (K : ℕ) (c p : QuartetTable K) : ℝ :=
  100 * ∑ q, ∑ i, if c q i = 0 then 0 else c q i * Real.log (c q i / p q i)

noncomputable def floorCF (M : ℕ) (L : ℝ) : ℝ :=
  Real.exp (-6 * (M : ℝ) * L) / 3

structure CFCertificate (K m r M : ℕ) (a L : ℝ) where
  cf : Parameters m r → QuartetTable K
  distribution : ∀ x, InBox a L x → IsCF K (cf x)
  bounded : ∀ x, InBox a L x → ∀ q i, floorCF M L ≤ cf x q i
  perturbation : ∀ x y, InBox a L x → InBox a L y →
    ∀ q i, |cf x q i - cf y q i| ≤ gap x y

structure ComponentModels (T : Type*) (K M : ℕ) (a L : ℝ) where
  m : T → ℕ
  r : T → ℕ
  law : (t : T) → CFCertificate K (m t) (r t) M a L

def Covers (S : Finset ℝ) (a b δ : ℝ) : Prop :=
  (∀ y ∈ S, y ∈ Set.Icc a b) ∧
  ∀ x ∈ Set.Icc a b, ∃ y ∈ S, |x - y| ≤ δ

def OnGrid {m r : ℕ} (S B : Finset ℝ) (x : Parameters m r) : Prop :=
  (∀ e, x.length e ∈ S) ∧ ∀ h, x.inheritance h ∈ B

end
end HorizontalHybrid
