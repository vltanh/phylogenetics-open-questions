module

public import Mathlib

@[expose] public section

set_option autoImplicit false
open scoped BigOperators
open Classical

namespace BandGibbsChallenge

structure PrefixGraph (V : Type) (m : ℕ) where
  start : V
  accepts : V → Prop
  edge : Fin m → V → V → ℝ

def BoundedRows {V : Type} [Fintype V] {m : ℕ} (G : PrefixGraph V m) : Prop :=
  (∀ i u v, 0 ≤ G.edge i u v) ∧ ∀ i u, ∑ v, G.edge i u v ≤ 1

abbrev Path (V : Type) (m : ℕ) := Fin (m + 1) → V
abbrev Band (V : Type) (m : ℕ) := Fin (m + 1) → V → Prop

def Inside {V : Type} {m : ℕ} (B : Band V m) (p : Path V m) : Prop :=
  ∀ i, B i (p i)

def Accepted {V : Type} {m : ℕ} (G : PrefixGraph V m) (p : Path V m) : Prop :=
  p 0 = G.start ∧ G.accepts (p (Fin.last m))

noncomputable def productWeight {V : Type} {m : ℕ} (G : PrefixGraph V m) (p : Path V m) : ℝ :=
  ∏ i, G.edge i (p i.castSucc) (p i.succ)

noncomputable def acceptedWeight {V : Type} {m : ℕ} (G : PrefixGraph V m)
    (p : Path V m) : ℝ :=
  if Accepted G p then productWeight G p else 0

noncomputable def total {V : Type} [Fintype V] {m : ℕ} (G : PrefixGraph V m) : ℝ :=
  ∑ p : Path V m, acceptedWeight G p

noncomputable def insideMass {V : Type} [Fintype V] {m : ℕ}
    (G : PrefixGraph V m) (B : Band V m) : ℝ :=
  ∑ p : Path V m, if Inside B p then acceptedWeight G p else 0

def PrefixInside {V : Type} {m : ℕ} (B : Band V m) (k : Fin (m + 1))
    (p : Path V k.val) : Prop :=
  ∀ i : Fin (k.val + 1), B ⟨i.val, by omega⟩ (p i)

noncomputable def prefixProduct {V : Type} {m : ℕ} (G : PrefixGraph V m)
    (k : Fin (m + 1)) (p : Path V k.val) : ℝ :=
  ∏ i : Fin k.val, G.edge ⟨i.val, by omega⟩ (p i.castSucc) (p i.succ)

noncomputable def bandForward {V : Type} [Fintype V] {m : ℕ}
    (G : PrefixGraph V m) (B : Band V m) (k : Fin (m + 1)) (v : V) : ℝ :=
  ∑ p : Path V k.val,
    if p 0 = G.start ∧ p (Fin.last k.val) = v ∧ PrefixInside B k p then
      prefixProduct G k p
    else 0

noncomputable def exitBound {V : Type} [Fintype V] {m : ℕ}
    (G : PrefixGraph V m) (B : Band V m) : ℝ :=
  ∑ i : Fin m, ∑ u, ∑ v,
    if B i.castSucc u ∧ ¬ B i.succ v then
      bandForward G B i.castSucc u * G.edge i u v
    else 0

noncomputable def flagForward {V : Type} [Fintype V] {m : ℕ}
    (G : PrefixGraph V m) (B : Band V m) (k : Fin (m + 1)) (v : V) (flag : Bool) : ℝ :=
  ∑ p : Path V k.val,
    if p 0 = G.start ∧ p (Fin.last k.val) = v ∧
        (flag = true ↔ ¬ PrefixInside B k p) then prefixProduct G k p else 0

noncomputable def escapedBefore {V : Type} {m : ℕ} (B : Band V m) (p : Path V m)
    (k : Fin (m + 1)) : Bool :=
  if ∃ i : Fin (m + 1), i ≤ k ∧ ¬ B i (p i) then true else false

noncomputable def tracebackMass {V : Type} [Fintype V] {m : ℕ}
    (G : PrefixGraph V m) (B : Band V m) (p : Path V m) : ℝ :=
  let history := fun k => flagForward G B k (p k) (escapedBefore B p k)
  let classMass := if Inside B p then insideMass G B else total G - insideMass G B
  history (Fin.last m) / classMass *
    ∏ i : Fin m, history i.castSucc * G.edge i (p i.castSucc) (p i.succ) / history i.succ

noncomputable def earlyThreshold (inBand firstExit : ℝ) : ℝ :=
  if 0 < inBand then inBand / (inBand + firstExit) else 0

noncomputable def earlyProbability {V : Type} [Fintype V] {m : ℕ}
    (G : PrefixGraph V m) (B : Band V m) : ℝ :=
  earlyThreshold (insideMass G B) (exitBound G B)

noncomputable def algorithmPathMass {V : Type} [Fintype V] {m : ℕ}
    (G : PrefixGraph V m) (B : Band V m) (p : Path V m) : ℝ :=
  let early := earlyProbability G B
  let inPosterior := insideMass G B / total G
  let w := acceptedWeight G p
  if Inside B p then
    early * (w / insideMass G B) + (inPosterior - early) * (w / insideMass G B)
  else
    (1 - inPosterior) * (w / (total G - insideMass G B))

noncomputable def expectedCost (early bandCost fallbackCost : ℝ) : ℝ :=
  bandCost + (1 - early) * fallbackCost

abbrev Cell (n : ℕ) := Fin (n + 1) × Bool

def emits (b : Bool) : ℕ := if b then 1 else 0

structure LeafFactors (A : Type) [Fintype A] (m : ℕ) where
  transitionTree : Fin m → Bool → Option Bool → ℝ
  emissionTree : Fin m → Option A → ℝ
  trans_nonneg : ∀ i a b, 0 ≤ transitionTree i a b
  emit_nonneg : ∀ i b, 0 ≤ emissionTree i b
  trans_positive : ∀ i a, 0 < transitionTree i a none
  emit_positive : ∀ i, 0 < emissionTree i none
  trans_sum : ∀ i a, (∑ b : Bool, transitionTree i a (some b)) = transitionTree i a none
  emit_sum : ∀ i, (∑ x : A, emissionTree i (some x)) = emissionTree i none

noncomputable def transProfile {A : Type} [Fintype A] {m : ℕ} (F : LeafFactors A m)
    (i : Fin m) (a b : Bool) : ℝ :=
  F.transitionTree i a (some b) / F.transitionTree i a none

noncomputable def emitProfile {A : Type} [Fintype A] {m : ℕ} (F : LeafFactors A m)
    (i : Fin m) (x : A) : ℝ :=
  F.emissionTree i (some x) / F.emissionTree i none

noncomputable def inducedGraph {A : Type} [Fintype A] {m n : ℕ} (F : LeafFactors A m)
    (x : Fin n → A) : PrefixGraph (Cell n) m where
  start := (0, true)
  accepts := fun v => v.1.val = n
  edge := fun i u v =>
    if v.1.val = u.1.val + emits v.2 then
      transProfile F i u.2 v.2 *
        if v.2 then
          if h : u.1.val < n then emitProfile F i (x ⟨u.1.val, h⟩) else 0
        else 1
    else 0

noncomputable def frozenFactor {A : Type} [Fintype A] {m : ℕ} (F : LeafFactors A m) : ℝ :=
  ∏ i, F.transitionTree i true none * F.transitionTree i false none * F.emissionTree i none

noncomputable def originalPathWeight {A : Type} [Fintype A] {m n : ℕ}
    (F : LeafFactors A m) (x : Fin n → A) (p : Path (Cell n) m) : ℝ :=
  let G := inducedGraph F x
  if Accepted G p then
    ∏ i : Fin m,
      let u := p i.castSucc
      let v := p i.succ
      if v.1.val = u.1.val + emits v.2 then
        F.transitionTree i u.2 (some v.2) * F.transitionTree i (!u.2) none *
          if v.2 then
            if h : u.1.val < n then F.emissionTree i (some (x ⟨u.1.val, h⟩)) else 0
          else F.emissionTree i none
      else 0
  else 0

def guideBand {m n : ℕ} (guide : Path (Cell n) m) : Band (Cell n) m :=
  fun i v => v.1 = (guide i).1

def ValidGuide {A : Type} [Fintype A] {m n : ℕ}
    (F : LeafFactors A m) (x : Fin n → A) (guide : Path (Cell n) m) : Prop :=
  Accepted (inducedGraph F x) guide ∧ ∀ i : Fin m,
    (guide i.succ).1.val = (guide i.castSucc).1.val + emits (guide i.succ).2

def NearGuide {A : Type} [Fintype A] {m n : ℕ}
    (F : LeafFactors A m) (x : Fin n → A) (guide : Path (Cell n) m) (eps : ℝ) : Prop :=
  (∀ i : Fin m, 1 - eps ≤ transProfile F i (guide i.castSucc).2 (guide i.succ).2) ∧
  (∀ (i : Fin m) (h : (guide i.castSucc).1.val < n), (guide i.succ).2 = true →
    1 - eps ≤ emitProfile F i (x ⟨(guide i.castSucc).1.val, h⟩))

noncomputable def refreshKernel {A : Type} (station : A → ℝ) (retain : ℝ) (a b : A) : ℝ :=
  retain * (if a = b then 1 else 0) + (1 - retain) * station b

noncomputable def feasibleCountPairs (m n : ℕ) : ℕ :=
  ((Finset.univ : Finset (Fin (m + 1) × Fin (n + 1))).filter
    (fun p => p.2.val ≤ p.1.val ∧ p.1.val - p.2.val ≤ m - n)).card

end BandGibbsChallenge
