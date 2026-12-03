module

public import Mathlib

@[expose] public section

namespace IndelRoundingChallenge

/-- The oriented edges of a rooted tree on a finite set of vertices. -/
structure Tree where
  order : ℕ
  root : Fin order
  edges : Finset (Fin order × Fin order)
  noLoop : ∀ e ∈ edges, e.1 ≠ e.2
  noOpposite : ∀ e ∈ edges, (e.2, e.1) ∉ edges
  connected : ∀ v, Relation.ReflTransGen (fun a b => (a,b) ∈ edges) root v
  size : edges.card + 1 = order

def Tree.Adj (T : Tree) (a b : Fin T.order) : Prop :=
  (a,b) ∈ T.edges ∨ (b,a) ∈ T.edges

def Tree.Leaf (T : Tree) (v : Fin T.order) : Prop :=
  ∀ w, (v,w) ∉ T.edges

def Tree.OnPath (T : Tree) (v a b : Fin T.order) : Prop :=
  v = a ∨ v = b ∨ ¬Relation.ReflTransGen
    (fun x y => T.Adj x y ∧ x ≠ v ∧ y ≠ v) a b

abbrev Site (L : ℕ) := Fin (L + 2)

def RealSite {L : ℕ} (i : Site L) : Prop := 0 < i.val ∧ i.val ≤ L

def previous {L : ℕ} (i : Site L) : Site L := ⟨i.val - 1, by omega⟩

abbrev Direction := Bool

/-- False is the ordered mismatch 01. True is 10. -/
def mismatch (d l r : Bool) : Prop := l = d ∧ r = !d

def bit (x : Bool) : ℝ := if x then 1 else 0

structure Instance where
  tree : Tree
  width : ℕ
  observations : Fin tree.order → Site width → Bool
  slope : (Fin tree.order × Fin tree.order) → Direction → ℝ
  opening : (Fin tree.order × Fin tree.order) → Direction → ℝ
  slope_nonneg : ∀ e d, 0 ≤ slope e d
  opening_nonneg : ∀ e d, 0 ≤ opening e d

def Instance.Forced (P : Instance) (i : Site P.width) (v : Fin P.tree.order) : Prop :=
  i.val = 0 ∨ i.val = P.width + 1 ∨
    ∃ a b, P.tree.Leaf a ∧ P.tree.Leaf b ∧
      P.observations a i = true ∧ P.observations b i = true ∧ P.tree.OnPath v a b

abbrev Extension (P : Instance) := Fin P.tree.order → Site P.width → Bool

def Admissible (P : Instance) (B : Extension P) : Prop :=
  (∀ v i, P.tree.Leaf v → RealSite i → B v i = P.observations v i) ∧
    (∀ v i, P.Forced i v → B v i = true)

def ConnectedPresence (P : Instance) (B : Extension P) : Prop :=
  ∀ i a b, B a i = true → B b i = true →
    Relation.ReflTransGen (fun u v => P.tree.Adj u v ∧ B u i = true ∧ B v i = true) a b

def AnchorAt (P : Instance) (B : Extension P) (e : Fin P.tree.order × Fin P.tree.order)
    (i : Site P.width) : Prop := B e.1 i = true ∧ B e.2 i = true

def Starts (P : Instance) (B : Extension P) (e : Fin P.tree.order × Fin P.tree.order)
    (d : Direction) (i : Site P.width) : Prop :=
  mismatch d (B e.1 i) (B e.2 i) ∧
    ∃ a < i, AnchorAt P B e a ∧
      ∀ j, a < j → j < i →
        ¬AnchorAt P B e j ∧ ¬mismatch d (B e.1 j) (B e.2 j)

noncomputable def extensionCost (P : Instance) (B : Extension P) : ℝ := by
  classical
  exact ∑ e ∈ P.tree.edges, ∑ d : Direction, ∑ i : Site P.width,
    if RealSite i then
      (if mismatch d (B e.1 i) (B e.2 i) then P.slope e d else 0) +
        (if Starts P B e d i then P.opening e d else 0)
    else 0

structure Fractional (P : Instance) where
  x : Fin P.tree.order → Site P.width → ℝ
  anchor : (Fin P.tree.order × Fin P.tree.order) → Site P.width → ℝ
  u : (Fin P.tree.order × Fin P.tree.order) → Direction → Site P.width → ℝ
  v : (Fin P.tree.order × Fin P.tree.order) → Direction → Site P.width → ℝ
  w : (Fin P.tree.order × Fin P.tree.order) → Direction → Site P.width → ℝ

def Conjunction (z s t : ℝ) : Prop := s+t-1 ≤ z ∧ z ≤ s ∧ z ≤ t

def Fractional.Base {P : Instance} (Q : Fractional P) : Prop :=
  (∀ v i, 0 ≤ Q.x v i ∧ Q.x v i ≤ 1) ∧
  (∀ v i, P.tree.Leaf v → RealSite i → Q.x v i = bit (P.observations v i)) ∧
  (∀ v i, P.Forced i v → Q.x v i = 1) ∧
  (∀ e ∈ P.tree.edges, ∀ i, 0 ≤ Q.anchor e i ∧
    Conjunction (Q.anchor e i) (Q.x e.1 i) (Q.x e.2 i)) ∧
  (∀ e ∈ P.tree.edges, ∀ d i,
    0 ≤ Q.u e d i ∧ 0 ≤ Q.v e d i ∧ Q.v e d i ≤ 1 ∧
      0 ≤ Q.w e d i ∧ Q.w e d i ≤ 1 ∧
      (i.val = 0 → Q.v e d i = 0) ∧
      Conjunction (Q.u e d i)
        (if d then Q.x e.1 i else 1-Q.x e.1 i)
        (if d then 1-Q.x e.2 i else Q.x e.2 i))

/-- Table 1 with the inequality signs and indices obtained from its Boolean clauses. -/
def Fractional.Corrected {P : Instance} (Q : Fractional P) : Prop :=
  Q.Base ∧ ∀ e ∈ P.tree.edges, ∀ d i, 0 < i.val →
    let u := Q.u e d i
    let v := Q.v e d i
    let prior := Q.v e d (previous i)
    let w := Q.w e d i
    let a := Q.anchor e i
    u ≤ v ∧ prior-a ≤ v ∧ v ≤ u+prior ∧ v ≤ u+1-a ∧
      w ≤ v ∧ w ≤ 1-prior ∧ v-prior ≤ w

/-- The discrepant rows as printed in the December 2005 author copy. -/
def Fractional.Printed {P : Instance} (Q : Fractional P) : Prop :=
  Q.Base ∧ ∀ e ∈ P.tree.edges, ∀ d i, 0 < i.val →
    let u := Q.u e d i
    let v := Q.v e d i
    let prior := Q.v e d (previous i)
    let w := Q.w e d i
    let a := Q.anchor e i
    u ≤ v ∧ prior-a ≤ v ∧ v ≤ u+prior ∧ v ≤ u+a ∧
      w ≤ prior ∧ w ≤ 1-v ∧ v-prior ≤ w

noncomputable def Fractional.objective {P : Instance} (Q : Fractional P) : ℝ := by
  classical
  exact ∑ e ∈ P.tree.edges, ∑ d : Direction, ∑ i : Site P.width,
    if RealSite i then P.slope e d * Q.u e d i + P.opening e d * Q.w e d i else 0

noncomputable def demands (P : Instance) : ℕ := by
  classical
  exact ((Finset.univ : Finset (Site P.width × Fin P.tree.order)).filter fun (i,v) =>
    RealSite i ∧ P.tree.Leaf v ∧ P.observations v i = false ∧
      ∃ a, P.tree.Leaf a ∧ P.observations a i = true).card

noncomputable def harmonic (D : ℕ) : ℝ :=
  ∑ j ∈ Finset.range D, 1 / ((j : ℝ) + 1)

def Symmetric (P : Instance) : Prop :=
  ∀ e ∈ P.tree.edges,
    P.slope e false = P.slope e true ∧ P.opening e false = P.opening e true

def OpeningOnly (P : Instance) : Prop :=
  ∀ e ∈ P.tree.edges, ∀ d, P.slope e d = 0

/-- Repeated copies of the four-column star, separated by all-ones columns. -/
def RepeatedGapStar (P : Instance) (copies : ℕ) : Prop :=
  P.width = 5 * copies - 1 ∧ ∃ tell : Fin 4 ≃ Fin P.tree.order,
    P.tree.root = tell 0 ∧
    P.tree.edges = {(tell 0,tell 1), (tell 0,tell 2), (tell 0,tell 3)} ∧
    (∀ i : Site P.width, RealSite i →
      P.observations (tell 1) i = (i.val % 5 == 3 || i.val % 5 == 0) ∧
      P.observations (tell 2) i = (i.val % 5 == 2 || i.val % 5 == 4 || i.val % 5 == 0) ∧
      P.observations (tell 3) i = (i.val % 5 == 1 || i.val % 5 == 4 || i.val % 5 == 0)) ∧
    ∀ e ∈ P.tree.edges, ∀ d, P.slope e d = 0 ∧ P.opening e d = 1

abbrev GapStar (P : Instance) : Prop := RepeatedGapStar P 1


/-- Literal Table 1 cannot encode a heterogeneous observed column. -/
theorem printed_infeasible (P : Instance) (i : Site P.width) (hi : RealSite i)
    (a b : Fin P.tree.order) (ha : P.tree.Leaf a) (hb : P.tree.Leaf b)
    (hd : P.observations a i ≠ P.observations b i) :
    ¬ ∃ Q : Fractional P, Q.Printed := by
  sorry

/-- Lemma 1, the anchor-interval capacity bound, up to a given column. -/
theorem anchor_bound (P : Instance) (Q : Fractional P) (hQ : Q.Corrected)
    (e : Fin P.tree.order × Fin P.tree.order) (he : e ∈ P.tree.edges)
    (a i : Site P.width) (hBefore : a < i)
    (hA : P.Forced a e.1) (hB : P.Forced a e.2) :
    |Q.x e.1 i - Q.x e.2 i| ≤ Q.u e false i + Q.u e true i ∧
      Q.u e false i + Q.u e true i ≤
        ∑ j ∈ (Finset.univ.filter fun j : Site P.width => a < j ∧ j ≤ i),
          (Q.w e false j + Q.w e true j) := by
  sorry

/-- Theorem 2, the bound from threshold rounding with asymmetric affine costs. -/
theorem threshold_bound (P : Instance) (hL : 0 < P.width)
    (Q : Fractional P) (hQ : Q.Corrected) :
    ∃ B : Extension P, Admissible P B ∧ ConnectedPresence P B ∧
      extensionCost P B ≤ (P.width : ℝ) * Q.objective := by
  sorry

/-- Theorem 3, weighted symmetric opening-only indels. -/
theorem opening_only_bound (P : Instance) (hS : Symmetric P) (hB : OpeningOnly P)
    (Q : Fractional P) (hQ : Q.Corrected) :
    ∃ B : Extension P, Admissible P B ∧ ConnectedPresence P B ∧
      extensionCost P B ≤ 2 * harmonic (demands P) * Q.objective := by
  sorry

/-- Theorem 3, weighted symmetric affine indels. -/
theorem symmetric_affine_bound (P : Instance) (hS : Symmetric P)
    (Q : Fractional P) (hQ : Q.Corrected) :
    ∃ B : Extension P, Admissible P B ∧ ConnectedPresence P B ∧
      extensionCost P B ≤ (2 + Real.sqrt (P.width : ℝ)) * harmonic (demands P) *
        Q.objective := by
  sorry

/-- The data for the three-leaf construction define an instance. -/
theorem gap_star_exists (copies : ℕ) (hCopies : 0 < copies) :
    ∃ P : Instance, RepeatedGapStar P copies := by
  sorry

/-- Section 3, a fractional witness of cost 7/2 against integral optimum 4. -/
theorem gap_star (P : Instance) (hP : GapStar P) :
    (∃ Q : Fractional P, Q.Corrected ∧ Q.objective = 7 / 2) ∧
      (∃ B : Extension P, Admissible P B ∧ extensionCost P B = 4) ∧
      ∀ B : Extension P, Admissible P B → 4 ≤ extensionCost P B := by
  sorry

/-- Section 3, copies separated by forced anchors amplify the additive gap. -/
theorem repeated_gap_star (P : Instance) (copies : ℕ) (hCopies : 0 < copies)
    (hP : RepeatedGapStar P copies) :
    (∃ Q : Fractional P, Q.Corrected ∧ Q.objective = (copies : ℝ) * (7 / 2)) ∧
      (∃ B : Extension P, Admissible P B ∧ extensionCost P B = 4 * (copies : ℝ)) ∧
      ∀ B : Extension P, Admissible P B → 4 * (copies : ℝ) ≤ extensionCost P B := by
  sorry

end IndelRoundingChallenge
