import Mathlib

set_option autoImplicit false

open scoped BigOperators

namespace MinRSColoringChallenge
noncomputable section
open Classical

structure Triple (α : Type) where
  left : α
  right : α
  out : α
  deriving DecidableEq

def Pair {α : Type} [DecidableEq α] (t : Triple α) : Finset α := {t.left, t.right}

def ValidInput {α : Type} [DecidableEq α] (L : Finset α) (R : Finset (Triple α)) : Prop :=
  ∀ t ∈ R, t.left ∈ L ∧ t.right ∈ L ∧ t.out ∈ L ∧
    t.left ≠ t.right ∧ t.out ∉ Pair t

abbrev Family (α : Type) := Finset (Finset α)

def Hierarchy {α : Type} [DecidableEq α] (L : Finset α) (H : Family α) : Prop :=
  L ∈ H ∧ (∀ A ∈ H, A ⊆ L ∧ 2 ≤ A.card) ∧
    ∀ A ∈ H, ∀ B ∈ H, Disjoint A B ∨ A ⊆ B ∨ B ⊆ A

def Displays {α : Type} [DecidableEq α] (H : Family α) (R : Finset (Triple α)) : Prop :=
  ∀ t ∈ R, ∃ C ∈ H, Pair t ⊆ C ∧ t.out ∉ C

def LeastContainer {α : Type} [DecidableEq α] (H : Family α)
    (P C : Finset α) : Prop :=
  C ∈ H ∧ P ⊆ C ∧ ∀ D ∈ H, P ⊆ D → C ⊆ D

def HeightTwo {α : Type} [DecidableEq α] (L : Finset α) (H : Family α) : Prop :=
  ∀ A ∈ H, ∀ B ∈ H, A ≠ L → B ≠ L → A ≠ B → Disjoint A B

def AhoEdge {α : Type} [DecidableEq α] (L : Finset α) (R : Finset (Triple α))
    (x y : α) : Prop :=
  x ≠ y ∧ x ∈ L ∧ y ∈ L ∧ ∃ t ∈ R, Pair t = {x, y} ∧ t.out ∈ L

def AhoBlock {α : Type} [DecidableEq α] (L : Finset α) (R : Finset (Triple α))
    (x : α) : Finset α :=
  L.filter (Relation.ReflTransGen (AhoEdge L R) x)

def Blocks {α : Type} [DecidableEq α] (L : Finset α) (R : Finset (Triple α)) : Family α :=
  (L.image (AhoBlock L R)).filter (fun A => 2 ≤ A.card)

def Flat {α : Type} [DecidableEq α] (L : Finset α) (R : Finset (Triple α)) : Prop :=
  ∀ A ∈ Blocks L R, ∀ t ∈ R, Pair t ⊆ A → t.out ∉ A

def WitnessEdge {α : Type} [DecidableEq α] (R : Finset (Triple α)) (A B : Finset α)
    (x y : α) : Prop :=
  x ≠ y ∧ x ∈ A ∧ y ∈ A ∧ ∃ t ∈ R, Pair t = {x, y} ∧ t.out ∈ B

def WitnessConnected {α : Type} [DecidableEq α] (R : Finset (Triple α)) (A B : Finset α) :
    Prop :=
  ∀ x ∈ A, ∀ y ∈ A, Relation.ReflTransGen (WitnessEdge R A B) x y

def ConnectedConflict {α : Type} [DecidableEq α] (R : Finset (Triple α)) (A B : Finset α) :
    Prop :=
  A ≠ B ∧ (WitnessConnected R A B ∨ WitnessConnected R B A)

def AnyConflict {α : Type} [DecidableEq α] (R : Finset (Triple α)) (A B : Finset α) : Prop :=
  A ≠ B ∧ ((∃ x y, WitnessEdge R A B x y) ∨ ∃ x y, WitnessEdge R B A x y)

def ProperColoring {β : Type} (V : Finset β) (adjacent : β → β → Prop) {k : ℕ}
    (color : {v // v ∈ V} → Fin k) : Prop :=
  ∀ a b : {v // v ∈ V}, adjacent a.val b.val → color a ≠ color b

def Colorable {β : Type} (V : Finset β) (adjacent : β → β → Prop) (k : ℕ) : Prop :=
  ∃ color : {v // v ∈ V} → Fin k, ProperColoring V adjacent color

def Chromatic {β : Type} (V : Finset β) (adjacent : β → β → Prop) : ℕ :=
  sInf {k : ℕ | Colorable V adjacent k}

def ClosePairs {α : Type} [DecidableEq α] (R : Finset (Triple α)) : Family α :=
  R.image Pair

abbrev PairDomain {α : Type} [DecidableEq α] (R : Finset (Triple α)) :=
  {p // p ∈ ClosePairs R}

def Forbidden {α : Type} [DecidableEq α] (R : Finset (Triple α)) (p : Finset α) : Finset α :=
  (R.filter fun t => Pair t = p).image Triple.out

def PairConflict {α : Type} [DecidableEq α] (R : Finset (Triple α))
    (p q : Finset α) : Prop :=
  p ≠ q ∧ (¬ Disjoint p (Forbidden R q) ∨ ¬ Disjoint q (Forbidden R p))

def Positives {α : Type} [DecidableEq α] (L : Finset α) {R : Finset (Triple α)}
    {k : ℕ} (color : PairDomain R → Fin k) (j : Fin k) : Finset α :=
  L.filter fun x => ∃ p : PairDomain R, color p = j ∧ x ∈ p.val

def Negatives {α : Type} [DecidableEq α] (L : Finset α) {R : Finset (Triple α)}
    {k : ℕ} (color : PairDomain R → Fin k) (j : Fin k) : Finset α :=
  L.filter fun z => ∃ p : PairDomain R, color p = j ∧ z ∈ Forbidden R p.val

def Laminar {α : Type} [DecidableEq α] (L : Finset α) (H : Family α) : Prop :=
  (∀ C ∈ H, C ⊆ L ∧ 2 ≤ C.card) ∧
    ∀ A ∈ H, ∀ B ∈ H, Disjoint A B ∨ A ⊆ B ∨ B ⊆ A

def Completion {α : Type} [DecidableEq α] (L : Finset α) {R : Finset (Triple α)}
    {k : ℕ} (color : PairDomain R → Fin k) : Prop :=
  ∃ H : Family α, Laminar L H ∧
    ∀ j : Fin k, (Positives L color j).Nonempty →
      ∃ C ∈ H, Positives L color j ⊆ C ∧ Disjoint C (Negatives L color j)

def GroupExpansion {α : Type} [DecidableEq α] (L : Finset α) {R : Finset (Triple α)}
    {k : ℕ} (color : PairDomain R → Fin k) : Finset (Triple α) :=
  ((L.product (L.product L)).image fun xy : α × (α × α) =>
    (⟨xy.1, xy.2.1, xy.2.2⟩ : Triple α)).filter fun t =>
      t.left ≠ t.right ∧ ∃ j : Fin k, Pair t ⊆ Positives L color j ∧
        t.out ∈ Negatives L color j

def SevenTriples : Finset (Triple ℕ) :=
  {⟨2, 3, 1⟩, ⟨5, 6, 2⟩, ⟨0, 3, 5⟩, ⟨0, 4, 2⟩}

def FlatGapTriples (k : ℕ) : Finset (Triple ℕ) :=
  (Finset.range k).biUnion fun i =>
    insert (⟨3*i, 3*i+2, 3*k⟩ : Triple ℕ) <|
      ((Finset.range k).erase i).image fun j => ⟨3*i, 3*i+1, 3*j+2⟩

end
noncomputable section
open Classical

/-- Every non-singleton root Aho block has a proper least cluster. -/
theorem rootBlockContainer {α : Type} [DecidableEq α] (L : Finset α) (R : Finset (Triple α))
    (H : Family α) (hR : ValidInput L R) (hH : Hierarchy L H) (hD : Displays H R)
    (A : Finset α) (hA : A ∈ Blocks L R) :
    ∃ C, LeastContainer H A C ∧ C ⊂ L := by
  sorry

/-- Theorem 1, connected cross-witnesses force different block containers. -/
theorem connectedWitnessForcesDifference {α : Type} [DecidableEq α]
    (L : Finset α) (R : Finset (Triple α)) (H : Family α)
    (hR : ValidInput L R) (hH : Hierarchy L H) (hD : Displays H R)
    (A B C D : Finset α) (hA : A ∈ Blocks L R) (hB : B ∈ Blocks L R)
    (hC : LeastContainer H A C) (hD' : LeastContainer H B D)
    (hconflict : ConnectedConflict R A B) : C ≠ D := by
  sorry

/-- Theorem 1, the root witness graph gives an unrestricted lower bound. -/
theorem connectedChromaticLower {α : Type} [DecidableEq α]
    (L : Finset α) (R : Finset (Triple α)) (H : Family α)
    (hR : ValidInput L R) (hH : Hierarchy L H) (hD : Displays H R) :
    1 + Chromatic (Blocks L R) (ConnectedConflict R) ≤ H.card := by
  sorry

/-- Theorem 1, an ordinary coloring constructs an optimum among height-two trees. -/
theorem flatHeightTwo {α : Type} [DecidableEq α] (L : Finset α) (R : Finset (Triple α))
    (hL : 2 ≤ L.card) (hR : ValidInput L R) (hflat : Flat L R) (k : ℕ) :
    Colorable (Blocks L R) (AnyConflict R) k ↔
      ∃ H : Family α, Hierarchy L H ∧ Displays H R ∧ HeightTwo L H ∧ H.card ≤ k+1 := by
  sorry

/-- Corollary 2, matching root chromatic numbers certify an unrestricted optimum. -/
theorem chromaticSandwichExact {α : Type} [DecidableEq α]
    (L : Finset α) (R : Finset (Triple α)) (hL : 2 ≤ L.card)
    (hR : ValidInput L R) (hflat : Flat L R)
    (hequal : Chromatic (Blocks L R) (ConnectedConflict R) =
              Chromatic (Blocks L R) (AnyConflict R)) :
    ∃ H : Family α, Hierarchy L H ∧ Displays H R ∧
      H.card = 1 + Chromatic (Blocks L R) (AnyConflict R) ∧
      ∀ D : Family α, Hierarchy L D → Displays D R → H.card ≤ D.card := by
  sorry

/-- Theorem 3, a fixed coloring can be checked by grouped-triplet expansion. -/
theorem fixedColorCompletion {α : Type} [DecidableEq α] (L : Finset α)
    (R : Finset (Triple α)) (hL : 2 ≤ L.card) (hR : ValidInput L R)
    (k : ℕ) (color : PairDomain R → Fin k)
    (hconsistent : ∀ j, Disjoint (Positives L color j) (Negatives L color j)) :
    Completion L color ↔
      ∃ H : Family α, Hierarchy L H ∧ Displays H (GroupExpansion L color) := by
  sorry

/-- Theorem 3, unrestricted MinRS is coloring with a simultaneous completion test. -/
theorem colorAndComplete {α : Type} [DecidableEq α] (L : Finset α)
    (R : Finset (Triple α)) (hL : 2 ≤ L.card) (hR : ValidInput L R) (k : ℕ) :
    (∃ H : Family α, Hierarchy L H ∧ Displays H R ∧ H.card ≤ k+1) ↔
    ∃ color : PairDomain R → Fin k,
      ProperColoring (ClosePairs R) (PairConflict R) color ∧ Completion L color := by
  sorry

/-- The seven-leaf direct conflict graph has two colors, and MinRS requires four nodes. -/
theorem sevenLeafGap :
    Chromatic (ClosePairs SevenTriples) (PairConflict SevenTriples) = 2 ∧
    (∃ H : Family ℕ, Hierarchy (Finset.range 7) H ∧ Displays H SevenTriples ∧ H.card = 4) ∧
    ∀ H : Family ℕ, Hierarchy (Finset.range 7) H → Displays H SevenTriples → 4 ≤ H.card := by
  sorry

/-- The flat gap family has a k-color height-two bound and unrestricted optimum three. -/
theorem flatGap (k : ℕ) (hk : 2 ≤ k) :
    let L := Finset.range (3*k+1)
    let R := FlatGapTriples k
    Flat L R ∧ Chromatic (Blocks L R) (AnyConflict R) = k ∧
      (∃ H : Family ℕ, Hierarchy L H ∧ Displays H R ∧ H.card = 3) ∧
      ∀ H : Family ℕ, Hierarchy L H → Displays H R → 3 ≤ H.card := by
  sorry

end
end MinRSColoringChallenge
