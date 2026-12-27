import Mathlib

universe u v w z

/-! Compatible edge connectivity targets. -/

-- BEGIN SHARED DEFINITIONS
/-! Local cells record vertex states and the colours on incident edges. -/


namespace CompatibleEdgesChallenge

mutual
  inductive Tree (L : Type u) : Type u where
    | node (label : L) (children : Forest L) : Tree L
  inductive Forest (L : Type u) : Type u where
    | nil : Forest L
    | cons (first : Tree L) (rest : Forest L) : Forest L
end

mutual
  def TConfig {L : Type u} (A : Type v) : Tree L → Type v
    | .node _ f => A × FConfig A f
  def FConfig {L : Type u} (A : Type v) : Forest L → Type v
    | .nil => PUnit
    | .cons t f => TConfig A t × FConfig A f
end

mutual
  def tNodes {L : Type u} : Tree L → ℕ
    | .node _ f => 1 + fNodes f
  def fNodes {L : Type u} : Forest L → ℕ
    | .nil => 0
    | .cons t f => tNodes t + fNodes f
end

def root {L : Type u} {A : Type v} : {t : Tree L} → TConfig A t → A
  | .node _ _, x => x.1

def colors {L : Type u} {A : Type v} {C : Type w} (cin : A → C) :
    (f : Forest L) → FConfig A f → List C
  | .nil, _ => []
  | .cons _ f, x => cin (root x.1) :: colors cin f x.2

mutual
  def ValidT {L : Type u} {A : Type v} {C : Type w}
      (cin : A → C) (cout : A → List C) (allowed : L → A → Prop) :
      (t : Tree L) → TConfig A t → Prop
    | .node l f, x => allowed l x.1 ∧ ValidF cin cout allowed f x.2 ∧
        colors cin f x.2 = cout x.1
  def ValidF {L : Type u} {A : Type v} {C : Type w}
      (cin : A → C) (cout : A → List C) (allowed : L → A → Prop) :
      (f : Forest L) → FConfig A f → Prop
    | .nil, _ => True
    | .cons t f, x => ValidT cin cout allowed t x.1 ∧ ValidF cin cout allowed f x.2
end

/-- Equality of two finite multisets, expressed by a bijection of their row indices.
The same cell may appear repeatedly; this does not require distinct rows. -/
def SameRows {I : Type z} {A : Type v} (a b : I → A) : Prop :=
  ∃ σ : Equiv.Perm I, ∀ i, a (σ i) = b i

mutual
  def MarginsT {L : Type u} {A : Type v} {I : Type z} :
      (t : Tree L) → (I → TConfig A t) → (I → TConfig A t) → Prop
    | .node _ f, a, b => SameRows (fun i => (a i).1) (fun i => (b i).1) ∧
        MarginsF f (fun i => (a i).2) (fun i => (b i).2)
  def MarginsF {L : Type u} {A : Type v} {I : Type z} :
      (f : Forest L) → (I → FConfig A f) → (I → FConfig A f) → Prop
    | .nil, _, _ => True
    | .cons t f, a, b => MarginsT t (fun i => (a i).1) (fun i => (b i).1) ∧
        MarginsF f (fun i => (a i).2) (fun i => (b i).2)
end

section Reachability

variable {L : Type u} {A : Type v} {C : Type w} {I : Type z}
variable [DecidableEq I] (cin : A → C)

/- A move exchanges two complete subtrees with the same incoming colour.
The integer is the number of two-row exchanges. The top of a `TReach`
is a genuine subtree boundary; free whole-table reordering is handled
separately by `EdgeCertificate`. -/
mutual
  inductive TReach {L : Type u} {A : Type v} {C : Type w} {I : Type z}
      [DecidableEq I] (cin : A → C) : (t : Tree L) → (I → TConfig A t) →
      (I → TConfig A t) → ℕ → Prop where
    | refl {t} (a) : TReach cin t a a 0
    | swap {t} (a) (i j : I) (h : cin (root (a i)) = cin (root (a j))) :
        TReach cin t a (fun k => a (Equiv.swap i j k)) 1
    | descend {l : L} {f : Forest L} (c : I → A)
        {a b : I → FConfig A f} {k : ℕ} (h : FReach cin f a b k) :
        TReach cin (.node l f) (fun i => (c i, a i)) (fun i => (c i, b i)) k
    | trans {t} {a b c} {k m : ℕ} (h₁ : TReach cin t a b k)
        (h₂ : TReach cin t b c m) : TReach cin t a c (k + m)
  inductive FReach {L : Type u} {A : Type v} {C : Type w} {I : Type z}
      [DecidableEq I] (cin : A → C) : (f : Forest L) → (I → FConfig A f) →
      (I → FConfig A f) → ℕ → Prop where
    | nil (a b : I → FConfig A (.nil : Forest L)) : FReach cin .nil a b 0
    | cons {t : Tree L} {f : Forest L}
        {a b : I → TConfig A t} {c d : I → FConfig A f} {k m : ℕ}
        (h₁ : TReach cin t a b k) (h₂ : FReach cin f c d m) :
        FReach cin (.cons t f) (fun i => (a i, c i)) (fun i => (b i, d i)) (k + m)
end

/-- A free initial row reordering, followed only by exchanges below the root.
All remaining moves are precisely exchanges across interior edges. -/
def EdgeCertificate : (t : Tree L) → (I → TConfig A t) →
    (I → TConfig A t) → ℕ → Prop
  | .node _ f, a, b, k => ∃ σ : Equiv.Perm I,
      (∀ i, (a (σ i)).1 = (b i).1) ∧
      FReach cin f (fun i => (a (σ i)).2) (fun i => (b i).2) k

end Reachability

/-- A local group-flow table has an incoming sum, its child-edge sums,
and the labels of the pendant taxa attached directly to this vertex. -/
@[ext] structure FlowCell (G : Type v) where
  incoming : G
  outgoing : List G
  leaves : List G

def flowAllowed {G : Type v} [AddCommMonoid G] (p : ℕ) (c : FlowCell G) : Prop :=
  c.leaves.length = p ∧ c.incoming = c.leaves.sum + c.outgoing.sum

abbrev FlowValid {G : Type v} [AddCommMonoid G] (t : Tree ℕ)
    (x : TConfig (FlowCell G) t) : Prop :=
  ValidT FlowCell.incoming FlowCell.outgoing flowAllowed t x

mutual
  def leafDataT {G : Type v} : (t : Tree ℕ) → TConfig (FlowCell G) t → TConfig (List G) t
    | .node _ f, x => (x.1.leaves, leafDataF f x.2)
  def leafDataF {G : Type v} : (f : Forest ℕ) → FConfig (FlowCell G) f → FConfig (List G) f
    | .nil, _ => PUnit.unit
    | .cons t f, x => (leafDataT t x.1, leafDataF f x.2)
end

mutual
  def CompleteT {G : Type v} [AddCommMonoid G] :
      (t : Tree ℕ) → TConfig (List G) t → TConfig (FlowCell G) t
    | .node _ f, x =>
        let y := CompleteF f x.2
        let b := colors FlowCell.incoming f y
        (⟨x.1.sum + b.sum, b, x.1⟩, y)
  def CompleteF {G : Type v} [AddCommMonoid G] :
      (f : Forest ℕ) → FConfig (List G) f → FConfig (FlowCell G) f
    | .nil, _ => PUnit.unit
    | .cons t f, x => (CompleteT t x.1, CompleteF f x.2)
end

mutual
  def LeafSizesT {G : Type v} : (t : Tree ℕ) → TConfig (List G) t → Prop
    | .node p f, x => x.1.length = p ∧ LeafSizesF f x.2
  def LeafSizesF {G : Type v} : (f : Forest ℕ) → FConfig (List G) f → Prop
    | .nil, _ => True
    | .cons t f, x => LeafSizesT t x.1 ∧ LeafSizesF f x.2
end

mutual
  def leafSumT {G : Type v} [AddCommMonoid G] : (t : Tree ℕ) → TConfig (List G) t → G
    | .node _ f, x => x.1.sum + leafSumF f x.2
  def leafSumF {G : Type v} [AddCommMonoid G] : (f : Forest ℕ) → FConfig (List G) f → G
    | .nil, _ => 0
    | .cons t f, x => leafSumT t x.1 + leafSumF f x.2
end

end CompatibleEdgesChallenge
-- END SHARED DEFINITIONS

namespace CompatibleEdgesChallenge

section PalomarRowEquivalence
variable {I : Type z} {A : Type v} {a b c : I → A}

theorem sameRows_iff_counts [Fintype I] [DecidableEq A] :
    SameRows a b ↔ ∀ x : A,
      Fintype.card {i : I // a i = x} = Fintype.card {i : I // b i = x} := by
  sorry

end PalomarRowEquivalence

section PalomarColoredPermutations
variable {I : Type z} {C : Type w} [DecidableEq I]

def swapProduct (l : List (I × I)) : Equiv.Perm I :=
  (l.map (fun p => Equiv.swap p.1 p.2)).prod

theorem colored_factorization_card [Fintype I] (c : I → C) (σ : Equiv.Perm I)
    (hc : ∀ i, c (σ i) = c i) :
    ∃ l : List (I × I), swapProduct l = σ ∧
      (∀ p ∈ l, p.1 ≠ p.2 ∧ c p.1 = c p.2) ∧
      l.length ≤ Fintype.card I - 1 := by
  sorry

end PalomarColoredPermutations

section PalomarConnectivity
variable {L : Type u} {A : Type v} {C : Type w} {I : Type z}
variable [Fintype I] [DecidableEq I]
variable (cin : A → C) (cout : A → List C) (allowed : L → A → Prop)

theorem tree_margin_iff_certificate (t : Tree L) (a b : I → TConfig A t)
    (ha : ∀ i, ValidT cin cout allowed t (a i))
    (hb : ∀ i, ValidT cin cout allowed t (b i)) :
    MarginsT t a b ↔ ∃ k ≤ (tNodes t - 1) * (Fintype.card I - 1),
      EdgeCertificate cin t a b k := by
  sorry

end PalomarConnectivity

section PalomarFlows
variable {G : Type v} [AddCommMonoid G]

theorem flow_leaf_correspondence (t : Tree ℕ) :
    (∀ x : TConfig (List G) t, LeafSizesT t x →
      FlowValid t (CompleteT t x) ∧ leafDataT t (CompleteT t x) = x) ∧
    (∀ y : TConfig (FlowCell G) t, FlowValid t y →
      LeafSizesT t (leafDataT t y) ∧ CompleteT t (leafDataT t y) = y) := by
  sorry

theorem flow_root_sum (t : Tree ℕ) (x : TConfig (FlowCell G) t) (h : FlowValid t x) :
    (root x).incoming = leafSumT t (leafDataT t x) := by
  sorry

theorem zero_root_iff_total (t : Tree ℕ) (x : TConfig (FlowCell G) t) (h : FlowValid t x) :
    (root x).incoming = 0 ↔ leafSumT t (leafDataT t x) = 0 := by
  sorry

theorem flow_fiber_certificate {I : Type z} [Fintype I] [DecidableEq I]
    (t : Tree ℕ) (a b : I → TConfig (FlowCell G) t)
    (ha : ∀ i, FlowValid t (a i)) (hb : ∀ i, FlowValid t (b i))
    (_hza : ∀ i, (root (a i)).incoming = 0)
    (_hzb : ∀ i, (root (b i)).incoming = 0) :
    MarginsT t a b ↔ ∃ k ≤ (tNodes t - 1) * (Fintype.card I - 1),
      EdgeCertificate FlowCell.incoming t a b k := by
  sorry

end PalomarFlows

section PalomarSoundness

theorem exchange_sound {L : Type u} {A : Type v} {C : Type w} {I : Type z}
    [DecidableEq I] (cin : A → C) (cout : A → List C) (allowed : L → A → Prop)
    {t : Tree L} {a b : I → TConfig A t} {k : ℕ}
    (h : TReach cin t a b k) (ha : ∀ i, ValidT cin cout allowed t (a i)) :
    MarginsT t a b ∧ (∀ i, cin (root (a i)) = cin (root (b i))) ∧
      ∀ i, ValidT cin cout allowed t (b i) := by
  sorry

end PalomarSoundness

end CompatibleEdgesChallenge
