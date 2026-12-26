import Mathlib

-- BEGIN SHARED DEFINITIONS
namespace AnchorMechanism
open scoped BigOperators

structure Anchor where
  x₀ : ℤ
  x₁ : ℤ
  y₀ : ℤ
  y₁ : ℤ
  reverse : Bool

def Anchor.Valid (a : Anchor) : Prop :=
  0 ≤ a.x₀ ∧ a.x₀ < a.x₁ ∧ 0 ≤ a.y₀ ∧ a.x₁-a.x₀ = a.y₁-a.y₀

inductive Kind where
  | collinear | inversion | leftMovesRight | rightMovesLeft | leftInverted | rightInverted
  deriving DecidableEq

def Kind.layout : Kind → List (ℕ × Bool)
  | .collinear => [(0,false)]
  | .inversion => [(0,false),(1,true),(2,false)]
  | .leftMovesRight | .rightMovesLeft => [(0,false),(2,false),(1,false),(3,false)]
  | .leftInverted => [(0,false),(2,false),(1,true),(3,false)]
  | .rightInverted => [(0,false),(2,true),(1,false),(3,false)]

structure Template where
  size : ℤ
  kind : Kind
  cuts : List ℤ

def Template.Valid (T : Template) : Prop :=
  0 ≤ T.size ∧ T.cuts.length+1 = T.kind.layout.length ∧
  T.cuts.Pairwise (· < ·) ∧ ∀ x ∈ T.cuts, 0 ≤ x ∧ x ≤ T.size

structure Piece where
  a : ℤ
  b : ℤ
  dst : ℤ
  reverse : Bool

def Template.pieces (T : Template) : List Piece :=
  let breaks := 0 :: T.cuts ++ [T.size]
  let result := T.kind.layout.foldl
    (fun (state : ℤ × List Piece) (entry : ℕ × Bool) =>
      let low := breaks[entry.1]?.getD 0
      let high := breaks[entry.1+1]?.getD 0
      (state.1 + high - low, state.2 ++ [⟨low,high,state.1,entry.2⟩])) (0,[])
  result.2

def image (T : Template) (a : Anchor) : Option (ℤ × ℤ) :=
  ((T.pieces).find? (fun p => decide
    (p.a ≤ a.x₀ ∧ a.x₁ ≤ p.b ∧ p.reverse = a.reverse))).map (fun p =>
      if p.reverse then (p.dst+p.b-a.x₁, p.dst+p.b-a.x₀)
      else (p.dst+a.x₀-p.a, p.dst+a.x₁-p.a))

def eligible (T : Template) (a : Anchor) : Prop := (image T a).isSome

def before (T : Template) (a b : Anchor) : Prop :=
  ∃ sa sb, image T a = some sa ∧ image T b = some sb ∧
    sa.2 ≤ sb.1 ∧ a.y₁ ≤ b.y₀

def compatible (T : Template) (a b : Anchor) : Prop :=
  before T a b ∨ before T b a

noncomputable def chains {A : ℕ} (T : Template) (anchors : Fin A → Anchor) :
    Finset (Finset (Fin A)) := by
  classical
  exact Finset.univ.powerset.filter (fun C =>
    (∀ i ∈ C, eligible T (anchors i)) ∧
      ∀ i ∈ C, ∀ j ∈ C, i ≠ j → compatible T (anchors i) (anchors j))

noncomputable def endChains {A : ℕ} (T : Template) (anchors : Fin A → Anchor)
    (i : Fin A) : Finset (Finset (Fin A)) := by
  classical
  exact (chains T anchors).filter (fun C => i ∈ C ∧ ∀ j ∈ C, j ≠ i → before T (anchors j) (anchors i))

noncomputable def predecessors {A : ℕ} (T : Template) (anchors : Fin A → Anchor)
    (i : Fin A) : Finset (Fin A) := by
  classical
  exact Finset.univ.filter (fun j => before T (anchors j) (anchors i))

noncomputable def optimum {A : ℕ} (cost : Fin A → ℚ) (C : Finset (Finset (Fin A))) :
    WithBot ℚ := C.sup (fun chain => (((∑ i ∈ chain, cost i) : ℚ) : WithBot ℚ))

noncomputable def mass {A : ℕ} (f : Fin A → ℚ) (C : Finset (Finset (Fin A))) : ℚ :=
  ∑ chain ∈ C, ∏ i ∈ chain, f i

def SameCells {A : ℕ} (T U : Template) (anchors : Fin A → Anchor) : Prop :=
  T.kind = U.kind ∧ T.size = U.size ∧ T.cuts.length = U.cuts.length ∧
    ∀ j < T.cuts.length, ∀ i,
      let a := anchors i
      let t := T.cuts[j]?.getD 0
      let u := U.cuts[j]?.getD 0
      compare t a.x₀ = compare u a.x₀ ∧ compare t a.x₁ = compare u a.x₁

def SameSinglesPairs {A : ℕ} (T U : Template) (anchors : Fin A → Anchor) : Prop :=
  (∀ i, eligible T (anchors i) ↔ eligible U (anchors i)) ∧
  ∀ i j, i ≠ j → (compatible T (anchors i) (anchors j) ↔ compatible U (anchors i) (anchors j))

def RigidFit {A : ℕ} (T : Template) (anchors : Fin A → Anchor) : Prop :=
  T.Valid ∧ ∀ i, image T (anchors i) = some ((anchors i).y₀, (anchors i).y₁)

def RigidInput {A : ℕ} (N : ℤ) (anchors : Fin A → Anchor) : Prop :=
  ∀ i, (anchors i).Valid ∧ (anchors i).x₁ ≤ N ∧ (anchors i).y₁ ≤ N

def InversionData {A : ℕ} (anchors : Fin A → Anchor) (s L R P Q N : ℤ) : Prop :=
  IsLeast {x | ∃ i, (anchors i).reverse = true ∧ x = (anchors i).x₀} L ∧
  IsGreatest {x | ∃ i, (anchors i).reverse = true ∧ x = (anchors i).x₁} R ∧
  IsGreatest {x | x = 0 ∨ ∃ i, (anchors i).reverse = false ∧
    (anchors i).x₁ ≤ L ∧ x = (anchors i).x₁} P ∧
  IsLeast {x | x = N ∨ ∃ i, (anchors i).reverse = false ∧
    R ≤ (anchors i).x₀ ∧ x = (anchors i).x₀} Q ∧
  ∀ i, let a := anchors i
    if a.reverse then a.x₀+a.y₁ = s
    else a.x₀ = a.y₀ ∧ a.x₁ = a.y₁ ∧ (a.x₁ ≤ L ∨ R ≤ a.x₀)

def SwapData {A : ℕ} (anchors : Fin A → Anchor) (alpha beta : ℤ) : Prop :=
  0 < alpha ∧ 0 < beta ∧
  (∀ i, let x := anchors i
    x.reverse = false ∧
      (x.y₀-x.x₀ = beta ∨ x.y₀-x.x₀ = -alpha ∨ x.y₀ = x.x₀)) ∧
  (∃ i, (anchors i).y₀ - (anchors i).x₀ = beta) ∧
  ∃ i, (anchors i).y₀ - (anchors i).x₀ = -alpha

end AnchorMechanism
-- END SHARED DEFINITIONS
