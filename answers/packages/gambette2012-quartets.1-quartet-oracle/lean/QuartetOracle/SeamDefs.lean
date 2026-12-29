module

public import QuartetOracle.Defs

@[expose] public section

namespace QuartetOracle

/-- Join indexed ports with crossing edges. Port indices may share a vertex. -/
def seam {I V W : Type} (E : Graph V) (F : Graph W) (p : I → V) (q : I → W) :
    Graph (Sum V W)
  | .inl x, .inl y => E x y
  | .inr x, .inr y => F x y
  | .inl x, .inr y => ∃ i, x = p i ∧ y = q i
  | .inr x, .inl y => ∃ i, x = q i ∧ y = p i

def shortcuts {I V : Type} (E : Graph V) (p : I → V) : Graph V :=
  fun x y => E x y ∨ ∃ i j, x = p i ∧ y = p j

def hub {I V : Type} (E : Graph V) (p : I → V) :=
  seam E (fun _ _ : Unit => False) p (fun _ => ())

def doubled {V : Type} (E : Graph V) (p : Bool → V) :=
  seam E (fun x y : Bool => x ≠ y) p id

structure Segment where
  V : Type
  E : Graph V
  l : Bool → V
  r : Bool → V

def Segment.join (A B : Segment) : Segment :=
  ⟨Sum A.V B.V, seam A.E B.E A.r B.l, Sum.inl ∘ A.l, Sum.inr ∘ B.r⟩

def Segment.link (A : Segment) (x y : Bool) :=
  Quartet A.E (A.l x) (A.r y) (A.l (!x)) (A.r (!y))

abbrev Transfer := Bool → Bool → Prop

def product (A B : Transfer) : Transfer :=
  fun x y => ∃ i, A x i ∧ B i y

structure Counts where
  blocked : ℕ
  free : ℕ
  swaps : ℕ

def Counts.plus (A B : Counts) : Counts :=
  ⟨A.blocked + B.blocked, A.free + B.free, A.swaps + B.swaps⟩

def Counts.diff (A B : Counts) : Counts :=
  ⟨A.blocked - B.blocked, A.free - B.free, A.swaps - B.swaps⟩

def Counts.allowed (A : Counts) (x y : Bool) :=
  A.blocked = 0 ∧ (0 < A.free ∨ (x = y ↔ A.swaps % 2 = 0))

noncomputable def counts (A : Segment) : Counts := by
  classical
  exact if A.link false false then
    if A.link false true then ⟨0,1,0⟩ else ⟨0,0,0⟩
  else if A.link false true then ⟨0,0,1⟩ else ⟨1,0,0⟩

noncomputable def totals : List Segment → Counts
  | [] => ⟨0,0,0⟩
  | A :: L => (counts A).plus (totals L)

end QuartetOracle
