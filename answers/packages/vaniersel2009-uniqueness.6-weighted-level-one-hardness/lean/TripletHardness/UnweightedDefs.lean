module

public import TripletHardness.Defs

@[expose] public section

-- BEGIN UNWEIGHTED DEFINITIONS
namespace TripletHardness.Unweighted

structure Arcs (n m : ℕ) where
  tail : Fin m → Fin n
  head : Fin m → Fin n

def NoLoops {n m : ℕ} (A : Arcs n m) : Prop := ∀ e, A.tail e ≠ A.head e

/-- Global anchors a,c; private b,z for each arc; source-variable leaves. -/
inductive Leaf (n m : ℕ)
  | a | c | var (v : Fin n) | b (e : Fin m) | z (e : Fin m)
  deriving DecidableEq, Fintype

def localLabel {n m : ℕ} (e : Fin m) : Taxon (Fin n) → Leaf n m
  | .a => .a
  | .b => .b e
  | .c => .c
  | .z => .z e
  | .var v => .var v

def localCode {n m : ℕ} (N : GallCode (Leaf n m)) (e : Fin m) : GallCode (Taxon (Fin n)) where
  height := N.height
  address x d := N.address (localLabel e x) d

def BlockGood {n m : ℕ} (A : Arcs n m) (N : GallCode (Leaf n m)) (e : Fin m) : Prop :=
  Scaffold (localCode N e) ∧ Good (localCode N e) (A.tail e) ∧
    Good (localCode N e) (A.head e)

noncomputable def blockScore {n m : ℕ} (A : Arcs n m)
    (N : GallCode (Leaf n m)) (e : Fin m) : ℚ :=
  anchorCount (localCode N e) + guardCount (localCode N e) (A.tail e) +
    guardCount (localCode N e) (A.head e) +
    bit (Displays (localCode N e) .z (.var (A.head e)) (.var (A.tail e)))

noncomputable def targetScore {n m : ℕ} (A : Arcs n m)
    (N : GallCode (Leaf n m)) : ℚ := ∑ e, blockScore A N e

noncomputable def sourceScore {n m : ℕ} (A : Arcs n m) (r : Fin n → ℕ) : ℚ :=
  ∑ e, bit (r (A.tail e) < r (A.head e))

noncomputable def sourceMaskScore {n m : ℕ} (A : Arcs n m) (P : OrderMask n) : ℚ :=
  ∑ e, bit (P (A.tail e) (A.head e) = true)

noncomputable def sourceOpt {n m : ℕ} (A : Arcs n m) : ℚ :=
  (orderMasks n).sup' (orderMasks_nonempty n) (sourceMaskScore A)

def rankAt {ι : Type} (N : GallCode ι) (d : Fin N.height) (v : ι) : ℕ :=
  match N.address v d with | none => 0 | some (_,i) => i

/-- The cherry is a two-element set, so its order is immaterial. -/
abbrev Triplet (n m : ℕ) := Finset (Leaf n m) × Leaf n m

def observation {n m : ℕ} (A : Arcs n m) (x : Fin m × Fin 9) : Triplet n m :=
  let e := x.1
  match x.2.val with
  | 0 => ({.a, .b e}, .z e)
  | 1 => ({.a, .z e}, .c)
  | 2 => ({.b e, .z e}, .a)
  | 3 => ({.c, .z e}, .b e)
  | 4 => ({.var (A.tail e), .b e}, .a)
  | 5 => ({.b e, .z e}, .var (A.tail e))
  | 6 => ({.var (A.head e), .b e}, .a)
  | 7 => ({.b e, .z e}, .var (A.head e))
  | _ => ({.z e, .var (A.head e)}, .var (A.tail e))

def inputTriplets {n m : ℕ} (A : Arcs n m) : Finset (Triplet n m) :=
  Finset.univ.image (observation A)

def ProperTriplet {n m : ℕ} (t : Triplet n m) : Prop :=
  t.1.card = 2 ∧ t.2 ∉ t.1

def TripletDisplayed {n m : ℕ} (N : GallCode (Leaf n m)) (t : Triplet n m) : Prop :=
  ∃ x y, t.1 = {x,y} ∧ Displays N x y t.2

/-- The ordinary unweighted score on an actual set of rooted triplets. -/
noncomputable def inputScore {n m : ℕ} (A : Arcs n m)
    (N : GallCode (Leaf n m)) : ℚ :=
  ∑ t ∈ inputTriplets A, bit (TripletDisplayed N t)

abbrev Contains {n m : ℕ} (t : Triplet n m) (x : Leaf n m) : Prop := x ∈ t.1 ∨ x = t.2

noncomputable def occurrences {n m : ℕ} (A : Arcs n m) (x : Leaf n m) : ℕ := by
  classical
  exact ∑ t ∈ inputTriplets A, if Contains t x then 1 else 0

def degree {n m : ℕ} (A : Arcs n m) (v : Fin n) : ℕ :=
  ∑ e, if A.tail e = v ∨ A.head e = v then 1 else 0

/-- One gall with ordered variables and private lower anchors; all z leaves
share the bottom subtree. Distinct second coordinates separate tied classes. -/
noncomputable def canonicalCode {n m : ℕ} (r : Fin n → ℕ) : GallCode (Leaf n m) where
  height := 2
  address x d :=
    if d.val = 0 then
      match x with
      | .a => some (false,0)
      | .c => some (true,0)
      | .var v => some (false,r v + 1)
      | .b e => some (false,Finset.univ.sup r + 2 + e.val)
      | .z _ => none
    else
      match x with
      | .var v => some (false,v.val + 1)
      | .z e => some (false,e.val + 1)
      | _ => some (false,0)

end TripletHardness.Unweighted
-- END UNWEIGHTED DEFINITIONS
