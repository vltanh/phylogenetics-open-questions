module

public import TraceCut.Defs
public import Mathlib.Logic.Relation
public import Mathlib.Data.Finset.Max
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section
namespace TraceCut

noncomputable section

open Finset

/-- Rows (a,h,x), (y,j,b), and the central row (c,d). -/
inductive Cell (n : ℕ) where
  | a (i : Fin n)
  | h (i : Fin n)
  | x (i : Fin n)
  | y (i : Fin n)
  | j (i : Fin n)
  | b (i : Fin n)
  | c
  | d
  deriving DecidableEq, Fintype

abbrev Ranks (n : ℕ) := Cell n → ℕ

def startCell {n : ℕ} : Cell n → Prop
  | .a _ => True
  | _ => False

def gridNext {n : ℕ} : Cell n → Cell n → Prop
  | .a i, .h k | .h i, .x k | .y i, .j k | .j i, .b k => i = k
  | .c, .d => True
  | _, _ => False

def gridAdj {n : ℕ} : Cell n → Cell n → Prop
  | .a _, .b _ | .b _, .a _ => True
  | .h _, .c | .c, .h _ | .y _, .c | .c, .y _ => True
  | .x _, .d | .d, .x _ | .j _, .d | .d, .j _ => True
  | _, _ => False

def gridRow {n : ℕ} : Cell n → Option (Bool × Fin n)
  | .a i | .h i | .x i => some (true,i)
  | .y i | .j i | .b i => some (false,i)
  | .c | .d => none

def gridPlace {n : ℕ} : Ranks n
  | .a _ | .y _ | .c => 0
  | .h _ | .j _ | .d => 1
  | .x _ | .b _ => 2

def GridCompatible (n : ℕ) : Prop :=
  ∀ u v x y : Cell n, gridAdj u v → gridAdj x y →
    gridRow u = gridRow x → gridRow v = gridRow y →
    (u = x ↔ v = y) ∧ (gridPlace u < gridPlace x ↔ gridPlace v < gridPlace y)

def GridOrdered {n : ℕ} (T : Ranks n) : Prop :=
  ∀ u v, gridNext u v → T u < T v

def gridCross {n : ℕ} (T : Ranks n) (i j : Fin n) : ℕ :=
  if T (.a i) = T (.b j) then 1 else 0

def gridL {n : ℕ} (T : Ranks n) (i : Fin n) : ℕ :=
  (if T (.h i) = T .c then 1 else 0) + (if T (.x i) = T .d then 1 else 0)

def gridR {n : ℕ} (T : Ranks n) (i : Fin n) : ℕ :=
  (if T (.y i) = T .c then 1 else 0) + (if T (.j i) = T .d then 1 else 0)

def gridCount {n : ℕ} (T : Ranks n) : ℕ := ∑ i, ∑ j, gridCross T i j

def gridStars {n : ℕ} (T : Ranks n) : ℕ := (∑ i, gridL T i) + ∑ i, gridR T i

def gridScore {n : ℕ} (p w : ℕ) (T : Ranks n) := p * gridCount T + w * gridStars T

def gridOpt (n p w : ℕ) := max (4*n*w) (n*(n*p + 2*w))

def gridSchedule (n : ℕ) : Ranks n
  | .a i => i.val
  | .h _ | .y _ | .c => n
  | .x _ | .j _ | .d => n+1
  | .b i => n+2+i.val

def gridAlternative (n : ℕ) : Ranks n
  | .y _ => 0
  | .j _ => 1
  | .a _ | .b _ => 2
  | .h _ | .c => 3
  | .x _ | .d => 4

def turnCell {n : ℕ} : Cell n → Cell n
  | .a i => .b i
  | .b i => .a i
  | .h i => .j i
  | .j i => .h i
  | .x i => .y i
  | .y i => .x i
  | .c => .d
  | .d => .c

/-- Exposed vertices and their connected components at rank t. -/
def GridFront {n : ℕ} (T : Ranks n) (t : ℕ) (u : Cell n) : Prop :=
  t ≤ T u ∧ ∀ v, gridNext v u → T v < t

def GridComp {n : ℕ} (T : Ranks n) (t : ℕ) (u v : Cell n) : Prop :=
  GridFront T t u ∧ GridFront T t v ∧ Relation.ReflTransGen
    (fun a b => GridFront T t a ∧ GridFront T t b ∧ gridAdj a b) u v

/-- At the head extend each component by its unprocessed neighbors.
At the tail the Boolean selects whether to include such neighbors. -/
def GridMember {n : ℕ} (ext : Bool) (T : Ranks n) (t : ℕ) (u v : Cell n) : Prop :=
  GridComp T t u v ∨ (ext = true ∧ t ≤ T v ∧ ∃ z, GridComp T t u z ∧ gridAdj z v)

def GridArc {n : ℕ} (ext : Bool) (T : Ranks n) (t : ℕ) (u v : Cell n) : Prop :=
  ∃ x y, GridMember ext T t u x ∧ GridMember true T t v y ∧ gridNext x y

def GridReach {n : ℕ} (ext : Bool) (T : Ranks n) (t : ℕ) :=
  Relation.ReflTransGen (fun u v => GridComp T t u v ∨ GridArc ext T t u v)

def GridSource {n : ℕ} (ext : Bool) (T : Ranks n) (t : ℕ) (u : Cell n) : Prop :=
  GridFront T t u ∧ ∀ v, GridReach ext T t v u → GridReach ext T t u v

/-- Even a policy that only checks source eligibility at the start of each
column and can ignore the cut weight must satisfy this condition. -/
def GridSourced {n : ℕ} (ext : Bool) (T : Ranks n) : Prop :=
  GridOrdered T ∧ ∀ u, GridSource ext T (T u) u

/-- Each column lies in one source component. It either has no live boundary
or is forced because its source supercomponent is a singleton. -/
def GridCertificate {n : ℕ} (ext : Bool) (T : Ranks n) : Prop :=
  GridSourced ext T ∧
  (∀ u v, T v = T u → GridComp T (T u) u v) ∧
  ∀ u, (∀ v, T u ≤ T v → gridAdj u v → T v = T u) ∨
    ∀ v, GridReach ext T (T u) v u → v = u

def Guard {n : ℕ} (v : Cell n) := ¬startCell v ∧ ¬startCell (turnCell v)

/-- Times count column emissions. At each time the policy can select either row
direction and either tail convention. Even separate source components may be
combined. This relaxation uses only necessary conditions on a schedule. -/
def GridFlexible {n : ℕ} (T : Ranks n) : Prop :=
  ∀ t : ℕ, ∃ ext : Bool,
    (∀ u, T u = t → GridSource ext T t u) ∨
    (∀ u, T u = t → GridSource ext (fun v => T (turnCell v)) t (turnCell u))

/-- On the three-row family the surviving good edges have indices in [l,r].
The other unprocessed endpoints can be isolated. -/
def held {n : ℕ} (l r : Fin n) : Vertex n → Prop
  | .left i => l ≤ i
  | .right i => i ≤ r
  | _ => True

def backColumn {n : ℕ} (i : Fin n) : FrontChoice → Finset (Vertex n)
  | .left => {.right i}
  | .right => {.anchorLeft}
  | .bridge => {.bridge}
  | .rightBridge => {.anchorLeft, .bridge}

def TakesFirst {n : ℕ} (A : Alignment n) (l r : Fin n) (c : FrontChoice) : Prop :=
  ∀ v, v ∈ frontColumn l c ↔
    held l r v ∧ ∀ u, held l r u → rank A v ≤ rank A u

def TakesLast {n : ℕ} (A : Alignment n) (l r : Fin n) (c : FrontChoice) : Prop :=
  ∀ v, v ∈ backColumn r c ↔
    held l r v ∧ ∀ u, held l r u → rank A u ≤ rank A v

/-- Select an end, certify its actual rank column, and continue on the residual
interval when the chosen column is a singleton of type left. -/
inductive CutWalk {n : ℕ} (p : Fin n → ℕ) (a b : ℕ) (A : Alignment n) :
    Fin n → Fin n → Prop where
  | first {l r c} (step : TakesFirst A l r c) (best : MinimumColumn p a b l c)
      (more : c = .left → ∀ i : Fin n, i.val = l.val+1 → i ≤ r → CutWalk p a b A i r) :
      CutWalk p a b A l r
  | last {l r c} (step : TakesLast A l r c)
      (best : MinimumColumn (fun i => p i.rev) b a r.rev c)
      (more : c = .left → ∀ j : Fin n, j.val+1 = r.val → l ≤ j → CutWalk p a b A l j) :
      CutWalk p a b A l r

def CutWindows {n : ℕ} (p : Fin n → ℕ) (a b : ℕ) (A : Alignment n) : Prop :=
  ∀ l r : Fin n, l.val = 0 → r.val+1 = n → CutWalk p a b A l r

/-- One unit per indexed edge and B+1 on each anchor. Above a residual length
of H, either end is allowed but the immediate loss must be at most B. -/
inductive HorizonWalk {n : ℕ} (H B : ℕ) (A : Alignment n) : Fin n → Fin n → Prop where
  | stop {l r} (short : r.val + 1 ≤ l.val + H) : HorizonWalk H B A l r
  | first {l r c} (step : TakesFirst A l r c)
      (cost : frontCut (fun _ => 1) (B+1) (B+1) l c ≤ B)
      (more : c = .left → ∀ i : Fin n, i.val = l.val+1 → i ≤ r → HorizonWalk H B A i r) :
      HorizonWalk H B A l r
  | last {l r c} (step : TakesLast A l r c)
      (cost : frontCut (fun _ => 1) (B+1) (B+1) r.rev c ≤ B)
      (more : c = .left → ∀ j : Fin n, j.val+1 = r.val → l ≤ j → HorizonWalk H B A l j) :
      HorizonWalk H B A l r

def HorizonPolicy {n : ℕ} (H B : ℕ) (A : Alignment n) : Prop :=
  ∀ l r : Fin n, l.val = 0 → r.val+1 = n → HorizonWalk H B A l r

def InWindow {n : ℕ} (A : Alignment n) (l r : Fin n) : Prop :=
  ∀ i, A.leftRank i = A.rightRank i → l ≤ i ∧ i ≤ r

end

end TraceCut
