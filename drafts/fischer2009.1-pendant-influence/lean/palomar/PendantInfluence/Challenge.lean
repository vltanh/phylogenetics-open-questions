module
public import Mathlib

namespace PendantInfluenceChallenge

@[expose] public noncomputable section

structure Law where
  good : ℝ
  bad : ℝ
  tie : ℝ

structure Profile where
  d : ℝ
  c : ℝ

/-- Direct pushforward of the nine entries of the binary Fitch merge table.
In particular, two ambiguous child messages remain ambiguous. -/
def lawMerge (a b : Law) : Law :=
  ⟨a.good*b.good + a.good*b.tie + a.tie*b.good,
   a.bad*b.bad + a.bad*b.tie + a.tie*b.bad,
   a.good*b.bad + a.bad*b.good + a.tie*b.tie⟩

/-- A symmetric edge copies the state with retention x and otherwise redraws. -/
def lawStem (x : ℝ) (a : Law) : Law :=
  ⟨((1+x)*a.good + (1-x)*a.bad)/2,
   ((1+x)*a.bad + (1-x)*a.good)/2, a.tie⟩

def toLaw (p : Profile) : Law := ⟨(1-p.c+p.d)/2, (1-p.c-p.d)/2, p.c⟩
def stem (x : ℝ) (p : Profile) : Profile := ⟨x*p.d,p.c⟩
def merge (p q : Profile) : Profile :=
  ⟨((1+q.c)*p.d + (1+p.c)*q.d)/2,
   (1-p.c-q.c+3*p.c*q.c-p.d*q.d)/2⟩

def leafProfile : Profile := ⟨1,0⟩

inductive Tree where
  | leaf
  | fork (x : ℝ) (left : Tree) (y : ℝ) (right : Tree)

inductive Shape where
  | leaf
  | fork (left right : Shape)
  deriving DecidableEq

def erase : Tree → Shape
  | .leaf => .leaf
  | .fork _ l _ r => .fork (erase l) (erase r)

def law : Tree → Law
  | .leaf => ⟨1,0,0⟩
  | .fork x l y r => lawMerge (lawStem x (law l)) (lawStem y (law r))

def profile : Tree → Profile
  | .leaf => leafProfile
  | .fork x l y r => merge (stem x (profile l)) (stem y (profile r))

def accuracy (t : Tree) : ℝ := (law t).good + (law t).tie/2

def Valid : Tree → Prop
  | .leaf => True
  | .fork x l y r => 0 ≤ x ∧ x ≤ 1 ∧ 0 ≤ y ∧ y ≤ 1 ∧ Valid l ∧ Valid r

def Interior : Tree → Prop
  | .leaf => True
  | .fork x l y r => 0 < x ∧ x < 1 ∧ 0 < y ∧ y < 1 ∧ Interior l ∧ Interior r

def Proper (a : Law) : Prop :=
  0 ≤ a.good ∧ 0 ≤ a.bad ∧ 0 ≤ a.tie ∧ a.good+a.bad+a.tie=1

/-- True puts the distinguished child on the right. -/
def orient (o : Bool) (x : ℝ) (t : Tree) (y : ℝ) (s : Tree) : Tree :=
  if o then .fork y s x t else .fork x t y s

structure Frame where
  right : Bool
  along : ℝ
  across : ℝ
  sibling : Tree

def wrap (f : Frame) (t : Tree) : Tree := orient f.right f.along t f.across f.sibling

def plug : List Frame → Tree → Tree
  | [], t => t
  | f::fs,t => wrap f (plug fs t)

structure Linear where
  d : ℝ
  c : ℝ

/-- The root objective is 1/2 + this linear functional of its profile. -/
def rootLinear : Linear := ⟨1/2,0⟩
def dot (v : Linear) (p : Profile) : ℝ := v.d*p.d+v.c*p.c

def pull (f : Frame) (v : Linear) : Linear :=
  let s := stem f.across (profile f.sibling)
  ⟨f.along*(v.d*(1+s.c)-v.c*s.d)/2,
   (v.d*s.d+v.c*(3*s.c-1))/2⟩

def pullContext : List Frame → Linear → Linear
  | [],v => v
  | f::fs,v => pullContext fs (pull f v)

/-- Exact coefficient of the marked edge retention; it is independent of that retention. -/
def influence (ctx : List Frame) (child : Tree) (y : ℝ) (sibling : Tree) : ℝ :=
  let v := pullContext ctx rootLinear
  let s := stem y (profile sibling)
  (profile child).d*(v.d*(1+s.c)-v.c*s.d)/2

/-- A shape with a distinguished tip is specified by the side shapes on its root-to-tip path. -/
structure Side where
  right : Bool
  shape : Shape

def clone : Shape → Tree
  | .leaf => .leaf
  | .fork l r => .fork 1 (clone l) 1 (clone r)

def orientShape (s : Side) (t : Shape) : Shape :=
  if s.right then .fork s.shape t else .fork t s.shape

def markedShape : List Side → Shape
  | [] => .leaf
  | s::ss => orientShape s (markedShape ss)

/-- A stem is an edge together with the subtree it enters. The empty chain
retains the marked leaf edge; subsequent path edges have retention one. -/
def uniformChain : List Side → ℝ → ℝ × Tree
  | [],x => (x,.leaf)
  | s::ss,x =>
      let a := uniformChain ss x
      (1,orient s.right a.1 a.2 0 (clone s.shape))

def positiveTree (s : Side) (ss : List Side) (x : ℝ) : Tree :=
  (uniformChain (s::ss) x).2

/-- Every depth-at-least-two marked shape is rootSide::branchSide::lower. -/
def negativeTree (rootSide branchSide : Side) (lower : List Side) (x : ℝ) : Tree :=
  let a := uniformChain lower x
  let b := orient branchSide.right a.1 a.2 1 (clone branchSide.shape)
  orient rootSide.right 0 b 1 (clone rootSide.shape)

/-- Exact record of changing one pendant edge, at the specified root depth. -/
inductive TipChange (x y : ℝ) : ℕ → Tree → Tree → Prop where
  | hereLeft (b : ℝ) (s : Tree) :
      TipChange x y 1 (.fork x .leaf b s) (.fork y .leaf b s)
  | hereRight (b : ℝ) (s : Tree) :
      TipChange x y 1 (.fork b s x .leaf) (.fork b s y .leaf)
  | left {d : ℕ} {l l' : Tree} (a b : ℝ) (r : Tree)
      (h : TipChange x y d l l') :
      TipChange x y (d+1) (.fork a l b r) (.fork a l' b r)
  | right {d : ℕ} {r r' : Tree} (a b : ℝ) (l : Tree)
      (h : TipChange x y d r r') :
      TipChange x y (d+1) (.fork a l b r) (.fork a l b r')

def regularize (ε x : ℝ) : ℝ := ε+(1-2*ε)*x

def smooth (ε : ℝ) : Tree → Tree
  | .leaf => .leaf
  | .fork x l y r => .fork (regularize ε x) (smooth ε l)
      (regularize ε y) (smooth ε r)

def forks : Tree → ℕ
  | .leaf => 0
  | .fork _ l _ r => forks l+forks r+1

/-- One cached bottom-up profile and one top-down adjoint visit per vertex. -/
def passVisits : Tree → ℕ
  | .leaf => 1
  | .fork _ l _ r => passVisits l+passVisits r+1

/-- Explicit cache: each branch stores its already-computed subtree profile. -/
inductive Cached where
  | leaf
  | fork (value : Profile) (x : ℝ) (left : Cached) (y : ℝ) (right : Cached)

def cachedValue : Cached → Profile
  | .leaf => leafProfile
  | .fork p _ _ _ _ => p

def cacheTree : Tree → Cached
  | .leaf => .leaf
  | .fork x l y r =>
      let lc := cacheTree l
      let rc := cacheTree r
      .fork (merge (stem x (cachedValue lc)) (stem y (cachedValue rc))) x lc y rc

def advance (x : ℝ) (s : Profile) (v : Linear) : Linear :=
  ⟨x*(v.d*(1+s.c)-v.c*s.d)/2, (v.d*s.d+v.c*(3*s.c-1))/2⟩

def edgeSlope (p s : Profile) (v : Linear) : ℝ :=
  p.d*(v.d*(1+s.c)-v.c*s.d)/2

/-- Address-indexed mathematical specification of the cached top-down pass.
The implementation emits integer vertex IDs to avoid materializing long paths. -/
def collect : Cached → Linear → List (List Bool × ℝ)
  | .leaf,_ => []
  | .fork _ x l y r,v =>
      let p := cachedValue l
      let q := cachedValue r
      ([false],edgeSlope p (stem y q) v) ::
      ([true],edgeSlope q (stem x p) v) ::
      ((collect l (advance x (stem y q) v)).map (fun a => (false::a.1,a.2)) ++
       (collect r (advance y (stem x p) v)).map (fun a => (true::a.1,a.2)))

def edgeValue : Tree → List Bool → ℝ
  | .leaf,_ => 0
  | .fork x l y r,p =>
      match p with
      | [] => 0
      | false::ss => if ss=[] then x else edgeValue l ss
      | true::ss => if ss=[] then y else edgeValue r ss

def changeEdge : Tree → List Bool → ℝ → Tree
  | .leaf,_,_ => .leaf
  | t,[],_ => t
  | .fork x l y r,false::ss,z =>
      if ss=[] then .fork z l y r else .fork x (changeEdge l ss z) y r
  | .fork x l y r,true::ss,z =>
      if ss=[] then .fork x l z r else .fork x l y (changeEdge r ss z)

def allEdges : Tree → List (List Bool)
  | .leaf => []
  | .fork _ l _ r => [false] :: [true] ::
      (allEdges l).map (false :: ·) ++ (allEdges r).map (true :: ·)

def scanVisits : Cached → ℕ
  | .leaf => 1
  | .fork _ _ l _ r => scanVisits l+scanVisits r+1

end

public section
theorem literal_profile (t : Tree) : toLaw (profile t)=law t := by
  sorry

theorem accuracy_profile (t : Tree) : accuracy t=(1+(profile t).d)/2 := by
  sorry

theorem root_adjacent_change (o : Bool) (t : Tree) (y x x' : ℝ) :
    accuracy (orient o x' .leaf y t)-accuracy (orient o x .leaf y t)=
      (x'-x)*(1+(profile t).c)/4 := by
  sorry

theorem root_adjacent_strict (o : Bool) (t : Tree) (ht : Valid t)
    (y x x' : ℝ) (hxx : x<x') :
    accuracy (orient o x .leaf y t)<accuracy (orient o x' .leaf y t) := by
  sorry

theorem exact_influence (ctx : List Frame) (o : Bool) (child sibling : Tree)
    (y x x' : ℝ) :
    accuracy (plug ctx (orient o x' child y sibling))-
      accuracy (plug ctx (orient o x child y sibling))=
      (x'-x)*influence ctx child y sibling := by
  sorry

theorem sign_certificate (ctx : List Frame) (o : Bool) (child sibling : Tree)
    (y x x' : ℝ) (hxx : x<x') :
    (accuracy (plug ctx (orient o x' child y sibling)) <
      accuracy (plug ctx (orient o x child y sibling))) ↔
      influence ctx child y sibling < 0 := by
  sorry

theorem negative_shape (r b : Side) (ss : List Side) (x : ℝ) :
    erase (negativeTree r b ss x)=markedShape (r::b::ss) := by
  sorry

theorem negative_exact (r b : Side) (ss : List Side) (x y : ℝ) :
    accuracy (negativeTree r b ss y)-accuracy (negativeTree r b ss x)=
      -(y-x)/(2:ℝ)^(ss.length+3) := by
  sorry

theorem positive_exact (s : Side) (ss : List Side) (x y : ℝ) :
    accuracy (positiveTree s ss y)-accuracy (positiveTree s ss x)=
      (y-x)/(2:ℝ)^(ss.length+2) := by
  sorry

theorem negative_single_tip (r b : Side) (ss : List Side) (x y : ℝ) :
    TipChange x y (ss.length+2) (negativeTree r b ss x) (negativeTree r b ss y) := by
  sorry

theorem strict_interior_negative (r b : Side) (ss : List Side) :
    ∃ ε : ℝ, 0<ε ∧ ε<1/2 ∧
      Interior (smooth ε (negativeTree r b ss (1/4))) ∧
      Interior (smooth ε (negativeTree r b ss (3/4))) ∧
      regularize ε (1/4)<regularize ε (3/4) ∧
      TipChange (regularize ε (1/4)) (regularize ε (3/4)) (ss.length+2)
        (smooth ε (negativeTree r b ss (1/4))) (smooth ε (negativeTree r b ss (3/4))) ∧
      accuracy (smooth ε (negativeTree r b ss (3/4)))<
        accuracy (smooth ε (negativeTree r b ss (1/4))) := by
  sorry

theorem strict_interior_positive (s : Side) (ss : List Side) :
    ∃ ε : ℝ, 0<ε ∧ ε<1/2 ∧
      Interior (smooth ε (positiveTree s ss (1/4))) ∧
      Interior (smooth ε (positiveTree s ss (3/4))) ∧
      regularize ε (1/4)<regularize ε (3/4) ∧
      TipChange (regularize ε (1/4)) (regularize ε (3/4)) (ss.length+1)
        (smooth ε (positiveTree s ss (1/4))) (smooth ε (positiveTree s ss (3/4))) ∧
      accuracy (smooth ε (positiveTree s ss (1/4)))<
        accuracy (smooth ε (positiveTree s ss (3/4))) := by
  sorry

theorem linear_pass_bound (t : Tree) : 2*passVisits t=4*forks t+2 := by
  sorry

theorem root_adjacent_bounds (t : Tree) (ht : Valid t) :
    1/4 ≤ (1+(profile t).c)/4 ∧ (1+(profile t).c)/4 ≤ 1/2 := by
  sorry

theorem cached_scan_correct (t : Tree) (p : List Bool) (c z : ℝ)
    (h : (p,c) ∈ collect (cacheTree t) rootLinear) :
    accuracy (changeEdge t p z)-accuracy t=(z-edgeValue t p)*c := by
  sorry

theorem cached_scan_coverage (t : Tree) (v : Linear) :
    (collect (cacheTree t) v).map Prod.fst=allEdges t := by
  sorry

theorem cached_scan_size (t : Tree) (v : Linear) :
    (collect (cacheTree t) v).length=2*forks t := by
  sorry

theorem cached_linear_work (t : Tree) :
    passVisits t+scanVisits (cacheTree t)=4*forks t+2 := by
  sorry

end
end PendantInfluenceChallenge
