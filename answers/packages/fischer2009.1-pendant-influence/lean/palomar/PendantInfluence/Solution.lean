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
@[expose] public noncomputable section

private theorem law_ext {a b : Law} (h₁ : a.good=b.good) (h₂ : a.bad=b.bad)
    (h₃ : a.tie=b.tie) : a=b := by
  cases a; cases b; simp_all

private theorem profile_ext {a b : Profile} (h₁ : a.d=b.d) (h₂ : a.c=b.c) : a=b := by
  cases a; cases b; simp_all

theorem toLaw_stem (x : ℝ) (p : Profile) : toLaw (stem x p)=lawStem x (toLaw p) := by
  apply law_ext <;> dsimp [toLaw,stem,lawStem] <;> ring

theorem toLaw_merge (p q : Profile) : toLaw (merge p q)=lawMerge (toLaw p) (toLaw q) := by
  apply law_ext <;> dsimp [toLaw,merge,lawMerge] <;> ring

-- TARGET literal_profile
/-- The two-coordinate recursion is exactly the literal three-outcome Fitch law. -/
theorem literal_profile (t : Tree) : toLaw (profile t)=law t := by
  induction t with
  | leaf => apply law_ext <;> norm_num [profile,leafProfile,toLaw,law]
  | fork x l y r hl hr =>
      simp only [profile,law,toLaw_merge,toLaw_stem,hl,hr]
-- END TARGET

-- TARGET accuracy_profile
theorem accuracy_profile (t : Tree) : accuracy t=(1+(profile t).d)/2 := by
  unfold accuracy
  rw [← literal_profile]
  dsimp [toLaw]
  ring
-- END TARGET

theorem proper_stem {p : Law} (h : Proper p) {x : ℝ} (hx : 0 ≤ x ∧ x ≤ 1) :
    Proper (lawStem x p) := by
  rcases h with ⟨hg,hb,ht,hn⟩
  rcases hx with ⟨hx₀,hx₁⟩
  have hp : 0 ≤ 1+x := by linarith
  have hm : 0 ≤ 1-x := by linarith
  refine ⟨?_,?_,ht,?_⟩
  · dsimp [lawStem]; positivity
  · dsimp [lawStem]; positivity
  · dsimp [lawStem]
    calc
      _ = p.good+p.bad+p.tie := by ring
      _ = 1 := hn

theorem proper_merge {p q : Law} (hp : Proper p) (hq : Proper q) : Proper (lawMerge p q) := by
  rcases hp with ⟨pg,pb,pt,pn⟩
  rcases hq with ⟨qg,qb,qt,qn⟩
  refine ⟨?_,?_,?_,?_⟩
  · dsimp [lawMerge]; positivity
  · dsimp [lawMerge]; positivity
  · dsimp [lawMerge]; positivity
  · dsimp [lawMerge]
    calc
      _ = (p.good+p.bad+p.tie)*(q.good+q.bad+q.tie) := by ring
      _ = 1 := by rw [pn,qn]; norm_num

theorem law_proper (t : Tree) (h : Valid t) : Proper (law t) := by
  induction t with
  | leaf => norm_num [law,Proper]
  | fork x l y r hl hr =>
      rcases h with ⟨hx₀,hx₁,hy₀,hy₁,hlv,hrv⟩
      exact proper_merge (proper_stem (hl hlv) ⟨hx₀,hx₁⟩)
        (proper_stem (hr hrv) ⟨hy₀,hy₁⟩)

theorem ambiguity_nonnegative (t : Tree) (h : Valid t) : 0 ≤ (profile t).c := by
  have hp := (law_proper t h).2.2.1
  rw [← literal_profile t] at hp
  exact hp

theorem merge_comm (p q : Profile) : merge p q=merge q p := by
  apply profile_ext <;> dsimp [merge] <;> ring

theorem profile_orient (o : Bool) (x : ℝ) (t : Tree) (y : ℝ) (s : Tree) :
    profile (orient o x t y s)=merge (stem x (profile t)) (stem y (profile s)) := by
  cases o <;> simp [orient,profile,merge_comm]

-- TARGET root_adjacent_change
/-- Root-adjacent leaves have a strictly positive fidelity effect, even when
other edges lie on the closed parameter boundary. -/
theorem root_adjacent_change (o : Bool) (t : Tree) (y x x' : ℝ) :
    accuracy (orient o x' .leaf y t)-accuracy (orient o x .leaf y t)=
      (x'-x)*(1+(profile t).c)/4 := by
  simp only [accuracy_profile,profile_orient,profile,leafProfile]
  dsimp [merge,stem]
  ring
-- END TARGET

-- TARGET root_adjacent_strict
theorem root_adjacent_strict (o : Bool) (t : Tree) (ht : Valid t)
    (y x x' : ℝ) (hxx : x<x') :
    accuracy (orient o x .leaf y t)<accuracy (orient o x' .leaf y t) := by
  have hc := ambiguity_nonnegative t ht
  have hid := root_adjacent_change o t y x x'
  have hxpos : 0 < x'-x := sub_pos.mpr hxx
  have hh : 0 < (x'-x)*(1+(profile t).c)/4 := by positivity
  linarith
-- END TARGET

/-- Pulling a linear objective through one fork is an exact finite-difference identity. -/
theorem pull_exact (f : Frame) (v : Linear) (t t' : Tree) :
    dot v (profile (wrap f t'))-dot v (profile (wrap f t))=
      dot (pull f v) (profile t')-dot (pull f v) (profile t) := by
  simp only [wrap,profile_orient]
  dsimp [dot,pull,merge,stem]
  ring

theorem context_exact (ctx : List Frame) (v : Linear) (t t' : Tree) :
    dot v (profile (plug ctx t'))-dot v (profile (plug ctx t))=
      dot (pullContext ctx v) (profile t')-dot (pullContext ctx v) (profile t) := by
  induction ctx generalizing v with
  | nil => rfl
  | cons f fs ih =>
      simp only [plug,pullContext]
      rw [pull_exact,ih]

-- TARGET exact_influence
/-- An arbitrary actual edge, with any subtree below it and any context above it,
has this affine dependence. No monotonicity or sign hypothesis is assumed. -/
theorem exact_influence (ctx : List Frame) (o : Bool) (child sibling : Tree)
    (y x x' : ℝ) :
    accuracy (plug ctx (orient o x' child y sibling))-
      accuracy (plug ctx (orient o x child y sibling))=
      (x'-x)*influence ctx child y sibling := by
  have h := context_exact ctx rootLinear
    (orient o x child y sibling) (orient o x' child y sibling)
  simp only [accuracy_profile]
  calc
    _ = dot rootLinear (profile (plug ctx (orient o x' child y sibling)))-
        dot rootLinear (profile (plug ctx (orient o x child y sibling))) := by
          dsimp [dot,rootLinear]; ring
    _ = dot (pullContext ctx rootLinear) (profile (orient o x' child y sibling))-
        dot (pullContext ctx rootLinear) (profile (orient o x child y sibling)) := h
    _ = _ := by
      simp only [profile_orient]
      dsimp [dot,influence,merge,stem]
      ring
-- END TARGET

-- TARGET sign_certificate
theorem sign_certificate (ctx : List Frame) (o : Bool) (child sibling : Tree)
    (y x x' : ℝ) (hxx : x<x') :
    (accuracy (plug ctx (orient o x' child y sibling)) <
      accuracy (plug ctx (orient o x child y sibling))) ↔
      influence ctx child y sibling < 0 := by
  have h := exact_influence ctx o child sibling y x x'
  have hp : 0 < x'-x := sub_pos.mpr hxx
  constructor
  · intro hh
    have hm : (x'-x)*influence ctx child y sibling < 0 := by linarith
    by_contra hh
    have hnn : 0 ≤ influence ctx child y sibling := le_of_not_gt hh
    have hprod := mul_nonneg hp.le hnn
    linarith
  · intro hh
    have hm : (x'-x)*influence ctx child y sibling < 0 := mul_neg_of_pos_of_neg hp hh
    linarith
-- END TARGET

theorem clone_profile (s : Shape) : profile (clone s)=leafProfile := by
  induction s with
  | leaf => rfl
  | fork l r hl hr =>
      simp only [clone,profile,hl,hr]
      apply profile_ext <;> norm_num [merge,stem,leafProfile]

theorem clone_valid (s : Shape) : Valid (clone s) := by
  induction s <;> simp_all [clone,Valid]

theorem clone_erase (s : Shape) : erase (clone s)=s := by
  induction s <;> simp_all [clone,erase]

theorem erase_orient (s : Side) (x y : ℝ) (t : Tree) :
    erase (orient s.right x t y (clone s.shape))=orientShape s (erase t) := by
  cases h : s.right <;> simp [orient,orientShape,h,erase,clone_erase]

theorem uniform_chain_shape (ss : List Side) (x : ℝ) :
    erase (uniformChain ss x).2=markedShape ss := by
  induction ss with
  | nil => rfl
  | cons s ss ih => simp only [uniformChain,erase_orient,markedShape,ih]

-- TARGET negative_shape
/-- The witness preserves every prescribed side topology and its orientation. -/
theorem negative_shape (r b : Side) (ss : List Side) (x : ℝ) :
    erase (negativeTree r b ss x)=markedShape (r::b::ss) := by
  simp only [negativeTree,erase_orient,uniform_chain_shape,markedShape]
-- END TARGET

/-- Signal after the lower random sibling chain; the tie coordinate is independent of x. -/
theorem uniform_chain_difference (ss : List Side) (x y : ℝ) :
    (stem (uniformChain ss y).1 (profile (uniformChain ss y).2)).d-
      (stem (uniformChain ss x).1 (profile (uniformChain ss x).2)).d=
        (y-x)/(2:ℝ)^ss.length ∧
    (stem (uniformChain ss y).1 (profile (uniformChain ss y).2)).c=
      (stem (uniformChain ss x).1 (profile (uniformChain ss x).2)).c := by
  induction ss with
  | nil => simp [uniformChain,profile,leafProfile,stem]
  | cons s ss ih =>
      rcases ih with ⟨hd,hc⟩
      simp only [uniformChain,profile_orient,clone_profile]
      dsimp [stem,merge,leafProfile] at *
      constructor
      · rw [pow_succ]
        calc
          _ = ((uniformChain ss y).1*(profile (uniformChain ss y).2).d-
               (uniformChain ss x).1*(profile (uniformChain ss x).2).d)/2 := by ring
          _ = ((y-x)/(2:ℝ)^ss.length)/2 := by rw [hd]
          _ = _ := by rw [div_div]
      · linarith

-- TARGET negative_exact
/-- A negative coefficient at every depth, on every marked topology. -/
theorem negative_exact (r b : Side) (ss : List Side) (x y : ℝ) :
    accuracy (negativeTree r b ss y)-accuracy (negativeTree r b ss x)=
      -(y-x)/(2:ℝ)^(ss.length+3) := by
  obtain ⟨hd,hc⟩ := uniform_chain_difference ss x y
  simp only [accuracy_profile,negativeTree,profile_orient,clone_profile]
  dsimp [merge,stem,leafProfile] at *
  rw [show ss.length+3=ss.length+1+1+1 by omega,pow_succ,pow_succ,pow_succ]
  calc
    _ = -((uniformChain ss y).1*(profile (uniformChain ss y).2).d-
           (uniformChain ss x).1*(profile (uniformChain ss x).2).d)/8 := by
             rw [hc]; ring
    _ = -((y-x)/(2:ℝ)^ss.length)/8 := by rw [hd]
    _ = _ := by
      have hp : (2:ℝ)^ss.length ≠ 0 := pow_ne_zero _ (by norm_num)
      field_simp [hp]
      <;> ring
-- END TARGET

-- TARGET positive_exact
theorem positive_exact (s : Side) (ss : List Side) (x y : ℝ) :
    accuracy (positiveTree s ss y)-accuracy (positiveTree s ss x)=
      (y-x)/(2:ℝ)^(ss.length+2) := by
  have hd := (uniform_chain_difference (s::ss) x y).1
  simp only [accuracy_profile,positiveTree]
  have hstem (z : ℝ) : (uniformChain (s::ss) z).1=1 := rfl
  simp only [stem,hstem,one_mul,List.length_cons] at hd
  rw [show ss.length+2=(ss.length+1)+1 by omega,pow_succ]
  calc
    _ = ((profile (uniformChain (s::ss) y).2).d-
         (profile (uniformChain (s::ss) x).2).d)/2 := by ring
    _ = ((y-x)/(2:ℝ)^(ss.length+1))/2 := by rw [hd]
    _ = _ := by rw [div_div]
-- END TARGET

theorem orient_tip_here (o : Bool) (a : ℝ) (s : Tree) (x y : ℝ) :
    TipChange x y 1 (orient o x .leaf a s) (orient o y .leaf a s) := by
  cases o
  · exact TipChange.hereLeft a s
  · exact TipChange.hereRight a s

theorem orient_tip_above (o : Bool) (a b : ℝ) (s : Tree) {x y : ℝ} {d : ℕ}
    {t t' : Tree} (h : TipChange x y d t t') :
    TipChange x y (d+1) (orient o a t b s) (orient o a t' b s) := by
  cases o
  · exact TipChange.left a b s h
  · exact TipChange.right b a s h

theorem uniform_chain_tip (s : Side) (ss : List Side) (x y : ℝ) :
    TipChange x y (ss.length+1) (positiveTree s ss x) (positiveTree s ss y) := by
  induction ss generalizing s with
  | nil => exact orient_tip_here s.right 0 (clone s.shape) x y
  | cons b ss ih =>
      have h := orient_tip_above s.right 1 0 (clone s.shape) (ih b)
      simpa [positiveTree,uniformChain,List.length_cons,Nat.add_assoc] using h

-- TARGET negative_single_tip
theorem negative_single_tip (r b : Side) (ss : List Side) (x y : ℝ) :
    TipChange x y (ss.length+2) (negativeTree r b ss x) (negativeTree r b ss y) := by
  cases ss with
  | nil =>
      exact orient_tip_above r.right 0 1 (clone r.shape)
        (orient_tip_here b.right 1 (clone b.shape) x y)
  | cons s ss =>
      have h := orient_tip_above b.right 1 1 (clone b.shape) (uniform_chain_tip s ss x y)
      have h' := orient_tip_above r.right 0 1 (clone r.shape) h
      simpa [negativeTree,uniformChain,positiveTree,List.length_cons,Nat.add_assoc] using h'
-- END TARGET

theorem orient_valid (o : Bool) {x y : ℝ} {t s : Tree}
    (hx : 0 ≤ x ∧ x ≤ 1) (hy : 0 ≤ y ∧ y ≤ 1) (ht : Valid t) (hs : Valid s) :
    Valid (orient o x t y s) := by
  cases o <;> simp_all [orient,Valid]

theorem uniform_chain_valid (ss : List Side) {x : ℝ} (hx : 0 ≤ x ∧ x ≤ 1) :
    0 ≤ (uniformChain ss x).1 ∧ (uniformChain ss x).1 ≤ 1 ∧
      Valid (uniformChain ss x).2 := by
  induction ss with
  | nil => exact ⟨hx.1,hx.2,True.intro⟩
  | cons s ss ih =>
      exact ⟨by norm_num [uniformChain],by norm_num [uniformChain],
        orient_valid s.right ⟨ih.1,ih.2.1⟩ (by norm_num) ih.2.2 (clone_valid s.shape)⟩

theorem negative_valid (r b : Side) (ss : List Side) {x : ℝ} (hx : 0 ≤ x ∧ x ≤ 1) :
    Valid (negativeTree r b ss x) := by
  have ha := uniform_chain_valid ss hx
  exact orient_valid r.right (by norm_num) (by norm_num)
    (orient_valid b.right ⟨ha.1,ha.2.1⟩ (by norm_num) ha.2.2 (clone_valid b.shape))
    (clone_valid r.shape)

theorem smooth_zero (t : Tree) : smooth 0 t=t := by
  induction t <;> simp_all [smooth,regularize]

theorem smooth_shape (ε : ℝ) (t : Tree) : erase (smooth ε t)=erase t := by
  induction t <;> simp_all [smooth,erase]

theorem regularize_interior {ε x : ℝ} (he : 0<ε ∧ ε<1/2) (hx : 0 ≤ x ∧ x ≤ 1) :
    0<regularize ε x ∧ regularize ε x<1 := by
  have hpos : 0<1-2*ε := by linarith
  have h₀ := mul_nonneg hpos.le hx.1
  have h₁ := mul_le_mul_of_nonneg_left hx.2 hpos.le
  dsimp [regularize]; constructor <;> nlinarith

theorem smooth_interior (t : Tree) (ht : Valid t) {ε : ℝ} (he : 0<ε ∧ ε<1/2) :
    Interior (smooth ε t) := by
  induction t with
  | leaf => trivial
  | fork x l y r hl hr =>
      rcases ht with ⟨hx₀,hx₁,hy₀,hy₁,hlv,hrv⟩
      have hx := regularize_interior he ⟨hx₀,hx₁⟩
      have hy := regularize_interior he ⟨hy₀,hy₁⟩
      exact ⟨hx.1,hx.2,hy.1,hy.2,hl hlv,hr hrv⟩

theorem smooth_tip {x y : ℝ} {d : ℕ} {t t' : Tree} (h : TipChange x y d t t') (ε : ℝ) :
    TipChange (regularize ε x) (regularize ε y) d (smooth ε t) (smooth ε t') := by
  induction h with
  | hereLeft b s => exact TipChange.hereLeft (regularize ε b) (smooth ε s)
  | hereRight b s => exact TipChange.hereRight (regularize ε b) (smooth ε s)
  | left a b r h ih => exact TipChange.left (regularize ε a) (regularize ε b) (smooth ε r) ih
  | right a b l h ih => exact TipChange.right (regularize ε a) (regularize ε b) (smooth ε l) ih

private theorem continuous_profiles (t : Tree) :
    Continuous (fun ε : ℝ => (profile (smooth ε t)).d) ∧
    Continuous (fun ε : ℝ => (profile (smooth ε t)).c) := by
  induction t with
  | leaf => constructor <;> exact continuous_const
  | fork x l y r hl hr =>
      rcases hl with ⟨hld,hlc⟩
      rcases hr with ⟨hrd,hrc⟩
      constructor <;> dsimp [smooth,profile,merge,stem,regularize] <;> fun_prop

theorem continuous_smoothed_accuracy (t : Tree) : Continuous (fun ε : ℝ => accuracy (smooth ε t)) := by
  simp only [accuracy_profile]
  exact (continuous_const.add (continuous_profiles t).1).div_const 2

/-- Elementary epsilon-delta step, supplied rather than leaving continuity implicit. -/
private theorem positive_near_zero {f : ℝ → ℝ} (hf : Continuous f) (h₀ : 0<f 0) :
    ∃ ε : ℝ, 0<ε ∧ ε<1/2 ∧ 0<f ε := by
  obtain ⟨δ,hδ,hball⟩ := Metric.continuousAt_iff.mp hf.continuousAt (f 0/2) (by positivity)
  let ε : ℝ := min (δ/2) (1/4)
  have he : 0<ε := lt_min (by positivity) (by norm_num)
  have heδ : ε<δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hehalf : ε<1/2 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hdist : dist ε 0<δ := by simpa [Real.dist_eq,abs_of_pos he] using heδ
  have hclose := hball hdist
  rw [Real.dist_eq] at hclose
  have hlow := (abs_lt.mp hclose).1
  exact ⟨ε,he,hehalf,by linarith⟩

-- TARGET strict_interior_negative
/-- The signed reversal persists on every marked shape with all edge lengths
strictly positive and finite; exactly one pendant edge changes. -/
theorem strict_interior_negative (r b : Side) (ss : List Side) :
    ∃ ε : ℝ, 0<ε ∧ ε<1/2 ∧
      Interior (smooth ε (negativeTree r b ss (1/4))) ∧
      Interior (smooth ε (negativeTree r b ss (3/4))) ∧
      regularize ε (1/4)<regularize ε (3/4) ∧
      TipChange (regularize ε (1/4)) (regularize ε (3/4)) (ss.length+2)
        (smooth ε (negativeTree r b ss (1/4))) (smooth ε (negativeTree r b ss (3/4))) ∧
      accuracy (smooth ε (negativeTree r b ss (3/4)))<
        accuracy (smooth ε (negativeTree r b ss (1/4))) := by
  let t := negativeTree r b ss (1/4)
  let t' := negativeTree r b ss (3/4)
  have hc : Continuous (fun ε : ℝ => accuracy (smooth ε t)-accuracy (smooth ε t')) :=
    (continuous_smoothed_accuracy t).sub (continuous_smoothed_accuracy t')
  have hn := negative_exact r b ss (1/4) (3/4)
  have hp : 0 < accuracy t-accuracy t' := by
    have hh : 0 < ((3/4:ℝ)-1/4)/(2:ℝ)^(ss.length+3) := by positivity
    dsimp [t,t']; simp only [neg_div] at hn; linarith
  obtain ⟨ε,he₀,he₁,hgap⟩ := positive_near_zero hc (by simpa [smooth_zero] using hp)
  refine ⟨ε,he₀,he₁,smooth_interior t (negative_valid r b ss (by norm_num)) ⟨he₀,he₁⟩,
    smooth_interior t' (negative_valid r b ss (by norm_num)) ⟨he₀,he₁⟩,?_,?_,?_⟩
  · dsimp [regularize]; linarith
  · exact smooth_tip (negative_single_tip r b ss (1/4) (3/4)) ε
  · linarith
-- END TARGET

-- TARGET strict_interior_positive
theorem strict_interior_positive (s : Side) (ss : List Side) :
    ∃ ε : ℝ, 0<ε ∧ ε<1/2 ∧
      Interior (smooth ε (positiveTree s ss (1/4))) ∧
      Interior (smooth ε (positiveTree s ss (3/4))) ∧
      regularize ε (1/4)<regularize ε (3/4) ∧
      TipChange (regularize ε (1/4)) (regularize ε (3/4)) (ss.length+1)
        (smooth ε (positiveTree s ss (1/4))) (smooth ε (positiveTree s ss (3/4))) ∧
      accuracy (smooth ε (positiveTree s ss (1/4)))<
        accuracy (smooth ε (positiveTree s ss (3/4))) := by
  let t := positiveTree s ss (1/4)
  let t' := positiveTree s ss (3/4)
  have hc : Continuous (fun ε : ℝ => accuracy (smooth ε t')-accuracy (smooth ε t)) :=
    (continuous_smoothed_accuracy t').sub (continuous_smoothed_accuracy t)
  have hn := positive_exact s ss (1/4) (3/4)
  have hp : 0 < accuracy t'-accuracy t := by
    have hh : 0 < ((3/4:ℝ)-1/4)/(2:ℝ)^(ss.length+2) := by positivity
    dsimp [t,t']; linarith
  obtain ⟨ε,he₀,he₁,hgap⟩ := positive_near_zero hc (by simpa [smooth_zero] using hp)
  have hv (z : ℝ) (hz : 0 ≤ z ∧ z ≤ 1) : Valid (positiveTree s ss z) :=
    (uniform_chain_valid (s::ss) hz).2.2
  refine ⟨ε,he₀,he₁,smooth_interior t (hv _ (by norm_num)) ⟨he₀,he₁⟩,
    smooth_interior t' (hv _ (by norm_num)) ⟨he₀,he₁⟩,?_,?_,?_⟩
  · dsimp [regularize]; linarith
  · exact smooth_tip (uniform_chain_tip s ss (1/4) (3/4)) ε
  · linarith
-- END TARGET

-- TARGET linear_pass_bound
/-- A full binary tree with i forks has 2i+1 vertices; two passes visit 4i+2 vertices. -/
theorem linear_pass_bound (t : Tree) : 2*passVisits t=4*forks t+2 := by
  induction t with
  | leaf => norm_num [passVisits,forks]
  | fork x l y r hl hr => simp only [passVisits,forks]; omega
-- END TARGET

-- TARGET root_adjacent_bounds
theorem root_adjacent_bounds (t : Tree) (ht : Valid t) :
    1/4 ≤ (1+(profile t).c)/4 ∧ (1+(profile t).c)/4 ≤ 1/2 := by
  obtain ⟨hg,hb,hc,hn⟩ := law_proper t ht
  have he : (law t).tie=(profile t).c := by
    rw [← literal_profile]; rfl
  rw [he] at hc hn
  constructor <;> linarith
-- END TARGET

theorem cached_value (t : Tree) : cachedValue (cacheTree t)=profile t := by
  induction t <;> simp_all [cacheTree,cachedValue,profile]

theorem collect_nonempty (t : Cached) (v : Linear) (p : List Bool) (c : ℝ)
    (h : (p,c) ∈ collect t v) : p ≠ [] := by
  cases t with
  | leaf => simp [collect] at h
  | fork _ x l y r =>
      simp only [collect,List.mem_cons,List.mem_append] at h
      rcases h with h | h | h | h
      · cases h; simp
      · cases h; simp
      · obtain ⟨a,ha,he⟩ := List.mem_map.mp h
        cases he; simp
      · obtain ⟨a,ha,he⟩ := List.mem_map.mp h
        cases he; simp

/-- The exact linear-objective identity for every coefficient emitted by the cached pass. -/
theorem collect_exact (t : Tree) :
    ∀ (v : Linear) (p : List Bool) (c z : ℝ), (p,c) ∈ collect (cacheTree t) v →
      dot v (profile (changeEdge t p z))-dot v (profile t)=(z-edgeValue t p)*c := by
  induction t with
  | leaf => intro v p c z h; simp [cacheTree,collect] at h
  | fork x l y r hl hr =>
      intro v p c z h
      simp only [cacheTree,collect,cached_value,List.mem_cons,List.mem_append] at h
      rcases h with h | h | h | h
      · cases h
        dsimp [changeEdge,edgeValue,profile,edgeSlope,dot,merge,stem]
        ring
      · cases h
        dsimp [changeEdge,edgeValue,profile,edgeSlope,dot,merge,stem]
        ring
      · obtain ⟨⟨p',c'⟩,hm,he⟩ := List.mem_map.mp h
        cases he
        have hn := collect_nonempty (cacheTree l)
          (advance x (stem y (profile r)) v) p' c' hm
        have hi := hl (advance x (stem y (profile r)) v) p' c' z hm
        have hp := pull_exact ⟨false,x,y,r⟩ v l (changeEdge l p' z)
        have hi' : dot (pull ⟨false,x,y,r⟩ v) (profile (changeEdge l p' z))-
            dot (pull ⟨false,x,y,r⟩ v) (profile l)=(z-edgeValue l p')*c' := by
          simpa only [pull,advance] using hi
        simpa [changeEdge,edgeValue,hn,wrap,orient]
          using hp.trans hi'
      · obtain ⟨⟨p',c'⟩,hm,he⟩ := List.mem_map.mp h
        cases he
        have hn := collect_nonempty (cacheTree r)
          (advance y (stem x (profile l)) v) p' c' hm
        have hi := hr (advance y (stem x (profile l)) v) p' c' z hm
        have hp := pull_exact ⟨true,y,x,l⟩ v r (changeEdge r p' z)
        have hi' : dot (pull ⟨true,y,x,l⟩ v) (profile (changeEdge r p' z))-
            dot (pull ⟨true,y,x,l⟩ v) (profile r)=(z-edgeValue r p')*c' := by
          simpa only [pull,advance] using hi
        simpa [changeEdge,edgeValue,hn,wrap,orient]
          using hp.trans hi'

-- TARGET cached_scan_correct
/-- Soundness of the actual cached all-edge scan, for arbitrary new retention z. -/
theorem cached_scan_correct (t : Tree) (p : List Bool) (c z : ℝ)
    (h : (p,c) ∈ collect (cacheTree t) rootLinear) :
    accuracy (changeEdge t p z)-accuracy t=(z-edgeValue t p)*c := by
  have hh := collect_exact t rootLinear p c z h
  simp only [accuracy_profile]
  dsimp [dot,rootLinear] at hh
  linarith
-- END TARGET

-- TARGET cached_scan_coverage
/-- The reported addresses are exactly the recursive enumeration of all tree edges. -/
theorem cached_scan_coverage (t : Tree) (v : Linear) :
    (collect (cacheTree t) v).map Prod.fst=allEdges t := by
  induction t generalizing v with
  | leaf => rfl
  | fork x l y r hl hr =>
      simp only [cacheTree,collect,allEdges,List.map_cons,List.map_append,List.map_map]
      have hleft := congrArg (List.map (false :: ·))
        (hl (advance x (stem y (cachedValue (cacheTree r))) v))
      have hright := congrArg (List.map (true :: ·))
        (hr (advance y (stem x (cachedValue (cacheTree l))) v))
      simp only [List.map_map] at hleft hright
      simpa only [Function.comp_def,List.cons_append] using congrArg (fun a => [false]::[true]::a)
        (congrArg₂ (· ++ ·) hleft hright)
-- END TARGET

-- TARGET cached_scan_size
/-- Exactly one reported coefficient per edge. -/
theorem cached_scan_size (t : Tree) (v : Linear) :
    (collect (cacheTree t) v).length=2*forks t := by
  induction t generalizing v with
  | leaf => simp [cacheTree,collect,forks]
  | fork x l y r hl hr =>
      simp only [cacheTree,collect,List.length_cons,List.length_append,List.length_map,hl,hr,forks]
      omega
-- END TARGET

-- TARGET cached_linear_work
theorem cached_linear_work (t : Tree) :
    passVisits t+scanVisits (cacheTree t)=4*forks t+2 := by
  induction t with
  | leaf => norm_num [passVisits,scanVisits,cacheTree,forks]
  | fork x l y r hl hr =>
      simp only [passVisits,scanVisits,cacheTree,forks]
      omega
-- END TARGET

end

end PendantInfluenceChallenge
