module
public import Mathlib
@[expose] public noncomputable section
namespace LocalParameterBox
abbrev V := Fin 3 → ℝ
structure Plane where
  base : ℝ
  slope : V
deriving DecidableEq
def zero : Plane := ⟨0,fun _ => 0⟩
def plus (s t : Plane) : Plane := ⟨s.base+t.base,s.slope+t.slope⟩
def dot (a p : V) := ∑ i, a i * p i
def val (s : Plane) (p : V) := s.base + dot s.slope p
def domain (D : Finset Plane) : Set V := {p | ∀ h ∈ D, 0 ≤ val h p}
def optimal (A : Finset Plane) (s : Plane) (p : V) :=
  s ∈ A ∧ ∀ q ∈ A, val q p ≤ val s p
def cell (B : Set V) (S : Finset Plane) (s : Plane) : Set V :=
  {p | p ∈ B ∧ ∀ q ∈ S, val q p ≤ val s p}
def robust (B : Set V) (A : Finset Plane) (s : Plane) :=
  s ∈ A ∧ ∃ U : Set V, IsOpen U ∧ U.Nonempty ∧ U ⊆ B ∧
    ∀ p ∈ U, ∀ q ∈ A, q ≠ s → val q p < val s p
def key (m p : V) (s : Plane) : Fin 5 → ℝ :=
  ![val s p, dot s.slope (m-p), s.slope 0,s.slope 1,s.slope 2]
def greater (x y : Fin 5 → ℝ) :=
  ∃ i, (∀ j, j < i → x j = y j) ∧ x i > y i
def wins (m p : V) (A : Finset Plane) (s : Plane) :=
  s ∈ A ∧ ∀ q ∈ A, ¬ greater (key m p q) (key m p s)
def pert (m p : V) (t : ℝ) : V :=
  fun i => p i + t*(m i-p i) + t^(i.val+2)

inductive Step where | diag | left | right deriving DecidableEq, Repr
open Step
def dirs := [diag,left,right]
def shift (raw : ℝ) (prev d : Step) : Plane :=
  match d with
  | diag => ⟨raw,![-1,0,0]⟩
  | left => ⟨0,![0,if prev=left then 0 else -1,-1]⟩
  | right => ⟨0,![0,if prev=right then 0 else -1,-1]⟩

def moves : Nat → Nat → List (List Step)
  | 0,0 => [[]]
  | 0,b+1 => [] :: (moves 0 b).map (right :: ·)
  | a+1,0 => [] :: (moves a 0).map (left :: ·)
  | a+1,b+1 => [[]] ++ (moves a b).map (diag :: ·) ++
      (moves a (b+1)).map (left :: ·) ++ (moves (a+1) b).map (right :: ·)
termination_by a b => a+b
decreasing_by all_goals omega

structure Path where
  i : Nat
  j : Nat
  steps : List Step
deriving DecidableEq
def paths (n m : Nat) := (List.range (n+1)).flatMap fun i =>
  (List.range (m+1)).flatMap fun j => (moves (n-i) (m-j)).map fun ds => Path.mk i j ds
def rawAt (d : α → α → ℝ) (x y : List α) (i j : Nat) :=
  match x[i]?,y[j]? with
  | some a,some b => d a b
  | _,_ => 0
def walk (d : α → α → ℝ) (x y : List α) (i j : Nat) (prev : Step) :
    List Step → Plane
  | [] => zero
  | a::as => plus (shift (rawAt d x y i j) prev a)
      (walk d x y (if a=right then i else i+1) (if a=left then j else j+1) a as)
def summary (d : α → α → ℝ) (x y : List α) (p : Path) :=
  walk d x y p.i p.j diag p.steps
def scores (d : α → α → ℝ) (x y : List α) (T : Plane → Plane) :=
  ((paths x.length y.length).map fun p => T (summary d x y p)).toFinset

def choose (K : Plane → Fin 5 → ℝ) (L : List Plane) : Option Plane := by
  classical
  exact L.foldl (fun best q => match best with
    | none => some q
    | some s => if greater (K q) (K s) then some q else some s) none
def extend (raw : ℝ) (ds : Step → Option Plane) (d : Step) : List Plane :=
  dirs.filterMap fun prev => (ds prev).map fun s => plus s (shift raw prev d)

def grid (d : α → α → ℝ) (x y : List α) (K : Plane → Fin 5 → ℝ) (i j : Nat) :
    Step → Option Plane := fun state =>
  match state,i,j with
  | diag,a+1,b+1 => choose K (zero :: extend (rawAt d x y a b) (grid d x y K a b) diag)
  | diag,_,_ => some zero
  | left,a+1,b => choose K (extend 0 (grid d x y K a b) left)
  | right,a,b+1 => choose K (extend 0 (grid d x y K a b) right)
  | _,_,_ => none
termination_by i+j
decreasing_by all_goals omega
def oracle (d : α → α → ℝ) (x y : List α) (m p : V) (T : Plane → Plane) : Option Plane :=
  let K := fun s => key m p (T s)
  (choose K ((List.range (x.length+1)).flatMap fun i =>
    (List.range (y.length+1)).flatMap fun j => dirs.filterMap (grid d x y K i j))).map T

def extreme {X : Type} [AddCommGroup X] [Module ℝ X] (K : Set X) (p : X) :=
  p ∈ K ∧ ∀ u ∈ K, ∀ v ∈ K, (1/2 : ℝ) • (u+v) = p → u = p
def cellVertex (B : Set V) (S : Finset Plane) (p : V) :=
  ∃ s ∈ S, extreme (cell B S s) p
def epi (B : Set V) (S : Finset Plane) : Set (V × ℝ) :=
  {q | q.1 ∈ B ∧ ∀ s ∈ S, val s q.1 ≤ q.2}
def graphVertices (B : Set V) (A : Finset Plane) : Set V :=
  {p | ∃ s ∈ A, optimal A s p ∧ extreme (epi B A) (p,val s p)}
def agrees (A S : Finset Plane) (p : V) :=
  ∃ s ∈ S, optimal A s p
def done (B : Set V) (S : Finset Plane) (cache : Finset V) :=
  ∀ p, cellVertex B S p → p ∈ cache

-- Each constructor charges exactly one oracle invocation.
inductive Run (B : Set V) (m : V) (A : Finset Plane) :
    Finset Plane → Finset V → Nat → Prop where
  | start (s : Plane) : wins m m A s → Run B m A {s} ∅ 1
  | success {S C n} (old : Run B m A S C n) (p : V)
      (hv : cellVertex B S p) (fresh : p ∉ C) (ok : agrees A S p) :
      Run B m A S (insert p C) (n+1)
  | cut {S C n} (old : Run B m A S C n) (p : V) (s : Plane)
      (hv : cellVertex B S p) (fresh : p ∉ C) (win : wins m p A s)
      (viol : ∀ t ∈ S, val t p < val s p) : Run B m A (insert s S) C (n+1)

def relativePoint (G : Set V) (p : V) := p ∈ G ∧ ∀ x ∈ G, x ≠ p →
  ∃ y ∈ G, ∃ t : ℝ, 0 < t ∧ t < 1 ∧ p = t • x + (1-t) • y
def bary (Q : Finset V) : V := (Q.card : ℝ)⁻¹ • ∑ p ∈ Q, p

def simplex : Set V := {z | (∀ i, 0 ≤ z i) ∧ ∑ i, z i ≤ 1}
def mass (z : V) := 1 - ∑ i, z i
def chart (q : V) : V := fun i => q i / (1 + ∑ j, q j)
def signs (σ : V) := ∀ i, σ i = 1 ∨ σ i = -1
def signed (σ q : V) : V := fun i => σ i * q i
def change (σ : V) (s : Plane) : Plane := ⟨s.base,fun i => σ i*s.slope i-s.base⟩
end LocalParameterBox
