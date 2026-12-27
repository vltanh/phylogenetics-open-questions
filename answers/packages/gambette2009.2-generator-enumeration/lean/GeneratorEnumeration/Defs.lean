module
public import Mathlib
@[expose] public noncomputable section

namespace GeneratorEnumeration
open scoped Classical BigOperators

structure Core where
  size : ℕ
  root : Fin size
  arcs : List (Fin size × Fin size)

def indeg (G : Core) (v : Fin G.size) := (G.arcs.filter (fun e => decide (e.2 = v))).length
def outdeg (G : Core) (v : Fin G.size) := (G.arcs.filter (fun e => decide (e.1 = v))).length
def sinks (G : Core) := (List.finRange G.size).filter (fun v => outdeg G v == 0)
def leafVertices (G : Core) : Finset (Fin G.size) :=
  Finset.univ.filter (fun v => indeg G v = 1 ∧ outdeg G v = 0)

def hybridSinks (G : Core) : Finset (Fin G.size) :=
  Finset.univ.filter (fun v => indeg G v = 2 ∧ outdeg G v = 0)

def rank (G : Core) := (Finset.univ.filter (fun v : Fin G.size => indeg G v=2)).card

def netDegrees (G : Core) : Prop := indeg G G.root=0 ∧ outdeg G G.root=2 ∧
  (∃ h : Fin G.size → ℕ, ∀ e ∈ G.arcs, h e.1<h e.2) ∧
  ∀ v, v ≠ G.root → (indeg G v=1 ∧ (outdeg G v=0 ∨ outdeg G v=2)) ∨
    (indeg G v=2 ∧ outdeg G v ≤ 1)

def incident {α} [DecidableEq α] (e : α × α) (a b : α) : Prop := e=(a,b) ∨ e=(b,a)

def bridge (G : Core) (i : Fin G.arcs.length) : Prop :=
  ¬Relation.ReflTransGen (fun a b => ∃ j : Fin G.arcs.length, j ≠ i ∧ incident G.arcs[j] a b)
    G.arcs[i].1 G.arcs[i].2

def block (G : Core) (v : Fin G.size) : Finset (Fin G.size) := by
  classical
  exact Finset.univ.filter (Relation.ReflTransGen
    (fun a b => ∃ i : Fin G.arcs.length, ¬bridge G i ∧ incident G.arcs[i] a b) v)

def bounded (G : Core) (k : ℕ) : Prop :=
  ∀ v, ((block G v).filter (fun w => indeg G w=2)).card ≤ k

def generator (G : Core) : Prop := netDegrees G ∧ 1 ≤ rank G ∧
  (∀ v, outdeg G v=0 → indeg G v=2) ∧ block G G.root=Finset.univ

def preserves (G H : Core) (p : Fin G.size ≃ Fin H.size) : Prop :=
  p G.root=H.root ∧ (G.arcs.map (fun e => (p e.1,p e.2))).Perm H.arcs

def coreIso (G H : Core) := ∃ p : Fin G.size ≃ Fin H.size, preserves G H p

def catalogue (C : List Core) (k : ℕ) : Prop :=
  (∀ G ∈ C, generator G ∧ rank G ≤ k) ∧ C.Pairwise (fun G H => ¬coreIso G H) ∧
  ∀ G, generator G → rank G ≤ k → ∃ H ∈ C, coreIso G H

structure Net (n : ℕ) where
  core : Core
  leaf : Fin n → Fin core.size

def atom {n} (N : Net n) : Prop := n=1 ∧ N.core.size=1 ∧ N.core.arcs=[]

def valid {n} (N : Net n) : Prop := atom N ∨ (netDegrees N.core ∧ Function.Injective N.leaf ∧
  Finset.univ.image N.leaf=leafVertices N.core)

def reduced {n} (N : Net n) : Prop := N.core.arcs.Nodup ∧
  (∀ v, indeg N.core v=2 → outdeg N.core v=1) ∧
  ∀ v, 2 ≤ (block N.core v).card →
    2 ≤ (Finset.univ.filter (fun i : Fin N.core.arcs.length =>
      N.core.arcs[i].1 ∈ block N.core v ∧ N.core.arcs[i].2 ∉ block N.core v)).card

def iso {n} (N M : Net n) : Prop := ∃ p : Fin N.core.size ≃ Fin M.core.size,
  preserves N.core M.core p ∧ ∀ i, p (N.leaf i)=M.leaf i

def hasCount {n} (P : Net n → Prop) (c : ℕ) : Prop := ∃ f : Fin c → Net n,
  (∀ i, P (f i)) ∧ (∀ i j, iso (f i) (f j) → i=j) ∧ ∀ N, P N → ∃ i, iso N (f i)

abbrev Poly := ℕ → ℕ → ℚ
def one : Poly := fun i j => if i=0 ∧ j=0 then 1 else 0
def label : Poly := fun i j => if i=1 ∧ j=0 then 1 else 0
def plus (f g : Poly) : Poly := fun n r => f n r+g n r
def times (f g : Poly) : Poly := fun n r =>
  ∑ i ∈ Finset.range (n+1), ∑ j ∈ Finset.range (r+1), f i j*g (n-i) (r-j)
def power (f : Poly) : ℕ → Poly
  | 0 => one
  | d+1 => times f (power f d)
def seqP (f : Poly) : Poly := fun n r => ∑ i ∈ Finset.range (n+r+1), power f i n r
def cycleP (f : Poly) (j : ℕ) : Poly := fun n r =>
  if j=1 then f n r else if n=0 ∧ j ∣ r then f 0 (r/j) else 0

abbrev Side (G : Core) := Fin (G.arcs.length+(sinks G).length)
abbrev Action (G : Core) := Equiv.Perm (Fin G.size) × Equiv.Perm (Side G)

def sinkAt (G : Core) (i : Side G) : Option (Fin G.size) :=
  if i.val < G.arcs.length then none else (sinks G)[i.val-G.arcs.length]?

def autos (G : Core) : Finset (Action G) := by
  classical
  exact Finset.univ.filter (fun a => a.1 G.root=G.root ∧ ∀ i : Side G,
    G.arcs[(a.2 i).val]?=(G.arcs[i.val]?).map (fun e => (a.1 e.1,a.1 e.2)) ∧
    sinkAt G (a.2 i)=(sinkAt G i).map a.1)

def orbit {G : Core} (a : Action G) (i : Side G) :=
  (Finset.range (Fintype.card (Side G))).image (fun j => a.2.toFun^[j] i)

def originalFix (G : Core) (a : Action G) (f : Poly) : Poly := by
  classical
  let reps := Finset.univ.filter (fun i : Side G => ∀ j ∈ orbit a i, i ≤ j)
  exact reps.toList.foldl (fun acc i =>
    let g := cycleP f (orbit a i).card
    times acc (if i.val < G.arcs.length then seqP g else plus one g)) one

def meanFix (G : Core) (w : Action G → Poly) : Poly := fun n r =>
  (∑ a ∈ autos G, w a n r)/(autos G).card

def originalStep (C : List Core) (f : Poly) : Poly := fun n r =>
  label n r + (times f f n r + cycleP f 2 n r)/2 +
    (C.map (fun G => if rank G ≤ r then meanFix G (fun a => originalFix G a f) n (r-rank G) else 0)).sum

def originalCount (C : List Core) (n r : ℕ) : ℚ :=
  n.factorial*((originalStep C)^[n+r+1] (fun _ _ => 0)) n r

def parallel (G : Core) (i : Side G) : Prop := i.val < G.arcs.length ∧
  ∃ j : Fin G.arcs.length, j.val ≠ i.val ∧ G.arcs[j.val]?=G.arcs[i.val]?

def reducedFix (G : Core) (a : Action G) : Poly := by
  classical
  let p := (Finset.univ.filter (parallel G)).card/2
  let s := (sinks G).length
  let fixed := (Finset.univ.filter (fun i : Side G => i.val < G.arcs.length ∧ ¬parallel G i ∧ a.2 i=i)).card
  let ok := ∀ i : Side G, (G.arcs.length ≤ i.val ∨ parallel G i) → a.2 i=i
  let seq := seqP label
  let double := fun i j => times seq seq i j-one i j
  exact fun d r => if ok ∧ s ≤ d ∧ 2 ≤ d then times (power seq fixed) (power double p) (d-s) r else 0

def headCoeff (C : List Core) (h d : ℕ) : ℚ :=
  ((C.filter (fun G => rank G=h)).map (fun G => meanFix G (reducedFix G) d 0)).sum

def reducedStep (C : List Core) (f : Poly) : Poly := fun n r =>
  label n r + times f f n r/2 +
    ∑ h ∈ Finset.Icc 1 r, ∑ d ∈ Finset.Icc 2 n, headCoeff C h d * power f d n (r-h)

def reducedCount (C : List Core) (n r : ℕ) : ℚ :=
  n.factorial*((reducedStep C)^[n+1] (fun _ _ => 0)) n r

def rankThreeNumerator : List ℤ :=
  [0,0,768,-3124,8210,-14425,17298,-14249,7892,-2730,460,20,-20,2]

def dividedHeads (C : List Core) : Poly := fun d h =>
  (if d=1 ∧ h=0 then 1/2 else 0) + headCoeff C h (d+1)

def lagrangeCount (C : List Core) (n r : ℕ) : ℚ :=
  (n-1).factorial * ∑ j ∈ Finset.range n,
     (Nat.choose (n+j-1) j : ℚ) * power (dividedHeads C) j (n-1) r

def reducedTotal (C : List Core) (k n : ℕ) : ℚ :=
  ∑ r ∈ Finset.range (k*(n-1)+1), reducedCount C n r

def rankThreeB (x : ℝ) : ℝ :=
  let num : ℝ := ∑ j ∈ Finset.range rankThreeNumerator.length,
    ((rankThreeNumerator[j]?.getD 0 : ℤ) : ℝ)*x^j
  x^2/2 + x^2*(2-x)/(2*(1-x)^2) +
  x^2*(x^2-3*x+3)*(x^4-7*x^3+15*x^2-14*x+10)/(4*(1-x)^6) +
  num/(8*(1-x)^10)

/-- Sink, parallel-pair, fixed-arc, and scaled weight data for the rank-three sum. -/
def rankThreeSignatures : List (ℕ × ℕ × ℕ × ℤ) :=
  [(1,0,0,2), (1,0,2,4), (1,0,8,66), (1,1,6,24), (1,2,4,3),
    (2,0,3,4), (2,0,9,180), (2,1,7,30), (3,0,0,2), (3,0,10,102)]

/-- A signed signature contribution after multiplication by the common denominator. -/
def clearedSignature (signature : ℕ × ℕ × ℕ × ℤ) : Polynomial ℤ :=
  let (s, p, a, w) := signature
  let z := Polynomial.X
  Polynomial.C w * (z^s *
    (∑ q ∈ Finset.range (p+1),
      Polynomial.C ((-1 : ℤ)^(p-q) * (Nat.choose p q)) * (1-z)^(10-a-2*q)) -
    if s = 1 ∧ p = 0 then z * (1-z)^10 else 0)

def numeratorPolynomial : Polynomial ℤ :=
  ∑ d ∈ Finset.range rankThreeNumerator.length,
    Polynomial.C (rankThreeNumerator[d]?.getD 0) * Polynomial.X^d

/-- The degree condition on the recursively expanded heads in the reduced class. -/
inductive ReducedHeads where
  | leaf
  | node (arity headRank : ℕ) (h : 2 ≤ arity) (children : Fin arity → ReducedHeads)

def ReducedHeads.leaves : ReducedHeads → ℕ
  | .leaf => 1
  | .node _ _ _ children => ∑ i, (children i).leaves

def ReducedHeads.totalRank : ReducedHeads → ℕ
  | .leaf => 0
  | .node _ headRank _ children => headRank + ∑ i, (children i).totalRank

def ReducedHeads.levelBound (k : ℕ) : ReducedHeads → Prop
  | .leaf => True
  | .node _ headRank _ children => headRank ≤ k ∧ ∀ i, (children i).levelBound k

def twoSinkCore : Core :=
  ⟨5, 0, [(0,1), (0,2), (1,3), (1,4), (2,3), (2,4)]⟩

def twoSinkSwap : Equiv.Perm (Fin 5) := Equiv.swap 1 2

/-- The tree-side and sink permutations of the symmetric rank-two generator. -/
abbrev TwoSinkAction := Equiv.Perm (Fin 2) × Equiv.Perm (Fin 2)

abbrev SinkAssignments := Equiv.Perm (Fin 2)

abbrev fixedSinkAssignments (a : TwoSinkAction) :=
  {f : SinkAssignments // a.2 * f = f}

end GeneratorEnumeration
