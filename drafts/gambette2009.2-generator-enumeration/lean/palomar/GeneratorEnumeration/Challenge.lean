module
public import Mathlib
public noncomputable section

namespace GeneratorEnumeration

structure Core where
  size : ℕ
  root : Fin size
  arcs : List (Fin size × Fin size)

def indeg (G : Core) (v : Fin G.size) := (G.arcs.filter (fun e => e.2==v)).length
def outdeg (G : Core) (v : Fin G.size) := (G.arcs.filter (fun e => e.1==v)).length
def sinks (G : Core) := (List.finRange G.size).filter (fun v => outdeg G v==0)
def rank (G : Core) := (Finset.univ.filter (fun v : Fin G.size => indeg G v=2)).card

def netDegrees (G : Core) : Prop := indeg G G.root=0 ∧ outdeg G G.root=2 ∧
  (∃ h : Fin G.size → ℕ, ∀ e ∈ G.arcs, h e.1<h e.2) ∧
  ∀ v, v≠G.root → (indeg G v=1 ∧ (outdeg G v=0 ∨ outdeg G v=2)) ∨
    (indeg G v=2 ∧ outdeg G v≤1)

def incident {α} [DecidableEq α] (e : α × α) (a b : α) : Prop := e=(a,b) ∨ e=(b,a)

def bridge (G : Core) (i : Fin G.arcs.length) : Prop :=
  ¬Relation.ReflTransGen (fun a b => ∃ j : Fin G.arcs.length, j≠i ∧ incident G.arcs[j] a b)
    G.arcs[i].1 G.arcs[i].2

def block (G : Core) (v : Fin G.size) : Finset (Fin G.size) := by
  classical
  exact Finset.univ.filter (Relation.ReflTransGen
    (fun a b => ∃ i : Fin G.arcs.length, ¬bridge G i ∧ incident G.arcs[i] a b) v)

def bounded (G : Core) (k : ℕ) : Prop :=
  ∀ v, ((block G v).filter (fun w => indeg G w=2)).card≤k

def generator (G : Core) : Prop := netDegrees G ∧ 1≤rank G ∧
  (∀ v, outdeg G v=0 → indeg G v=2) ∧ block G G.root=Finset.univ

def preserves (G H : Core) (p : Fin G.size ≃ Fin H.size) : Prop :=
  p G.root=H.root ∧ (G.arcs.map (fun e => (p e.1,p e.2))).Perm H.arcs

def coreIso (G H : Core) := ∃ p : Fin G.size ≃ Fin H.size, preserves G H p

def catalogue (C : List Core) (k : ℕ) : Prop :=
  (∀ G ∈ C, generator G ∧ rank G≤k) ∧ C.Pairwise (fun G H => ¬coreIso G H) ∧
  ∀ G, generator G → rank G≤k → ∃ H ∈ C, coreIso G H

structure Net (n : ℕ) where
  core : Core
  leaf : Fin n → Fin core.size

def atom {n} (N : Net n) : Prop := n=1 ∧ N.core.size=1 ∧ N.core.arcs=[]

def valid {n} (N : Net n) : Prop := atom N ∨ (netDegrees N.core ∧ Function.Injective N.leaf ∧
  Finset.univ.image N.leaf=Finset.univ.filter (fun v => indeg N.core v=1 ∧ outdeg N.core v=0))

def reduced {n} (N : Net n) : Prop := N.core.arcs.Nodup ∧
  (∀ v, indeg N.core v=2 → outdeg N.core v=1) ∧
  ∀ v, 2≤(block N.core v).card →
    2≤(Finset.univ.filter (fun i : Fin N.core.arcs.length =>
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
  if i.val<G.arcs.length then none else (sinks G)[i.val-G.arcs.length]?

def autos (G : Core) : Finset (Action G) := by
  classical
  exact Finset.univ.filter (fun a => a.1 G.root=G.root ∧ ∀ i : Side G,
    G.arcs[(a.2 i).val]?=(G.arcs[i.val]?).map (fun e => (a.1 e.1,a.1 e.2)) ∧
    sinkAt G (a.2 i)=(sinkAt G i).map a.1)

def orbit {G : Core} (a : Action G) (i : Side G) :=
  (Finset.range (Fintype.card (Side G))).image (fun j => a.2.toFun^[j] i)

def originalFix (G : Core) (a : Action G) (f : Poly) : Poly := by
  classical
  let reps := Finset.univ.filter (fun i : Side G => ∀ j ∈ orbit a i, i≤j)
  exact reps.toList.foldl (fun acc i =>
    let g := cycleP f (orbit a i).card
    times acc (if i.val<G.arcs.length then seqP g else plus one g)) one

def meanFix (G : Core) (w : Action G → Poly) : Poly := fun n r =>
  (∑ a ∈ autos G, w a n r)/(autos G).card

def originalStep (C : List Core) (f : Poly) : Poly := fun n r =>
  label n r + (times f f n r + cycleP f 2 n r)/2 +
    (C.map (fun G => if rank G≤r then meanFix G (fun a => originalFix G a f) n (r-rank G) else 0)).sum

def originalCount (C : List Core) (n r : ℕ) : ℚ :=
  n.factorial*((originalStep C)^[n+r+1] (fun _ _ => 0)) n r

def parallel (G : Core) (i : Side G) : Prop := i.val<G.arcs.length ∧
  ∃ j : Fin G.arcs.length, j.val≠i.val ∧ G.arcs[j.val]?=G.arcs[i.val]?

def reducedFix (G : Core) (a : Action G) : Poly := by
  classical
  let p := (Finset.univ.filter (parallel G)).card/2
  let s := (sinks G).length
  let fixed := (Finset.univ.filter (fun i : Side G => i.val<G.arcs.length ∧ ¬parallel G i ∧ a.2 i=i)).card
  let ok := ∀ i : Side G, (G.arcs.length≤i.val ∨ parallel G i) → a.2 i=i
  let seq := seqP label
  let double := fun i j => times seq seq i j-one i j
  exact fun d r => if ok ∧ s≤d ∧ 2≤d then times (power seq fixed) (power double p) (d-s) r else 0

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

end GeneratorEnumeration

namespace GeneratorEnumerationChallenge
open GeneratorEnumeration Filter

theorem vertex_bound {n} {N : Net n} (hv : valid N) :
    N.core.size≤2*n+3*rank N.core := by
  sorry

theorem leaf_only_infinite {n k : ℕ} (hn : 0<n) (hk : 0<k) :
    ∃ f : ℕ → Net n, (∀ j, valid (f j) ∧ bounded (f j).core k) ∧
    ∀ i j, iso (f i) (f j) → i=j := by
  sorry

theorem original_enumeration {k : ℕ} {C : List Core} (hc : catalogue C k) (n r : ℕ) :
    ∃ c : ℕ, (c : ℚ)=originalCount C n r ∧
    hasCount (fun N : Net n => valid N ∧ bounded N.core k ∧ rank N.core=r) c := by
  sorry

theorem reduced_enumeration {k : ℕ} {C : List Core} (hc : catalogue C k) (n r : ℕ) :
    ∃ c : ℕ, (c : ℚ)=reducedCount C n r ∧
    hasCount (fun N : Net n => valid N ∧ reduced N ∧ bounded N.core k ∧ rank N.core=r) c := by
  sorry

theorem reduced_rank_bound {n k} {N : Net n} (hv : valid N) (hr : reduced N) (hk : bounded N.core k) :
    rank N.core≤k*(n-1) := by
  sorry

theorem rank_three_heads {C : List Core} (hc : catalogue C 3) (d : ℕ) :
    (∑ j ∈ Finset.range (min d 10+1),
      8*(-1 : ℚ)^j*(Nat.choose 10 j : ℚ)*headCoeff C 3 (d-j)) =
        ((rankThreeNumerator[d]?.getD 0 : ℤ) : ℚ) := by
  sorry

theorem small_totals {C : List Core} (hc : catalogue C 3) :
    (List.range 6).map (fun j => ∑ r ∈ Finset.range (3*j+1), reducedCount C (j+1) r) =
      [1,210,135888,146509248,221136275265,429134798234790] := by
  sorry

theorem lagrange_inversion {k : ℕ} {C : List Core} (hc : catalogue C k) {n : ℕ} (hn : 0<n) (r : ℕ) :
    reducedCount C n r=lagrangeCount C n r := by
  sorry

theorem level_three_asymptotic {C : List Core} (hc : catalogue C 3) :
    ∃ t : ℝ, 0<t ∧ t<1 ∧ deriv rankThreeB t=1 ∧
      let rho := t-rankThreeB t
      let a := Real.sqrt (rho/(2*Real.pi*deriv (deriv rankThreeB) t))
      0<rho ∧ 0<a ∧ Filter.Tendsto (fun n : ℕ =>
        (reducedTotal C 3 n : ℝ)/(a*(n : ℝ)^(-(3/2 : ℝ))*
          (n.factorial : ℝ)/rho^n)) Filter.atTop (nhds 1) := by
  sorry

end GeneratorEnumerationChallenge
