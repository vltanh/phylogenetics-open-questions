module

public import Mathlib

/-!
Fast, slow and fast TKF91 regions on a fixed binary tree with raw leaf observations.
The definitions give the finite-edge model and the nine statement-level targets.
All proof holes are intentional in this pre-compilation draft.
-/

@[expose] public section

-- BEGIN SHARED DEFINITIONS
namespace FastFlank

noncomputable section
open scoped BigOperators
open Filter

abbrev Word (A : Type) := List A
abbrev LeafWords (A : Type) (k : ℕ) := Fin k → Word A
abbrev Law (X : Type) := X → ℝ

structure Parameters (A : Type) where
  birth : ℝ
  death : ℝ
  pi : A → ℝ
  generator : A → A → ℝ

def Valid {A : Type} [Fintype A] (p : Parameters A) : Prop :=
  0 < p.birth ∧ p.birth < p.death ∧
  (∀ a, 0 ≤ p.pi a) ∧ (∑ a, p.pi a) = 1 ∧
  (∀ a b, a ≠ b → 0 ≤ p.generator a b) ∧
  (∀ a, (∑ b, p.generator a b) = 0) ∧
  (∀ a b, p.pi a * p.generator a b = p.pi b * p.generator b a)

abbrev Parameters.Valid {A : Type} [Fintype A] (p : Parameters A) : Prop := FastFlank.Valid p

def rho {A : Type} (p : Parameters A) : ℝ := p.birth / p.death

def decay {A : Type} (p : Parameters A) (s : ℝ) : ℝ :=
  Real.exp (-(p.death - p.birth) * s)

def emptyBlock {A : Type} (p : Parameters A) (s : ℝ) : ℝ :=
  (1 - decay p s) / (1 - rho p * decay p s)

def letterMass {A : Type} (p : Parameters A) (w : Word A) : ℝ :=
  (w.map p.pi).prod

def stationary {A : Type} (p : Parameters A) (w : Word A) : ℝ :=
  (1 - rho p) * rho p ^ w.length * letterMass p w

/-- Evolve substitutions by the exponential in the matrix algebra. -/
def subst {A : Type} [Fintype A] [DecidableEq A]
    (p : Parameters A) (s : ℝ) (a b : A) : ℝ :=
  (NormedSpace.exp (𝔸 := Matrix A A ℝ) (s • p.generator)) a b

def immortalBlock {A : Type} (p : Parameters A) (s : ℝ) (w : Word A) : ℝ :=
  let beta := rho p * emptyBlock p s
  (1 - beta) * beta ^ w.length * letterMass p w

def mortalBlock {A : Type} [Fintype A] [DecidableEq A]
    (p : Parameters A) (s : ℝ) (a : A) : Word A → ℝ
  | [] => emptyBlock p s
  | b :: tail =>
      let d := emptyBlock p s
      let beta := rho p * d
      let survival := Real.exp (-p.death * s)
      (1 - beta) * beta ^ tail.length *
        (survival * subst p s a b + (1 - survival - d) * p.pi b) *
        letterMass p tail

def mortalConvolution {A : Type} [Fintype A] [DecidableEq A]
    (p : Parameters A) (s : ℝ) : Word A → Word A → ℝ
  | [], y => if y = [] then 1 else 0
  | a :: tail, y =>
      ∑ j ∈ Finset.range (y.length + 1),
        mortalBlock p s a (y.take j) * mortalConvolution p s tail (y.drop j)

def edge {A : Type} [Fintype A] [DecidableEq A]
    (p : Parameters A) (s : ℝ) (x y : Word A) : ℝ :=
  ∑ j ∈ Finset.range (y.length + 1),
    immortalBlock p s (y.take j) * mortalConvolution p s x (y.drop j)

inductive Tree (k : ℕ)
  | leaf : Fin k → Tree k
  | branch : ℝ → Tree k → ℝ → Tree k → Tree k

def Tree.labels {k : ℕ} : Tree k → List (Fin k)
  | .leaf i => [i]
  | .branch _ l _ r => l.labels ++ r.labels

def Tree.positiveTimes {k : ℕ} : Tree k → Prop
  | .leaf _ => True
  | .branch sl l sr r => 0 < sl ∧ 0 < sr ∧ l.positiveTimes ∧ r.positiveTimes

def Tree.Valid {k : ℕ} (t : Tree k) : Prop :=
  2 ≤ k ∧ t.labels.Nodup ∧ (∀ i, i ∈ t.labels) ∧ t.positiveTimes

def Tree.route {k : ℕ} (i : Fin k) : Tree k → Option (List (Bool × ℝ))
  | .leaf j => if i = j then some [] else none
  | .branch sl l sr r =>
      match l.route i with
      | some path => some ((false, sl) :: path)
      | none => (r.route i).map (fun path => (true, sr) :: path)

def Tree.pendant {k : ℕ} (t : Tree k) (i : Fin k) : ℝ :=
  (((t.route i).getD []).reverse.head?.getD (false, 0)).2

def pathSplitTime : List (Bool × ℝ) → List (Bool × ℝ) → ℝ
  | [], ys => (ys.map Prod.snd).sum
  | xs, [] => (xs.map Prod.snd).sum
  | x :: xs, y :: ys =>
      if x.1 = y.1 then pathSplitTime xs ys
      else x.2 + y.2 + (xs.map Prod.snd).sum + (ys.map Prod.snd).sum

def Tree.distance {k : ℕ} (t : Tree k) (i j : Fin k) : ℝ :=
  pathSplitTime ((t.route i).getD []) ((t.route j).getD [])

def branchWeight {A : Type} [Fintype A] [DecidableEq A] {k : ℕ}
    (p : Parameters A) (clean : Bool) (t : Tree k)
    (s : ℝ) (x y : Word A) : ℝ :=
  match t with
  | .leaf _ =>
      if clean then emptyBlock p s ^ x.length * immortalBlock p s y
      else edge p s x y
  | .branch _ _ _ _ => edge p s x y

def treeFromWord {A : Type} [Fintype A] [DecidableEq A] {k : ℕ}
    (p : Parameters A) (clock : ℝ) (clean : Bool) (w : LeafWords A k) :
    Tree k → Word A → ℝ
  | .leaf i, x => if x = w i then 1 else 0
  | .branch sl l sr r, x =>
      (∑' y : Word A, branchWeight p clean l (clock * sl) x y *
        treeFromWord p clock clean w l y) *
      (∑' y : Word A, branchWeight p clean r (clock * sr) x y *
        treeFromWord p clock clean w r y)

def zoneMass {A : Type} [Fintype A] [DecidableEq A] {k : ℕ}
    (t : Tree k) (p : Parameters A) (clock : ℝ) (w : LeafWords A k) : ℝ :=
  ∑' x : Word A, stationary p x * treeFromWord p clock false w t x

def cleanZoneProbability {A : Type} [Fintype A] [DecidableEq A] {k : ℕ}
    (t : Tree k) (p : Parameters A) (clock : ℝ) : ℝ :=
  ∑' w : LeafWords A k, ∑' x : Word A, stationary p x * treeFromWord p clock true w t x

def independentZone {A : Type} {k : ℕ}
    (p : Parameters A) (w : LeafWords A k) : ℝ :=
  ∏ i, stationary p (w i)

structure Zones (A : Type) where
  params : Fin 3 → Parameters A
  clock : Fin 3 → ℝ

def Zones.Valid {A : Type} [Fintype A] (m : Zones A) : Prop :=
  (∀ j, (m.params j).Valid) ∧ (∀ j, 0 < m.clock j)

abbrev SegmentedWords (A : Type) (k : ℕ) := Fin 3 → LeafWords A k

def segmentedMass {A : Type} [Fintype A] [DecidableEq A] {k : ℕ}
    (t : Tree k) (m : Zones A) (w : SegmentedWords A k) : ℝ :=
  ∏ j, zoneMass t (m.params j) (m.clock j) (w j)

def localSegmentedMass {A : Type} [Fintype A] [DecidableEq A] {k : ℕ}
    (t : Tree k) (m : Zones A) (w : SegmentedWords A k) : ℝ :=
  independentZone (m.params 0) (w 0) *
    zoneMass t (m.params 1) (m.clock 1) (w 1) *
    independentZone (m.params 2) (w 2)

def concatZones {A : Type} {k : ℕ} (w : SegmentedWords A k) : LeafWords A k :=
  fun i => w 0 i ++ w 1 i ++ w 2 i

def pushforward {X Y : Type} [DecidableEq Y]
    (f : X → Y) (p : Law X) (y : Y) : ℝ :=
  ∑' x : X, if f x = y then p x else 0

def rawMass {A : Type} [Fintype A] [DecidableEq A] {k : ℕ}
    (t : Tree k) (m : Zones A) : Law (LeafWords A k) :=
  pushforward concatZones (segmentedMass t m)

def rawLocalMass {A : Type} [Fintype A] [DecidableEq A] {k : ℕ}
    (t : Tree k) (m : Zones A) : Law (LeafWords A k) :=
  pushforward concatZones (localSegmentedMass t m)

def withBoundary {A : Type} {k : ℕ} (w : SegmentedWords A k) :
    LeafWords A k × ((Fin k → ℕ) × (Fin k → ℕ)) :=
  (concatZones w, fun i => (w 0 i).length, fun i => (w 0 i).length + (w 1 i).length)

abbrev Prefix {A : Type} {k : ℕ} (w : LeafWords A k) :=
  (i : Fin k) → Fin ((w i).length + 1)

def splitWeight {A : Type} [Fintype A] [DecidableEq A] {k : ℕ}
    (t : Tree k) (m : Zones A) (w : LeafWords A k) (a b : Prefix w) : ℝ :=
  if ∀ i, a i ≤ b i then
    zoneMass t (m.params 0) (m.clock 0) (fun i => (w i).take (a i).val) *
    zoneMass t (m.params 1) (m.clock 1)
      (fun i => ((w i).drop (a i).val).take ((b i).val - (a i).val)) *
    zoneMass t (m.params 2) (m.clock 2) (fun i => (w i).drop (b i).val)
  else 0

abbrev Column (A : Type) (k : ℕ) := Fin k → Option A

structure ZonedHMM (A : Type) (k : ℕ) where
  states : ℕ
  first : Fin states
  phase : Fin states → Fin 3
  step : Fin states → Fin states → Column A k → ℝ
  finish : Fin states → ℝ

def ZonedHMM.Ordered {A : Type} {k : ℕ} (h : ZonedHMM A k) : Prop :=
  h.phase h.first = 0 ∧
  (∀ x, 0 ≤ h.finish x ∧ (h.finish x > 0 → h.phase x = 2)) ∧
  (∀ x y c, 0 ≤ h.step x y c ∧
    (h.step x y c > 0 →
      h.phase x ≤ h.phase y ∧ (h.phase y).val ≤ (h.phase x).val + 1 ∧
      (h.phase x ≠ h.phase y → ∀ i, c i = none)))

def ZonedHMM.pathWeight {A : Type} {k : ℕ} (h : ZonedHMM A k) :
    Fin h.states → List (Fin h.states × Column A k) → ℝ
  | x, [] => h.finish x
  | x, (y,c) :: tail => h.step x y c * h.pathWeight y tail

def ZonedHMM.pathWords {A : Type} {k : ℕ} (h : ZonedHMM A k)
    (path : List (Fin h.states × Column A k)) (phase : Fin 3) : LeafWords A k :=
  fun i => path.filterMap fun (x,c) => if h.phase x = phase then c i else none

def ZonedHMM.splitPathMass {A : Type} [DecidableEq A] {k : ℕ} (h : ZonedHMM A k)
    (w : LeafWords A k) (a b : Prefix w) : ℝ :=
  ∑' path : List (Fin h.states × Column A k),
    let parts := h.pathWords path
    if concatZones parts = w ∧
      (∀ i, (parts 0 i).length = (a i).val) ∧
      (∀ i, (parts 0 i).length + (parts 1 i).length = (b i).val)
    then h.pathWeight h.first path else 0

def ZonedHMM.rawPathMass {A : Type} [DecidableEq A] {k : ℕ}
    (h : ZonedHMM A k) (w : LeafWords A k) : ℝ :=
  ∑' path : List (Fin h.states × Column A k),
    if concatZones (h.pathWords path) = w then h.pathWeight h.first path else 0

def tv {X : Type} (p q : Law X) : ℝ :=
  (∑' x : X, |p x - q x|) / 2

def flankBound {A : Type} {k : ℕ}
    (t : Tree k) (p : Parameters A) (clock : ℝ) : ℝ :=
  ∑ i, (1 - (1 - rho p * decay p (clock * t.pendant i)) ^ 2)

def flankFirstMomentBound {A : Type} {k : ℕ}
    (t : Tree k) (p : Parameters A) (clock : ℝ) : ℝ :=
  ∑ i, rho p * decay p (clock * t.pendant i)

def pairMass {A : Type} [DecidableEq A] {k : ℕ}
    (i j : Fin k) (p : Law (LeafWords A k)) : Law (Word A × Word A) :=
  pushforward (fun w => (w i, w j)) p

def wordMarginal {A : Type} [DecidableEq A] {k : ℕ}
    (i : Fin k) (p : Law (LeafWords A k)) : Law (Word A) :=
  pushforward (fun w => w i) p

def productWords {A : Type} (p q : Law (Word A)) :
    Law (Word A × Word A) := fun x => p x.1 * q x.2

def lengthPGF {A : Type} (p : Law (Word A × Word A)) (u v : ℝ) : ℝ :=
  ∑' x, p x * u ^ x.1.length * v ^ x.2.length

def dependenceBound (r z : ℝ) : ℝ :=
  r * z / ((1 + r)^2 * ((1 + r)^2 - r*z))

def setMean {A : Type} (p : Parameters A) (n : ℝ) : Parameters A :=
  {p with birth := n / (n+1), death := 1}

def growingN (n : ℕ) : ℝ := (n : ℝ) + 3
def growingCoreMean (n : ℕ) : ℝ := (Real.log (growingN n))^2
def growingFastClock (n : ℕ) : ℝ :=
  (growingN n + 1) * Real.log (Real.log (growingN n))
def growingCoreClock (n : ℕ) : ℝ := 1 / (growingCoreMean n)^2

def growingZones {A : Type} (p : Parameters A) (n : ℕ) : Zones A :=
  { params := fun j => setMean p (if j = 1 then growingCoreMean n else growingN n)
    clock := fun j => if j = 1 then growingCoreClock n else growingFastClock n }

def collision {A : Type} [Fintype A] (p : Parameters A) : ℝ :=
  ∑ a, (p.pi a)^2

def threshold {A : Type} [Fintype A] (p : Parameters A) (n : ℕ) : ℕ :=
  ⌈3 * Real.log (growingN n) / (-Real.log (collision p))⌉₊

def sharedSubstring {A : Type} (h : ℕ) (x : Word A × Word A) : Prop :=
  ∃ u v : ℕ, u + h ≤ x.1.length ∧ v + h ≤ x.2.length ∧
    (x.1.drop u).take h = (x.2.drop v).take h

def substringMass {A : Type} (h : ℕ) (p : Law (Word A × Word A)) : ℝ := by
  classical
  exact ∑' x, if sharedSubstring h x then p x else 0

end
end FastFlank
-- END SHARED DEFINITIONS

namespace FastFlankChallenge

open FastFlank
open scoped BigOperators

/-- Theorem 1, equation (1) and joint boundary weights. -/
theorem splitLikelihood
    {A : Type} [Fintype A] [DecidableEq A] {k : ℕ}
    (t : Tree k) (m : Zones A) (ht : t.Valid) (hm : m.Valid)
    (w : LeafWords A k) :
    rawMass t m w = ∑ a : Prefix w, ∑ b : Prefix w, splitWeight t m w a b := by
  sorry

/-- Theorem 1, finite three-copy machine and core boundary posteriors. -/
theorem connectorMarginals
    {A : Type} [Fintype A] [DecidableEq A] {k : ℕ}
    (t : Tree k) (m : Zones A) (ht : t.Valid) (hm : m.Valid) :
    ∃ h : ZonedHMM A k, h.Ordered ∧
      ∀ w : LeafWords A k, h.rawPathMass w = rawMass t m w ∧
        (∀ a b : Prefix w, h.splitPathMass w a b = splitWeight t m w a b) ∧
        (0 < rawMass t m w →
          (∀ a : Prefix w,
            (∑ b : Prefix w, h.splitPathMass w a b) / h.rawPathMass w =
              (∑ b : Prefix w, splitWeight t m w a b) / rawMass t m w) ∧
          (∀ b : Prefix w,
            (∑ a : Prefix w, h.splitPathMass w a b) / h.rawPathMass w =
              (∑ a : Prefix w, splitWeight t m w a b) / rawMass t m w)) := by
  sorry

/-- Theorem 2, segmented, unsegmented and boundary-marked total variation. -/
theorem independenceBound
    {A : Type} [Fintype A] [DecidableEq A] {k : ℕ}
    (t : Tree k) (m : Zones A) (ht : t.Valid) (hm : m.Valid) :
    let bound := flankBound t (m.params 0) (m.clock 0) +
      flankBound t (m.params 2) (m.clock 2)
    tv (segmentedMass t m) (localSegmentedMass t m) ≤ bound ∧
      tv (rawMass t m) (rawLocalMass t m) ≤ bound ∧
      tv (pushforward withBoundary (segmentedMass t m))
        (pushforward withBoundary (localSegmentedMass t m)) ≤ bound ∧
      bound ≤ 2 * (flankFirstMomentBound t (m.params 0) (m.clock 0) +
        flankFirstMomentBound t (m.params 2) (m.clock 2)) := by
  sorry

/-- Theorem 2, probability of a pendant edge retaining a mortal family. -/
theorem inheritedFlankProbability
    {A : Type} [Fintype A] [DecidableEq A] {k : ℕ}
    (t : Tree k) (m : Zones A) (ht : t.Valid) (hm : m.Valid) :
    1 - cleanZoneProbability t (m.params 0) (m.clock 0) *
        cleanZoneProbability t (m.params 2) (m.clock 2) ≤
      flankFirstMomentBound t (m.params 0) (m.clock 0) +
        flankFirstMomentBound t (m.params 2) (m.clock 2) := by
  sorry

/-- Lemma 1, stationary pair length generating function. -/
theorem pairLengthPGF
    {A : Type} [Fintype A] [DecidableEq A] {k : ℕ}
    (t : Tree k) (p : Parameters A) (c u v : ℝ) (i j : Fin k)
    (ht : t.Valid) (hp : p.Valid) (hc : 0 < c) (hij : i ≠ j)
    (hu : u ∈ Set.Icc (0 : ℝ) 1) (hv : v ∈ Set.Icc (0 : ℝ) 1) :
    lengthPGF (pairMass i j (zoneMass t p c)) u v =
      (1-rho p)^2 / ((1-rho p*u)*(1-rho p*v) -
        rho p * decay p (c*t.distance i j)*(1-u)*(1-v)) := by
  sorry

/-- Theorem 3, explicit lower bound on the distance to independence. -/
theorem pairDependenceBound
    {A : Type} [Fintype A] [DecidableEq A] {k : ℕ}
    (t : Tree k) (p : Parameters A) (c : ℝ) (i j : Fin k)
    (ht : t.Valid) (hp : p.Valid) (hc : 0 < c) (hij : i ≠ j) :
    dependenceBound (rho p) (decay p (c*t.distance i j)) ≤
      tv (pairMass i j (zoneMass t p c)) (productWords (stationary p) (stationary p)) := by
  sorry

/-- Theorem 3, exact asymptotic growth scale of the fast clock. -/
theorem longFlankCriterion
    {A : Type} [Fintype A] [DecidableEq A] {k : ℕ}
    (t : Tree k) (p : Parameters A) (c : ℕ → ℝ)
    (ht : t.Valid) (hp : p.Valid) (hc : ∀ n, 0 < c n) :
    Filter.Tendsto (fun n : ℕ =>
      let pₙ := setMean p (n : ℝ)
      tv (zoneMass t pₙ (c n)) (independentZone pₙ)) Filter.atTop (nhds 0) ↔
      Filter.Tendsto (fun n : ℕ => c n / ((n : ℝ) + 1)) Filter.atTop Filter.atTop := by
  sorry

/-- Theorem 3, sufficient finite fast clock for a fixed tolerance. -/
theorem fastClockTolerance
    {A : Type} [Fintype A] [DecidableEq A] {k : ℕ}
    (t : Tree k) (p : Parameters A) (n d c e : ℝ)
    (ht : t.Valid) (hp : p.Valid) (hn : 0 < n)
    (hd : 0 < d) (hpendant : ∀ i, d ≤ t.pendant i)
    (he₀ : 0 < e) (he₁ : e < 1)
    (hc : (n+1) * Real.log (2 * (k : ℝ) / e) / d ≤ c) :
    tv (zoneMass t (setMean p n) c) (independentZone (setMean p n)) ≤ e := by
  sorry

/-- Theorem 4, substring discrimination and asymptotic flank independence. -/
theorem observableSeparation
    {A : Type} [Fintype A] [DecidableEq A] {k : ℕ}
    (t : Tree k) (p : Parameters A) (i j : Fin k)
    (ht : t.Valid) (hp : p.Valid) (hij : i ≠ j)
    (hletters : ∃ a b : A, a ≠ b ∧ 0 < p.pi a ∧ 0 < p.pi b) :
    Filter.Tendsto (fun n : ℕ =>
      substringMass (threshold p n) (pairMass i j (rawMass t (growingZones p n))))
      Filter.atTop (nhds 1) ∧
    Filter.Tendsto (fun n : ℕ =>
      let pm := rawMass t (growingZones p n)
      substringMass (threshold p n) (productWords (wordMarginal i pm) (wordMarginal j pm)))
      Filter.atTop (nhds 0) ∧
    Filter.Tendsto (fun n : ℕ =>
      let q := setMean p (growingN n)
      let f := zoneMass t q (growingFastClock n)
      let g := independentZone q
      tv (fun x : LeafWords A k × LeafWords A k => f x.1 * f x.2)
        (fun x : LeafWords A k × LeafWords A k => g x.1 * g x.2))
      Filter.atTop (nhds 0) := by
  sorry

end FastFlankChallenge
