module

public import Mathlib

/-! The persistent two-track scaffold with true TKF91 spacer births.
Some finite-edge TKF91 definitions adapt Formal Phylogenetics commit
39482fe6bed2434168a97ae635dd5b6b52491853, Apache-2.0.
-/

@[expose] public section

-- BEGIN SHARED DEFINITIONS
namespace TreeHMMSpacers

noncomputable section
open scoped BigOperators

abbrev Word (A : Type) := List A

structure Parameters (A : Type) where
  birth : ℝ
  death : ℝ
  pi : A → ℝ
  generator : A → A → ℝ

def Parameters.Valid {A : Type} [Fintype A] (p : Parameters A) : Prop :=
  0 < p.birth ∧ p.birth < p.death ∧
  (∀ a, 0 ≤ p.pi a) ∧ (∑ a, p.pi a) = 1 ∧
  (∀ a b, a ≠ b → 0 ≤ p.generator a b) ∧
  (∀ a, (∑ b, p.generator a b) = 0) ∧
  (∀ a b, p.pi a * p.generator a b = p.pi b * p.generator b a)

def rho {A : Type} (p : Parameters A) : ℝ := p.birth / p.death

def decay {A : Type} (p : Parameters A) (s : ℝ) : ℝ :=
  Real.exp (-(p.death - p.birth) * s)

def emptyBlock {A : Type} (p : Parameters A) (s : ℝ) : ℝ :=
  (1 - decay p s) / (1 - rho p * decay p s)

def letterMass {A : Type} (p : Parameters A) (w : Word A) : ℝ :=
  (w.map p.pi).prod

def stationary {A : Type} (p : Parameters A) (w : Word A) : ℝ :=
  (1 - rho p) * rho p ^ w.length * letterMass p w

def subst {A : Type} [Fintype A] [DecidableEq A]
    (p : Parameters A) (s : ℝ) (a b : A) : ℝ :=
  ∑' n : ℕ, (s ^ n / (n.factorial : ℝ)) * ((p.generator : Matrix A A ℝ)^n) a b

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


def finiteStep {X : Type} [Fintype X] [DecidableEq X]
    (q : Matrix X X ℝ) (s : ℝ) (a b : X) : ℝ :=
  ∑' n : ℕ, (s^n / (n.factorial : ℝ)) * (q^n) a b

structure FiniteProcess (X : Type) where
  pi : X → ℝ
  generator : X → X → ℝ

def FiniteProcess.Valid {X : Type} [Fintype X] (d : FiniteProcess X) : Prop :=
  (∀ a, 0 ≤ d.pi a) ∧ (∑ a, d.pi a) = 1 ∧
  (∀ a b, a ≠ b → 0 ≤ d.generator a b) ∧
  (∀ a, (∑ b, d.generator a b) = 0) ∧
  ∀ a b, d.pi a * d.generator a b = d.pi b * d.generator b a

structure ColumnClass (A : Type) where
  matchSignal : FiniteProcess Bool
  deleteSignal : FiniteProcess Bool
  residue : FiniteProcess A
  spacer : Parameters A

def ColumnClass.Valid {A : Type} [Fintype A] (c : ColumnClass A) : Prop :=
  c.matchSignal.Valid ∧ c.deleteSignal.Valid ∧ c.residue.Valid ∧ c.spacer.Valid

inductive LengthPrior
  | fixed : ℕ → LengthPrior
  | geometric : ℝ → LengthPrior

def LengthPrior.Valid : LengthPrior → Prop
  | .fixed _ => True
  | .geometric q => 0 < q ∧ q < 1

def LengthPrior.mass : LengthPrior → ℕ → ℝ
  | .fixed n, k => if n = k then 1 else 0
  | .geometric q, k => (1-q)*q^k

structure Model (A C : Type) where
  length : LengthPrior
  initial : C → ℝ
  transition : C → C → ℝ
  column : C → ColumnClass A
  leading : Parameters A

def Model.Valid {A C : Type} [Fintype A] [Fintype C] (m : Model A C) : Prop :=
  m.length.Valid ∧ (∀ c, 0 ≤ m.initial c) ∧ (∑ c, m.initial c) = 1 ∧
  (∀ c d, 0 ≤ m.transition c d) ∧ (∀ c, (∑ d, m.transition c d) = 1) ∧
  (∀ c, (m.column c).Valid) ∧ m.leading.Valid

structure Frame (A : Type) (n : ℕ) where
  matchSignal : Fin n → Bool
  deleteSignal : Fin n → Bool
  residue : Fin n → A
  spacer : Fin (n+1) → Word A

abbrev Configuration (A C : Type) := Σ n : ℕ, (Fin n → C) × Frame A n

abbrev TaggedWord (A C : Type) := List (A × Option C)
abbrev LeafWords (A : Type) (k : ℕ) := Fin k → Word A
abbrev TaggedLeaves (A C : Type) (k : ℕ) := Fin k → TaggedWord A C

def tagSpacer {A C : Type} (w : Word A) : TaggedWord A C :=
  w.map (fun a => (a,none))

def taggedRoute {A C : Type} :
    Bool → List (Bool × Bool × A × C × Word A) → TaggedWord A C
  | _, [] => []
  | r, (matchBit, deleteBit, a, c, gap) :: tail =>
      (if r then [(a,some c)] else []) ++ tagSpacer gap ++
        taggedRoute (if (if r then matchBit else deleteBit) then !r else r) tail

def taggedReadout {A C : Type} (x : Configuration A C) : TaggedWord A C :=
  let classes := x.2.1
  let f := x.2.2
  tagSpacer (f.spacer 0) ++
    taggedRoute true (List.ofFn (fun j =>
      (f.matchSignal j, f.deleteSignal j, f.residue j, classes j, f.spacer j.succ)))

def readout {A C : Type} (x : Configuration A C) : Word A :=
  (taggedReadout x).map Prod.fst

def transitions {C : Type} (p : C → C → ℝ) : C → List C → ℝ
  | _, [] => 1
  | x, y :: tail => p x y * transitions p y tail

def classMass {A C : Type} (m : Model A C) : List C → ℝ
  | [] => 1
  | c :: tail => m.initial c * transitions m.transition c tail

def spacerParameters {A C : Type} (m : Model A C) {n : ℕ}
    (classes : Fin n → C) (j : Fin (n+1)) : Parameters A :=
  if j.val = 0 then m.leading
  else match (List.ofFn classes)[j.val-1]? with
    | some c => (m.column c).spacer
    | none => m.leading

def frameStationary {A C : Type} {n : ℕ}
    (m : Model A C) (classes : Fin n → C) (x : Frame A n) : ℝ :=
  (∏ j, let d := m.column (classes j)
    d.matchSignal.pi (x.matchSignal j) * d.deleteSignal.pi (x.deleteSignal j) *
      d.residue.pi (x.residue j)) *
  ∏ j, stationary (spacerParameters m classes j) (x.spacer j)

def configurationStationary {A C : Type} (m : Model A C)
    (x : Configuration A C) : ℝ :=
  m.length.mass x.1 * classMass m (List.ofFn x.2.1) *
    frameStationary m x.2.1 x.2.2

def frameStep {A C : Type} [Fintype A] [DecidableEq A] {n : ℕ}
    (m : Model A C) (classes : Fin n → C) (s : ℝ) (x y : Frame A n) : ℝ :=
  (∏ j, let d := m.column (classes j)
    finiteStep d.matchSignal.generator s (x.matchSignal j) (y.matchSignal j) *
    finiteStep d.deleteSignal.generator s (x.deleteSignal j) (y.deleteSignal j) *
    finiteStep d.residue.generator s (x.residue j) (y.residue j)) *
  ∏ j, edge (spacerParameters m classes j) s (x.spacer j) (y.spacer j)

def configurationStep {A C : Type} [Fintype A] [DecidableEq A] [DecidableEq C]
    (m : Model A C) (s : ℝ) (x y : Configuration A C) : ℝ :=
  if h : y.1 = x.1 then
    let y' : (Fin x.1 → C) × Frame A x.1 := h ▸ y.2
    if x.2.1 = y'.1 then frameStep m x.2.1 s x.2.2 y'.2 else 0
  else 0

def normalized {X : Type} (p : X → ℝ) : Prop :=
  (∀ x, 0 ≤ p x) ∧ Summable p ∧ (∑' x, p x) = 1

def reversible {X : Type} (p : X → ℝ) (k : X → X → ℝ) : Prop :=
  ∀ x y, p x * k x y = p y * k y x

def compose {X : Type} (u v : X → X → ℝ) (x z : X) : ℝ :=
  ∑' y, u x y * v y z

def columnLikelihood {S : Type} [Fintype S] [DecidableEq S] {k : ℕ}
    (p : FiniteProcess S) (evidence : Fin k → Option S) : Tree k → S → ℝ
  | .leaf i, x => match evidence i with
      | none => 1
      | some a => if a = x then 1 else 0
  | .branch d l e r, x =>
      (∑ y, finiteStep p.generator d x y * columnLikelihood p evidence l y) *
      (∑ y, finiteStep p.generator e x y * columnLikelihood p evidence r y)

def columnMarginal {S : Type} [Fintype S] [DecidableEq S] {k : ℕ}
    (p : FiniteProcess S) (evidence : Fin k → Option S) (t : Tree k) : ℝ :=
  ∑ x, p.pi x * columnLikelihood p evidence t x

def scaffoldEmission {A : Type} [Fintype A] [DecidableEq A] {k : ℕ}
    (d : ColumnClass A) (t : Tree k) (r r' : Fin k → Bool)
    (y : Fin k → Option A) : ℝ :=
  if ∀ i, (y i).isSome = r i then
    columnMarginal d.matchSignal (fun i => if r i then some (r i != r' i) else none) t *
    columnMarginal d.deleteSignal (fun i => if r i then none else some (r i != r' i)) t *
    columnMarginal d.residue y t
  else 0

def subtreeMass {S R : Type} [DecidableEq R] {k : ℕ}
    (kernel : ℝ → S → S → ℝ) (obs : S → R) (evidence : Fin k → R) :
    Tree k → S → ℝ
  | .leaf i, x => if obs x = evidence i then 1 else 0
  | .branch d l e r, x =>
      (∑' y : S, kernel d x y * subtreeMass kernel obs evidence l y) *
      (∑' y : S, kernel e x y * subtreeMass kernel obs evidence r y)

def augmentedLeafMass {A C R : Type} [Fintype A] [DecidableEq A] [DecidableEq C]
    [DecidableEq R] {k : ℕ} (m : Model A C) (t : Tree k)
    (obs : Configuration A C → R) (evidence : Fin k → R) : ℝ :=
  ∑' x : Configuration A C,
    configurationStationary m x * subtreeMass (configurationStep m) obs evidence t x

def spacerOnlyLeafMass {A : Type} [Fintype A] [DecidableEq A] {k : ℕ}
    (p : Parameters A) (t : Tree k) (w : LeafWords A k) : ℝ :=
  ∑' x : Word A, stationary p x * subtreeMass (edge p) id w t x

structure LeafHMM (A C : Type) (k : ℕ) where
  states : ℕ
  begin : Fin states
  transition : Fin states → Fin states → (Fin k → Option (A × Option C)) → ℝ
  stop : Fin states → ℝ

abbrev Path {A C : Type} {k : ℕ} (h : LeafHMM A C k) :=
  List (Fin h.states × (Fin k → Option (A × Option C)))

def LeafHMM.pathWeight {A C : Type} {k : ℕ} (h : LeafHMM A C k) :
    Fin h.states → Path h → ℝ
  | q, [] => h.stop q
  | q, (r,c) :: tail => h.transition q r c * h.pathWeight r tail

def LeafHMM.pathWords {A C : Type} {k : ℕ} {h : LeafHMM A C k}
    (p : Path h) : TaggedLeaves A C k := fun i => p.filterMap (fun x => x.2 i)

def LeafHMM.silent {A C : Type} {k : ℕ} (h : LeafHMM A C k) :
    Matrix (Fin h.states) (Fin h.states) ℝ := fun q r => h.transition q r (fun _ => none)

def LeafHMM.Matches {A C : Type} [Fintype A] [DecidableEq A] [DecidableEq C]
    {k : ℕ} (h : LeafHMM A C k) (m : Model A C) (t : Tree k) : Prop :=
  (∀ q r e, 0 ≤ h.transition q r e) ∧ (∀ q, 0 ≤ h.stop q) ∧
  (∀ q r, Filter.Tendsto (fun n : ℕ => (h.silent^n) q r) Filter.atTop (nhds 0)) ∧
  (∀ w : TaggedLeaves A C k,
    (∑' p : Path h, if LeafHMM.pathWords p = w then h.pathWeight h.begin p else 0) =
      augmentedLeafMass m t taggedReadout w) ∧
  ∀ w : LeafWords A k,
    (∑' p : Path h,
      if (fun i => (LeafHMM.pathWords p i).map Prod.fst) = w then
        h.pathWeight h.begin p else 0) = augmentedLeafMass m t readout w

def pushforward {S R : Type} [DecidableEq R]
    (obs : S → R) (p : S → ℝ) (r : R) : ℝ :=
  ∑' x : S, if obs x = r then p x else 0

def applyKernel {S : Type} (p : S → S → ℝ) (f : S → ℝ) (x : S) : ℝ :=
  ∑' y, p x y * f y

def observeProjection {S R : Type} [DecidableEq R]
    (obs : S → R) (p f : S → ℝ) (x : S) : ℝ :=
  pushforward obs (fun y => p y * f y) (obs x) / pushforward obs p (obs x)

def observedTransition {S R : Type} [DecidableEq R]
    (obs : S → R) (p : S → ℝ) (k : S → S → ℝ) (r s : R) : ℝ :=
  pushforward obs (fun x => p x * pushforward obs (k x) s) r / pushforward obs p r

def inner {S : Type} (p f g : S → ℝ) : ℝ := ∑' x, p x * f x * g x

def observable {S R : Type} (obs : S → R) (p f : S → ℝ) : Prop :=
  ∀ x y, 0 < p x → 0 < p y → obs x = obs y → f x = f y

def rawStep {A C : Type} [Fintype A] [DecidableEq A] [DecidableEq C]
    (m : Model A C) (s : ℝ) : Word A → Word A → ℝ :=
  observedTransition readout (configurationStationary m) (configurationStep m s)

def evidenceAt {S : Type} {k : ℕ} (step : ℝ → S → S → ℝ)
    (observation : Fin k → S → ℝ) : Tree k → S → ℝ
  | .leaf i, x => observation i x
  | .branch d l e r, x =>
      (∑' y, step d x y * evidenceAt step observation l y) *
      (∑' y, step e x y * evidenceAt step observation r y)

def evidenceTreeMass {S : Type} {k : ℕ} (p : S → ℝ) (step : ℝ → S → S → ℝ)
    (t : Tree k) (observation : Fin k → S → ℝ) : ℝ :=
  ∑' x, p x * evidenceAt step observation t x

end
end TreeHMMSpacers
-- END SHARED DEFINITIONS

namespace TreeHMMSpacersChallenge

open TreeHMMSpacers
open scoped BigOperators

/-- Theorem 1, normalization, reversibility and edge-time additivity. -/
theorem augmentedKernel
    {A C : Type} [Fintype A] [Fintype C] [DecidableEq A] [DecidableEq C]
    (m : Model A C) (hm : m.Valid) :
    normalized (configurationStationary m) ∧
    (∀ s ≥ 0, (∀ x, normalized (configurationStep m s x)) ∧
      reversible (configurationStationary m) (configurationStep m s)) ∧
    (∀ s t : ℝ, 0 ≤ s → 0 ≤ t → configurationStep m (s+t) =
      compose (configurationStep m s) (configurationStep m t)) := by
  sorry

/-- Theorem 1, the zero-length scaffold reduces to the leading TKF91 spacer. -/
theorem zeroScaffold
    {A C : Type} [Fintype A] [Fintype C] [DecidableEq A] [DecidableEq C]
    {k : ℕ} (m : Model A C) (t : Tree k)
    (hm : m.Valid) (ht : t.Valid) (hzero : m.length = LengthPrior.fixed 0)
    (w : LeafWords A k) :
    augmentedLeafMass m t readout w = spacerOnlyLeafMass m.leading t w := by
  sorry

/-- Theorem 1, empty spacers remain empty at zero birth rate. -/
theorem noSpacerBirths
    {A : Type} [Fintype A] [DecidableEq A] (p : Parameters A)
    (t : ℝ) (y : Word A)
    (hb : p.birth = 0) (hd : 0 < p.death) (ht : 0 ≤ t) :
    edge p t [] y = if y = [] then 1 else 0 := by
  sorry

/-- Theorem 2, finite leaf machine, silent closure, and raw and classified likelihoods. -/
theorem finiteLeafHMM
    {A C : Type} [Fintype A] [Fintype C] [DecidableEq A] [DecidableEq C]
    {k : ℕ} (m : Model A C) (t : Tree k) (hm : m.Valid) (ht : t.Valid) :
    ∃ h : LeafHMM A C k, h.Matches m t := by
  sorry

/-- Equation (1), factorization over the two signal rows and residue process. -/
theorem scaffoldFactor
    {A : Type} [Fintype A] [DecidableEq A] {k : ℕ}
    (c : ColumnClass A) (t : Tree k) (r r' : Fin k → Bool)
    (y : Fin k → Option A) (hc : c.Valid) (ht : t.Valid) :
    let atom : (Bool × Bool × A) → ℝ := fun (b,d,a) =>
      c.matchSignal.pi b * c.deleteSignal.pi d * c.residue.pi a
    let step : ℝ → (Bool × Bool × A) → (Bool × Bool × A) → ℝ :=
      fun s (b,d,a) (b',d',a') =>
        finiteStep c.matchSignal.generator s b b' *
        finiteStep c.deleteSignal.generator s d d' *
        finiteStep c.residue.generator s a a'
    let leafObs : (Bool × Bool × A) → Bool → Bool × Option A :=
      fun (b,d,a) track =>
        (if (if track then b else d) then !track else track, if track then some a else none)
    scaffoldEmission c t r r' y =
      evidenceTreeMass atom step t (fun i x => if leafObs x (r i) = (r' i,y i) then 1 else 0) := by
  sorry

/-- Lemma 1, stationary compression of a reversible transition. -/
theorem compressionIdentity
    {S R : Type} [Countable S] [DecidableEq R] (obs : S → R)
    (p : S → ℝ) (step : S → S → ℝ) (g : R → ℝ)
    (hp : normalized p) (hs : ∀ x, normalized (step x)) (hr : reversible p step)
    (hg : Summable (fun x => p x * (g (obs x))^2)) :
    let f : S → ℝ := g ∘ obs
    let compressed := observedTransition obs p step
    let direct := observedTransition obs p (compose step step)
    let residual : S → ℝ := fun x =>
      applyKernel step f x - observeProjection obs p (applyKernel step f) x
    inner p f (fun x => applyKernel direct g (obs x) -
      applyKernel (compose compressed compressed) g (obs x)) =
      inner p residual residual := by
  sorry

/-- Theorem 3, stationary raw-word nonadditivity at small positive times. -/
theorem observedNonadditivity
    {A C : Type} [Fintype A] [Fintype C] [DecidableEq A] [DecidableEq C]
    (m : Model A C) (c d : C) (a b : A)
    (hm : m.Valid) (hm₂ : 0 < m.length.mass 2)
    (hcd : 0 < m.initial c * m.transition c d) (hab : a ≠ b)
    (ha₁ : 0 < (m.column c).residue.pi a) (ha₂ : 0 < (m.column d).residue.pi a)
    (hb₂ : 0 < (m.column d).residue.pi b)
    (hflip₁ : 0 < (m.column c).matchSignal.generator true false)
    (hflip₂ : 0 < (m.column c).matchSignal.generator false true) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ s : ℝ, 0 < s → s < ε →
      rawStep m (2*s) ≠ compose (rawStep m s) (rawStep m s) := by
  sorry

end TreeHMMSpacersChallenge
