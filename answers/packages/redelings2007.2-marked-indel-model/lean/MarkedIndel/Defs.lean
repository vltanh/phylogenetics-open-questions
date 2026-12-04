import Mathlib

open scoped BigOperators

namespace MarkedIndel

noncomputable section

structure Position (A : Type*) where
  symbol : A
  origin : ℕ
  birth : ℕ

abbrev Row (A : Type*) := List (List (Position A))
abbrev Tableau (A : Type*) := List (Row A)

def positions {A : Type*} (state : Tableau A) : List (Position A) :=
  (state.flatten).flatten

def visible {A : Type*} (state : Tableau A) : List (List (List A)) :=
  state.map (fun row => row.map (fun zone => zone.map Position.symbol))

def shares {A : Type*} (mark : Position A → ℕ) (state : Tableau A) (i j : ℕ) : Prop :=
  match (positions state)[i]?, (positions state)[j]? with
  | some p, some q => mark p = mark q
  | _, _ => False

def SameAnnotation {A : Type*} (x y : Tableau A) : Prop :=
  visible x = visible y ∧
  (∀ i j, shares Position.origin x i j ↔ shares Position.origin y i j) ∧
  (∀ i j, shares Position.birth x i j ↔ shares Position.birth y i j)

def modify {A : Type*} (f : A → A) : ℕ → List A → List A
  | _, [] => []
  | 0, a :: tail => f a :: tail
  | n+1, a :: tail => a :: modify f n tail

def replaceRange {A : Type*} (start count : ℕ) (new : List A) (old : List A) : List A :=
  old.take start ++ new ++ old.drop (start + count)

inductive Edit (A : Type*) where
  | replace (z i : ℕ) (a : A)
  | erase (z i count : ℕ)
  | fresh (z i : ℕ) (letters : List A)
  | copy (z gap source first count : ℕ)
  | tandem (z first count : ℕ)

def newTag {A : Type*} (mark : Position A → ℕ) (state : Tableau A) : ℕ :=
  1 + ((positions state).map mark).foldl max 0

def sourceBlock {A : Type*} (row : Row A) (z i n : ℕ) : List (Position A) :=
  ((row[z]?.getD []).drop i).take n

def applyEdit {A : Type*} (i : ℕ) (edit : Edit A) (state : Tableau A) : Tableau A :=
  let h := newTag Position.origin state
  let b := newTag Position.birth state
  modify (fun row =>
    match edit with
    | .replace z j a =>
      modify (modify (fun p => { p with symbol := a }) j) z row
    | .erase z j n =>
      modify (replaceRange j n []) z row
    | .fresh z j letters =>
      let inserted := letters.zipIdx.map (fun (a, index) => ⟨a, h + index, b⟩)
      modify (replaceRange j 0 inserted) z row
    | .copy z gap source first count =>
      let inserted := (sourceBlock row source first count).map (fun p => { p with birth := b })
      modify (replaceRange gap 0 inserted) z row
    | .tandem z first count =>
      let inserted := (sourceBlock row z first count).map (fun p => { p with birth := b })
      modify (replaceRange (first + count) 0 inserted) z row) i state

def splitRow {A : Type*} (i : ℕ) (state : Tableau A) : Tableau A :=
  match state[i]? with
  | none => state
  | some row => replaceRange i 1 [row, row] state

def visibleQ {W : Type*} [Fintype W] [DecidableEq W]
    (mu : W → ℝ) (c : W → W → ℝ) (w v : W) : ℝ :=
  if w = v then -(∑ s ∈ Finset.univ.erase w, c w s / mu w)
  else c w v / mu w

def step {U V : Type*} [Fintype U] (weights : U → ℝ) (K : U → V → ℝ) (v : V) : ℝ :=
  ∑ u, weights u * K u v

def stepPow {U : Type*} [Fintype U]
    (K : U → U → ℝ) (weights : U → ℝ) : ℕ → U → ℝ
  | 0 => weights
  | n+1 => step (stepPow K weights n) K

def push {U V : Type*} [Fintype U] [DecidableEq V]
    (pr : U → V) (w : U → ℝ) (v : V) : ℝ :=
  ∑ u, if pr u = v then w u else 0

def runSteps {U : Type*} [Fintype U] (w : U → ℝ) (kernels : List (U → U → ℝ)) : U → ℝ :=
  kernels.foldl step w

def poissonPrefix (x : ℝ) (k : ℕ) : ℝ :=
  Real.exp (-x) * ∑ j ∈ Finset.range (k + 1), x^j / (j.factorial : ℝ)

def monoKernel {U : Type*} [Fintype U] [DecidableEq U]
    (K : U → U → ℝ) (u v : U) (n : ℕ) : ℝ :=
  stepPow K (fun x => if x = u then 1 else 0) n v

def uniformizationPrefix {U : Type*} [Fintype U] [DecidableEq U]
    (K : U → U → ℝ) (x : ℝ) (k : ℕ) (u v : U) : ℝ :=
  Real.exp (-x) * ∑ j ∈ Finset.range (k + 1), x^j / (j.factorial : ℝ) * monoKernel K u v j

inductive Toy
  | short
  | fresh
  | copied
  deriving DecidableEq, Fintype

def toyKernel (up down rho : ℝ) : Toy → Toy → ℝ
  | .short, .short => 1 - up
  | .short, .fresh => up * (1 - rho)
  | .short, .copied => up * rho
  | .fresh, .short => down
  | .fresh, .fresh => 1 - down
  | .fresh, .copied => 0
  | .copied, .short => down
  | .copied, .fresh => 0
  | .copied, .copied => 1 - down

def toyLaw (up down rho : ℝ) (n : ℕ) : Toy → ℝ :=
  stepPow (toyKernel up down rho) (fun t => if t = .short then 1 else 0) n

end

end MarkedIndel
