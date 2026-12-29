module

public import Mathlib

/-! The weighted posterior decoder chooses the highest-scoring path using
whole-column frequencies times the number of residues. The first theorem
bounds discrepancy from any reference path and both kinds of pair error.
The other targets give exact decoding with low scalar ESS and a poorly
mixed alignment marginal in a two-mode model on valid paths. -/

@[expose] public section

namespace Decoding

open scoped BigOperators

/-- Every column contains labelled residues, with their identities retained through gaps. -/
abbrev Alignment (X : Type) := List (Finset X)

structure Rows (X : Type) (n : ℕ) where
  row : X → Fin n
  position : X → ℕ
  unique : ∀ x y, row x = row y → position x = position y → x = y

def WellFormed {X : Type} [DecidableEq X] {n : ℕ}
    (rows : Rows X n) (A : Alignment X) : Prop :=
  (∀ r : X, (A.filter fun c => decide (r ∈ c)).length = 1) ∧
  (∀ c ∈ A, c.Nonempty ∧ ∀ x ∈ c, ∀ y ∈ c, rows.row x = rows.row y → x = y) ∧
  ∀ (pre mid post : Alignment X) (a b : Finset X),
    A = pre ++ (a :: (mid ++ (b :: post))) →
    ∀ x ∈ a, ∀ y ∈ b, rows.row x = rows.row y → rows.position x < rows.position y

def columnAt {X : Type} [DecidableEq X] (A : Alignment X) (x : X) : Finset X :=
  (A.find? fun c => decide (x ∈ c)).getD ∅

def «prefix» {X : Type} {n : ℕ} (rows : Rows X n) (pre : Alignment X) (i : Fin n) : ℕ :=
  (pre.map fun c => (c.filter fun x => rows.row x = i).card).sum

/-- The predecessor prefix and bare column specify the emitted-column vertex.
Adjacent vertices share the corresponding row-wise prefixes. -/
def SupportedPath {X : Type} [DecidableEq X] {n : ℕ} (rows : Rows X n)
    (samples : List (Alignment X)) (A : Alignment X) : Prop :=
  WellFormed rows A ∧
  ∀ (pre post : Alignment X) (c : Finset X), A = pre ++ (c :: post) →
    ∃ sample ∈ samples, ∃ before after : Alignment X,
      sample = before ++ (c :: after) ∧ «prefix» rows pre = «prefix» rows before

noncomputable def frequency {X : Type} [DecidableEq X] (samples : List (Alignment X))
    (c : Finset X) : ℝ :=
  ((samples.filter fun A => decide (c ∈ A)).length : ℝ) / samples.length

noncomputable def score {X : Type} [DecidableEq X] (samples : List (Alignment X))
    (A : Alignment X) : ℝ :=
  (A.map fun c => (c.card : ℝ) * frequency samples c).sum

def IsDecoder {X : Type} [DecidableEq X] {n : ℕ} (rows : Rows X n)
    (samples : List (Alignment X)) (A : Alignment X) : Prop :=
  SupportedPath rows samples A ∧
    ∀ B, SupportedPath rows samples B → score samples B ≤ score samples A

def mismatch {X : Type} [DecidableEq X] [Fintype X] (A B : Alignment X) : ℕ :=
  (Finset.univ.filter fun x => columnAt A x ≠ columnAt B x).card

noncomputable def risk {X : Type} [DecidableEq X] [Fintype X] (samples : List (Alignment X))
    (B : Alignment X) : ℝ :=
  ((samples.map fun A => (mismatch A B : ℝ)).sum : ℝ) / samples.length

noncomputable def modalGap {X : Type} [DecidableEq X] [Fintype X] (samples : List (Alignment X))
    (A : Alignment X) : ℝ :=
  (∑ x : X, samples.foldl (fun best B => max best (frequency samples (columnAt B x))) 0) -
    score samples A

noncomputable def unsupported {X : Type} [DecidableEq X] [Fintype X]
    (samples : List (Alignment X)) (B : Alignment X) (γ : ℝ) : ℕ := by
  classical
  exact (Finset.univ.filter fun x => frequency samples (columnAt B x) < 1/2 + γ).card

/-- Each unordered homology pair has two entries. -/
def homology {X : Type} [DecidableEq X] [Fintype X] (A : Alignment X) :
    Finset (X × X) :=
  Finset.univ.filter fun pair => pair.1 ≠ pair.2 ∧ pair.2 ∈ columnAt A pair.1

noncomputable def missingPairs {X : Type} [DecidableEq X] [Fintype X]
    (A B : Alignment X) : ℝ :=
  ((homology B \ homology A).card : ℝ) / 2

abbrev Dist (A : Type) := List (A × ℝ)

noncomputable def atom {A : Type} (a : A) : Dist A := [(a, 1)]

noncomputable def bind {A B : Type} (d : Dist A) (f : A → Dist B) : Dist B :=
  d.flatMap fun (a, w) => (f a).map fun (b, v) => (b, w*v)

noncomputable def mean {A : Type} (d : Dist A) (f : A → ℝ) : ℝ :=
  (d.map fun (a,w) => w * f a).sum

noncomputable def mass {A : Type} (d : Dist A) (P : A → Prop) : ℝ := by
  classical
  exact mean d fun a => if P a then 1 else 0

noncomputable def bernoulli (p : ℝ) : Dist Bool := [(true,p), (false, 1-p)]

noncomputable def step (δ : ℝ) (z : Bool) : Dist Bool := [(z, 1-δ), (!z, δ)]

noncomputable def modeLaw (δ : ℝ) : ℕ → Bool → Dist Bool
  | 0, z => atom z
  | k+1, z => bind (step δ z) (modeLaw δ k)

noncomputable def matchProb (z : Bool) : ℝ :=
  if z then 3/5 else 9/10

noncomputable def blockLaw (b : ℕ) (z : Bool) : Dist (Fin b → Bool) := by
  classical
  exact (Finset.univ : Finset (Fin b → Bool)).toList.map fun bits =>
    (bits, ∏ i : Fin b, if bits i then matchProb z else 1 - matchProb z)

noncomputable def traceLaw (b : ℕ) (δ : ℝ) :
    ℕ → Bool → Dist (List (Fin b → Bool))
  | 0, _ => atom []
  | m+1, z => bind (step δ z) fun next =>
      bind (blockLaw b next) fun bits =>
        bind (traceLaw b δ m next) fun more => atom (bits :: more)

def blockRows (b : ℕ) : Rows (Fin 2 × Fin b) 2 where
  row := Prod.fst
  position p := p.2.val
  unique x y h k := Prod.ext h (Fin.ext k)

def asAlignment {b : ℕ} (bits : Fin b → Bool) : Alignment (Fin 2 × Fin b) :=
  (List.ofFn fun i : Fin b =>
    let x : Fin 2 × Fin b := (0,i)
    let y : Fin 2 × Fin b := (1,i)
    if bits i then [{x,y}] else [{x}, {y}]).flatten

noncomputable def acf (δ : ℝ) (k : ℕ) : ℝ :=
  mean (bernoulli (1/2)) fun a =>
    mean (modeLaw δ k a) fun b => if a = b then 1 else -1

noncomputable def act (δ : ℝ) : ℝ := 1 + 2 * ∑' k : ℕ, acf δ (k+1)

noncomputable def ess (m : ℕ) (δ : ℝ) : ℝ := (m : ℝ) / act δ

noncomputable def nonstationaryAlignment (b m : ℕ) (δ : ℝ) :
    Dist (Fin b → Bool) :=
  bind (modeLaw δ m false) (blockLaw b)

noncomputable def stationaryAlignment (b : ℕ) : Dist (Fin b → Bool) :=
  bind (bernoulli (1/2)) (blockLaw b)

noncomputable def tv {A : Type} [DecidableEq A] [Fintype A] (p q : Dist A) : ℝ :=
  (∑ a : A, |mass p (· = a) - mass q (· = a)|) / 2

end Decoding

open Decoding

namespace DecodingChallenge

/-- Theorem 1. Bounds for residue discrepancies and both pair-error counts. -/
theorem traceCertificate {X : Type} [DecidableEq X] [Fintype X] {n : ℕ}
    (rows : Rows X n) (samples : List (Alignment X)) (A B : Alignment X)
    (nonempty : samples ≠ []) (good : ∀ s ∈ samples, WellFormed rows s)
    (reference : WellFormed rows B) (decoded : IsDecoder rows samples A)
    (γ : ℝ) (positive : 0 < γ) (small : γ ≤ 1/2) :
    (mismatch A B : ℝ) ≤
      min (3 * risk samples B) ((unsupported samples B γ : ℝ) + modalGap samples A / (2*γ)) ∧
    (SupportedPath rows samples B → (mismatch A B : ℝ) ≤ 2 * risk samples B) ∧
    missingPairs A B ≤ ((n - 1 : ℕ) : ℝ) * (mismatch A B : ℝ) / 2 ∧
    missingPairs B A ≤ ((n - 1 : ℕ) : ℝ) * (mismatch A B : ℝ) / 2 := by
  sorry

/-- Theorem 2. Correct weighted decoding from either initial mode. -/
theorem decoderSuccess (b m : ℕ) (δ : ℝ) (start : Bool)
    (blocks : 1 ≤ b) (sites : 1 ≤ m) (positive : 0 < δ) (small : δ < 1/2) :
    1 - (b : ℝ) * Real.exp (-(m : ℝ)/50) ≤ mass (traceLaw b δ m start) (fun bits =>
      let trace := bits.map asAlignment
      let B := asAlignment (fun _ : Fin b => true)
      IsDecoder (blockRows b) trace B ∧
      ∀ A, IsDecoder (blockRows b) trace A → mismatch A B = 0) := by
  sorry

/-- Theorem 2. Integrated stationary autocorrelation time and asymptotic effective sample size. -/
theorem stationaryScalarESS (m : ℕ) (δ : ℝ) (positive : 0 < δ) (small : δ < 1/2) :
    act δ = (1-δ)/δ ∧ ess m δ = (m : ℝ)*δ/(1-δ) := by
  sorry

/-- Theorem 2. A lower bound for total variation of the nonstationary alignment marginal. -/
theorem alignmentTV (b m : ℕ) (δ : ℝ) (blocks : 1 ≤ b)
    (positive : 0 < δ) (small : δ < 1/2) :
    (1-2*δ)^m/2 * (1 - 2 * Real.exp (-9*(b : ℝ)/200)) ≤
      tv (nonstationaryAlignment b m δ) (stationaryAlignment b) := by
  sorry

end DecodingChallenge
