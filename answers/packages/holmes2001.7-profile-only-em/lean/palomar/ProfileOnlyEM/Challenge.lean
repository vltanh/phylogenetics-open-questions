module

public import Mathlib

/-! Frequency fitting for unaligned words, with latent equilibrium draws and fixed redraw rates. -/

@[expose] public section

-- BEGIN SHARED DEFINITIONS
namespace ProfileOnlyEM

noncomputable section
open scoped BigOperators

abbrev Profile (A : Type) (r : ℕ) := Fin r × A → ℝ
abbrev Count (A : Type) (r : ℕ) := Fin r × A → ℕ
abbrev Word (A : Type) := List A
abbrev LeafWords (A : Type) (k : ℕ) := Fin k → Word A
abbrev Polynomial (A : Type) (r : ℕ) := List (Count A r × ℝ)

def Simplex {A : Type} [Fintype A] (p : A → ℝ) : Prop :=
  (∀ a, 0 ≤ p a) ∧ (∑ a, p a) = 1

def PositiveProfiles {A : Type} [Fintype A] {r : ℕ} (p : Profile A r) : Prop :=
  ∀ c, Simplex (fun a => p (c,a)) ∧ ∀ a, 0 < p (c,a)

inductive ResidueTree (X : Type)
  | tip : Option X → ResidueTree X
  | unary : ℝ → ResidueTree X → ResidueTree X
  | binary : ℝ → ResidueTree X → ℝ → ResidueTree X → ResidueTree X

def ResidueTree.valid {X : Type} : ResidueTree X → Prop
  | .tip _ => True
  | .unary s t => s ∈ Set.Icc (0 : ℝ) 1 ∧ t.valid
  | .binary s t q u => s ∈ Set.Icc (0 : ℝ) 1 ∧ t.valid ∧ q ∈ Set.Icc (0 : ℝ) 1 ∧ u.valid

def ResidueTree.labels {X : Type} : ResidueTree X → List X
  | .tip none => []
  | .tip (some x) => [x]
  | .unary _ t => t.labels
  | .binary _ t _ u => t.labels ++ u.labels

def ResidueTree.mapEvidence {X Y : Type} (f : X → Option Y) : ResidueTree X → ResidueTree Y
  | .tip x => .tip (x.bind f)
  | .unary s t => .unary s (t.mapEvidence f)
  | .binary s t q u => .binary s (t.mapEvidence f) q (u.mapEvidence f)

def constantTerm {A : Type} {r : ℕ} (x : ℝ) : Polynomial A r :=
  [(fun _ => 0,x)]

def coordinate {A : Type} [DecidableEq A] {r : ℕ} (i : Fin r × A) : Polynomial A r :=
  [(fun j => if j = i then 1 else 0,1)]

def scale {A : Type} {r : ℕ} (x : ℝ) (p : Polynomial A r) : Polynomial A r :=
  p.map (fun (n,a) => (n,x*a))

def multiply {A : Type} {r : ℕ} (p q : Polynomial A r) : Polynomial A r :=
  p.flatMap (fun (m,a) => q.map (fun (n,b) => (fun i => m i+n i,a*b)))

def sumPoly {A : Type} [Fintype A] {r : ℕ} {I : Type} [Fintype I]
    (p : I → Polynomial A r) : Polynomial A r := by
  classical
  exact (Finset.univ.toList.map p).flatten

def monomial {A : Type} [Fintype A] {r : ℕ}
    (p : Profile A r) (n : Count A r) : ℝ :=
  ∏ i, (p i)^(n i)

def polynomialValue {A : Type} [Fintype A] {r : ℕ}
    (q : Polynomial A r) (p : Profile A r) : ℝ :=
  (q.map (fun (n,a) => a*monomial p n)).sum

abbrev Message (A : Type) (r : ℕ) := Polynomial A r × (A → Polynomial A r)

def origin {A : Type} [Fintype A] [DecidableEq A] {r : ℕ}
    (c : Fin r) (v : A → Polynomial A r) : Polynomial A r :=
  sumPoly (fun a => multiply (coordinate (c,a)) (v a))

def childMessage {A : Type} [Fintype A] [DecidableEq A] {r : ℕ}
    (c : Fin r) (s : ℝ) (m : Message A r) : Message A r :=
  (m.1 ++ scale (1-s) (origin c m.2), fun a => scale s (m.2 a))

def combine {A : Type} {r : ℕ} (x y : Message A r) : Message A r :=
  (multiply x.1 y.1, fun a =>
    multiply x.1 (y.2 a) ++ multiply (x.2 a) y.1 ++ multiply (x.2 a) (y.2 a))

def residueMessage {A : Type} [Fintype A] [DecidableEq A] {r : ℕ}
    (c : Fin r) : ResidueTree A → Message A r
  | .tip none => (constantTerm 1,fun _ => [])
  | .tip (some y) => ([],fun a => if a = y then constantTerm 1 else [])
  | .unary s t => childMessage c s (residueMessage c t)
  | .binary s t q u =>
      combine (childMessage c s (residueMessage c t)) (childMessage c q (residueMessage c u))

def residuePolynomial {A : Type} [Fintype A] [DecidableEq A] {r : ℕ}
    (c : Fin r) (t : ResidueTree A) : Polynomial A r :=
  let m := residueMessage c t
  m.1 ++ origin c m.2

def conditionalResidue {A : Type} [Fintype A] [DecidableEq A]
    (p : A → ℝ) : ResidueTree A → A → ℝ
  | .tip none, _ => 1
  | .tip (some b), a => if a = b then 1 else 0
  | .unary s t, a => s * conditionalResidue p t a +
      (1-s)*(∑ b, p b * conditionalResidue p t b)
  | .binary s t q u, a =>
      (s*conditionalResidue p t a+(1-s)*(∑ b, p b*conditionalResidue p t b)) *
      (q*conditionalResidue p u a+(1-q)*(∑ b, p b*conditionalResidue p u b))

def finiteTreeMass {A : Type} [Fintype A] [DecidableEq A]
    (p : A → ℝ) (t : ResidueTree A) : ℝ :=
  ∑ a, p a * conditionalResidue p t a

structure HistoryModel (H : Type) (r k : ℕ) where
  mass : H → ℝ
  length : H → Fin k → ℕ
  forest : H → List (Fin r × ResidueTree (Fin k × ℕ))

def HistoryModel.Valid {H : Type} {r k : ℕ} (model : HistoryModel H r k) : Prop :=
  (∀ h, 0 ≤ model.mass h) ∧ Summable model.mass ∧ (∑' h, model.mass h) = 1 ∧
  ∀ h, (∀ e ∈ model.forest h, e.2.valid) ∧
    ∀ i j, ((model.forest h).flatMap (fun e => e.2.labels)).count (i,j) =
      if j < model.length h i then 1 else 0

def observedTree {A : Type} {k : ℕ}
    (w : LeafWords A k) (t : ResidueTree (Fin k × ℕ)) : ResidueTree A :=
  t.mapEvidence (fun (i,j) => (w i)[j]?)

def rawLikelihood {A H : Type} [Fintype A] [DecidableEq A] {r k : ℕ}
    (model : HistoryModel H r k) (w : LeafWords A k) (p : Profile A r) : ℝ :=
  ∑' h : H, if ∀ i, model.length h i = (w i).length then
    model.mass h * ((model.forest h).map (fun (c,t) =>
      finiteTreeMass (fun a => p (c,a)) (observedTree w t))).prod else 0

def historyPoly {A H : Type} [Fintype A] [DecidableEq A] {r k : ℕ}
    (model : HistoryModel H r k) (w : LeafWords A k) (h : H) : Polynomial A r :=
  if ∀ i, model.length h i = (w i).length then
    (model.forest h).foldl (fun state (c,t) =>
      multiply state (residuePolynomial c (observedTree w t))) (constantTerm (model.mass h))
  else []

def coefficient {A : Type} [DecidableEq A] [Fintype A] {r : ℕ}
    (p : Polynomial A r) (n : Count A r) : ℝ :=
  ((p.filter (fun x => x.1 == n)).map Prod.snd).sum

abbrev Exponents (A : Type) (r m : ℕ) := Fin r × A → Fin (m+1)

def rawCoefficient {A H : Type} [Fintype A] [DecidableEq A] {r k : ℕ}
    (model : HistoryModel H r k) (w : LeafWords A k) (n : Count A r) : ℝ :=
  ∑' h : H, coefficient (historyPoly model w h) n

def aggregateValue {A : Type} [Fintype A] {r m : ℕ}
    (coef : Exponents A r m → ℝ) (p : Profile A r) : ℝ :=
  ∑ n, coef n * monomial p (fun i => (n i).val)

def posteriorCount {A : Type} [Fintype A] {r m : ℕ}
    (coef : Exponents A r m → ℝ) (p : Profile A r) (i : Fin r × A) : ℝ :=
  (∑ n, ((n i).val : ℝ) * coef n * monomial p (fun j => (n j).val)) / aggregateValue coef p

def emProfiles {A : Type} [Fintype A] {r : ℕ}
    (tallies beta : Profile A r) : Profile A r :=
  fun (c,a) => (tallies (c,a)+beta (c,a))/(∑ b, tallies (c,b)+beta (c,b))

def penalized {A : Type} [Fintype A] {r m F : ℕ}
    (coefs : Fin F → Exponents A r m → ℝ) (beta p : Profile A r) : ℝ :=
  (∑ f, Real.log (aggregateValue (coefs f) p)) + ∑ i, beta i * Real.log (p i)

structure OneSite (A : Type) (r : ℕ) where
  weight : Fin r → ℝ
  leading : ℝ
  trailing : Fin r → ℝ
  background : A → ℝ

def OneSite.Valid {A : Type} [Fintype A] {r : ℕ} (m : OneSite A r) : Prop :=
  0 < r ∧ (∀ c, 0 < m.weight c) ∧ (∑ c, m.weight c) = 1 ∧
    0 < m.leading ∧ m.leading < 1 ∧
    (∀ c, 0 < m.trailing c ∧ m.trailing c < 1) ∧
    Function.Injective m.trailing ∧ Simplex m.background

def observeWord {A : Type} [Fintype A] {r : ℕ}
    (m : OneSite A r) (p : Profile A r) (w : Word A) : ℝ :=
  ∑ c, m.weight c * (1-m.leading) * (1-m.trailing c) *
    (∑ j ∈ Finset.range w.length, match w[j]? with
    | none => 0
    | some a => m.leading^j * (m.trailing c)^(w.length-j-1) *
        ((w.take j).map m.background).prod * p (c,a) *
          (((w.drop (j+1)).map (fun x => p (c,x))).prod))

def design {A : Type} {r : ℕ} (m : OneSite A r) : Matrix (Fin r) (Fin r) ℝ :=
  fun s c => m.weight c * (1-m.leading) * (1-m.trailing c) *
    ∑ j ∈ Finset.range (s.val+1), m.leading^(s.val-j) * (m.trailing c)^j

def summaryMass {A : Type} [Fintype A] [DecidableEq A] {r : ℕ}
    (m : OneSite A r) (p : Profile A r) (s : Fin r) (a : A) : ℝ :=
  ∑' w : Word A, if w.length = s.val+1 ∧ w.getLast? = some a then observeWord m p w else 0

def empirical {A : Type} [DecidableEq A] {r F : ℕ}
    (sample : Fin F → Word A) (s : Fin r) (a : A) : ℝ :=
  ((Finset.univ.filter (fun f => (sample f).length = s.val+1 ∧
    (sample f).getLast? = some a)).card : ℝ)/(F : ℝ)

def linearEstimate {A : Type} [DecidableEq A] {r F : ℕ}
    (m : OneSite A r) (sample : Fin F → Word A) : Profile A r :=
  fun (c,a) => ∑ s, ((design m)⁻¹) c s * empirical sample s a

def rowError {A : Type} [Fintype A] (p q : A → ℝ) : ℝ :=
  sSup (Set.range (fun a => |p a-q a|))

def matrixNorm {r : ℕ} (D : Matrix (Fin r) (Fin r) ℝ) : ℝ :=
  sSup (Set.range (fun i => ∑ j, |D i j|))

def closest {A : Type} [Fintype A] {r : ℕ} (p q : Profile A r) : Prop :=
  ∀ c, Simplex (fun a => q (c,a)) ∧ ∀ v : A → ℝ, Simplex v →
    rowError (fun a => q (c,a)) (fun a => p (c,a)) ≤ rowError v (fun a => p (c,a))

end
end ProfileOnlyEM
-- END SHARED DEFINITIONS

namespace ProfileOnlyEMChallenge

open ProfileOnlyEM
open scoped BigOperators

/-- Equation (4), reduced U/V polynomial pruning. -/
theorem sitePruning
    {A : Type} [Fintype A] [DecidableEq A] {r : ℕ}
    (c : Fin r) (t : ResidueTree A) (p : Profile A r)
    (ht : t.valid) (hp : PositiveProfiles p) :
    polynomialValue (residuePolynomial c t) p = finiteTreeMass (fun a => p (c,a)) t ∧
    ∀ mon ∈ residuePolynomial c t, 0 ≤ mon.2 ∧
      (∑ i, mon.1 i) ≤ t.labels.length := by
  sorry

/-- Theorem 1, positive finite polynomial for the raw words. -/
theorem visiblePolynomial
    {A H : Type} [Fintype A] [DecidableEq A] [Countable H] {r k : ℕ}
    (model : HistoryModel H r k) (w : LeafWords A k) (hm : model.Valid)
    (p : Profile A r) (hp : PositiveProfiles p) :
    let m : ℕ := ∑ i, (w i).length
    let a : Exponents A r m → ℝ := fun n => rawCoefficient model w (fun i => (n i).val)
    rawLikelihood model w p = aggregateValue a p ∧
      (∀ n, 0 ≤ a n) ∧ ∀ n, m < (∑ i, (n i).val) → a n = 0 := by
  sorry

/-- Theorem 1, derivative of the extension gives posterior counts. -/
theorem visibleCountDerivative
    {A : Type} [Fintype A] [DecidableEq A] {r m : ℕ}
    (a : Exponents A r m → ℝ) (p : Profile A r) (i : Fin r × A)
    (hp : PositiveProfiles p) (hL : 0 < aggregateValue a p) :
    HasDerivAt (fun x : ℝ => aggregateValue a (Function.update p i x))
      (posteriorCount a p i * aggregateValue a p / p i) (p i) := by
  sorry

/-- Theorem 2, positive unique surrogate maximizer and strict monotonicity. -/
theorem penalizedUpdate
    {A : Type} [Fintype A] {r m F : ℕ}
    (a : Fin F → Exponents A r m → ℝ) (beta p : Profile A r)
    (hn : ∀ f n, 0 ≤ a f n) (hb : ∀ i, 0 < beta i) (hp : PositiveProfiles p)
    (hl : ∀ f, 0 < aggregateValue (a f) p) :
    let counts : Profile A r := fun i => ∑ f, posteriorCount (a f) p i
    let q := emProfiles counts beta
    let surrogate : Profile A r → ℝ :=
      fun z => ∑ i, (counts i + beta i) * Real.log (z i)
    PositiveProfiles q ∧ (∀ f, 0 < aggregateValue (a f) q) ∧
    (∀ z, PositiveProfiles z →
      surrogate z ≤ surrogate q ∧ (surrogate z = surrogate q → z = q)) ∧
    penalized a beta p ≤ penalized a beta q ∧
      (p ≠ q → penalized a beta p < penalized a beta q) := by
  sorry

/-- Theorem 3, exact joint summary and identification from raw words. -/
theorem oneSiteIdentification
    {A : Type} [Fintype A] [DecidableEq A] {r : ℕ}
    (m : OneSite A r) (p : Profile A r) (hm : m.Valid) (hp : PositiveProfiles p) :
    Matrix.det (design m) ≠ 0 ∧
    (∀ s a, summaryMass m p s a = ∑ c, design m s c * p (c,a)) ∧
    ∀ q, PositiveProfiles q → observeWord m p = observeWord m q → p = q := by
  sorry

/-- Theorem 3, unbiased linear estimate and simultaneous finite-sample bound. -/
theorem finiteSampleProfiles
    {A : Type} [Fintype A] [DecidableEq A] {r F : ℕ}
    (m : OneSite A r) (p : Profile A r)
    (project : (Fin F → Word A) → Profile A r) (delta : ℝ)
    (hm : m.Valid) (hp : PositiveProfiles p)
    (hF : 0 < F) (hd₀ : 0 < delta) (hd₁ : delta < 1)
    (hproj : ∀ x, closest (linearEstimate m x) (project x)) :
    let joint : (Fin F → Word A) → ℝ := fun x => ∏ f, observeWord m p (x f)
    let bound := 2 * matrixNorm ((design m)⁻¹) *
      Real.sqrt (Real.log (2*(r : ℝ)*(Fintype.card A : ℝ)/delta)/(2*(F : ℝ)))
    (∀ i, (∑' x : Fin F → Word A, joint x * linearEstimate m x i) = p i) ∧
    1-delta ≤ (∑' x : Fin F → Word A,
      if ∀ i, |project x i-p i| ≤ bound then joint x else 0) := by
  sorry

end ProfileOnlyEMChallenge
