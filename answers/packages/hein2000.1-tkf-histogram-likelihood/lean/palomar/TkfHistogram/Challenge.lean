import Mathlib

open scoped BigOperators

noncomputable section

namespace TkfHistogram

structure PairModel (α : Type) where
  insertion : ℝ
  deletion : ℝ
  time : ℝ
  stationary : α → ℝ
  transition : α → α → ℝ

def beta {α : Type} (model : PairModel α) : ℝ :=
  let e := Real.exp ((model.insertion - model.deletion) * model.time)
  (1 - e) / (model.deletion - model.insertion * e)

def continuation {α : Type} (model : PairModel α) : ℝ :=
  model.insertion * beta model

def emptyFamily {α : Type} (model : PairModel α) : ℝ :=
  model.deletion * beta model

def firstWeight {α : Type} (model : PairModel α) (x y : α) : ℝ :=
  let q := Real.exp (-model.deletion * model.time)
  let b := continuation model
  let d := emptyFamily model
  q * (1 - b) * (model.transition x y / model.stationary y) + (1 - q - d) * (1 - b)

/-- Eq. (5) after dividing by the immortal termination and target letter factors. -/
def normalizedGrid (b d : ℝ) (w : Nat → Nat → ℝ) : Nat → Nat → ℝ
  | 0, j => b ^ j
  | i + 1, 0 => d ^ (i + 1)
  | i + 1, j + 1 =>
      d * normalizedGrid b d w i (j + 1) +
        b * normalizedGrid b d w (i + 1) j +
        (w i j - b * d) * normalizedGrid b d w i j
termination_by i j => i + j
decreasing_by all_goals omega

def countLetter {α : Type} [DecidableEq α] (target : Nat → α) (n : Nat) (a : α) : Nat :=
  ((Finset.range n).filter (fun i => target i = a)).card

def linearFactor (c : ℝ) : Polynomial ℝ :=
  1 + Polynomial.C c * Polynomial.X

def histogramPoly {α : Type} [Fintype α] (c : α → ℝ) (count : α → Nat) : Polynomial ℝ :=
  ∏ a : α, linearFactor (c a) ^ count a

def factorPoly {α : Type} [Fintype α] (c : α → ℝ) : Polynomial ℝ :=
  ∏ a : α, linearFactor (c a)

def derivativePoly {α : Type} [Fintype α] [DecidableEq α]
    (c : α → ℝ) (count : α → Nat) : Polynomial ℝ :=
  ∑ a : α, Polynomial.C ((count a : ℝ) * c a) *
    ∏ v ∈ Finset.univ.erase a, linearFactor (c v)

def weightedCoeffs (d : ℝ) (h : Polynomial ℝ) (m n : Nat) : ℝ :=
  ∑ k ∈ Finset.range (min m n + 1), (m.choose k : ℝ) * d ^ (m - k) * h.coeff k

def jointPrefactor {α : Type} (model : PairModel α) (source target : Nat → α)
    (m n : Nat) : ℝ :=
  let ρ := model.insertion / model.deletion
  (1 - ρ) * ρ ^ m * (1 - continuation model) *
    (∏ i ∈ Finset.range m, model.stationary (source i)) *
    (∏ j ∈ Finset.range n, model.stationary (target j))

theorem grid_eq_histogram {α : Type} [Fintype α] [DecidableEq α]
    (b d : ℝ) (hb : 0 < b) (hd : 0 < d)
    (target : Nat → α) (w : Nat → Nat → ℝ) (row : α → ℝ) (m n : Nat)
    (hrow : ∀ i < m, ∀ j < n, w i j = row (target j)) :
    normalizedGrid b d w m n =
      b ^ n * weightedCoeffs d
        (histogramPoly (fun a => row a / b) (countLetter target n)) m n := by
  sorry

theorem joint_eq_histogram {α : Type} [Fintype α] [DecidableEq α]
    (model : PairModel α) (source target : Nat → α) (m n : Nat) (row : α → ℝ)
    («hλ» : 0 < model.insertion) (hμ : model.insertion < model.deletion)
    (ht : 0 < model.time) (hπ : ∀ a, 0 < model.stationary a)
    (hrow : ∀ i < m, ∀ j < n, firstWeight model (source i) (target j) = row (target j)) :
    jointPrefactor model source target m n *
      normalizedGrid (continuation model) (emptyFamily model)
        (fun i j => firstWeight model (source i) (target j)) m n =
    jointPrefactor model source target m n * (continuation model) ^ n *
      weightedCoeffs (emptyFamily model)
        (histogramPoly (fun a => row a / continuation model) (countLetter target n)) m n := by
  sorry

theorem polynomial_derivative {α : Type} [Fintype α] [DecidableEq α]
    (c : α → ℝ) (count : α → Nat) :
    factorPoly c * (histogramPoly c count).derivative =
      derivativePoly c count * histogramPoly c count := by
  sorry

theorem coefficient_step {α : Type} [Fintype α] [DecidableEq α]
    (c : α → ℝ) (count : α → Nat) (k : Nat) :
    let a := factorPoly c
    let b := derivativePoly c count
    let h := histogramPoly c count
    (k + 1 : ℝ) * h.coeff (k + 1) =
      (∑ r ∈ Finset.range (k + 1), b.coeff r * h.coeff (k - r)) -
      (∑ r ∈ Finset.range k, a.coeff (r + 1) * (k - r : ℕ) * h.coeff (k - r)) := by
  sorry

abbrev Params (p : Nat) := Fin p → ℝ

structure Jet (p : Nat) where
  value : ℝ
  grad : Fin p → ℝ
  hess : Fin p → Fin p → ℝ

def «partial» {p : Nat} (f : Params p → ℝ) (i : Fin p) (x : Params p) : ℝ :=
  deriv (fun t => f (Function.update x i t)) (x i)

def jetOf {p : Nat} (f : Params p → ℝ) (x : Params p) : Jet p :=
  ⟨f x, (fun i => «partial» f i x), (fun i j => «partial» («partial» f j) i x)⟩

def multiplyJet {p : Nat} (f g : Jet p) : Jet p :=
  ⟨f.value * g.value,
    (fun i => f.grad i * g.value + f.value * g.grad i),
    (fun i j =>
      f.hess i j * g.value + f.value * g.hess i j +
        f.grad i * g.grad j + g.grad i * f.grad j)⟩

def inverseJet {p : Nat} (f : Jet p) : Jet p :=
  ⟨f.value⁻¹, (fun i => -(f.grad i) / f.value ^ 2),
    (fun i j => 2 * f.grad i * f.grad j / f.value ^ 3 - f.hess i j / f.value ^ 2)⟩

theorem jet_product {p : Nat} (f g : Params p → ℝ) (U : Set (Params p))
    (hU : IsOpen U) (x : Params p) (hx : x ∈ U)
    (hf : ContDiffOn ℝ 2 f U) (hg : ContDiffOn ℝ 2 g U) :
    jetOf (fun z => f z * g z) x = multiplyJet (jetOf f x) (jetOf g x) := by
  sorry

theorem jet_inverse {p : Nat} (f : Params p → ℝ) (U : Set (Params p))
    (hU : IsOpen U) (x : Params p) (hx : x ∈ U)
    (hf : ContDiffOn ℝ 2 f U) (hnz : f x ≠ 0) :
    jetOf (fun z => (f z)⁻¹) x = inverseJet (jetOf f x) := by
  sorry

theorem jet_local_congruence {p : Nat} (f g : Params p → ℝ) (U : Set (Params p))
    (hU : IsOpen U) (x : Params p) (hx : x ∈ U) (heq : Set.EqOn f g U) :
    jetOf f x = jetOf g x := by
  sorry

end TkfHistogram
