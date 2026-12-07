import Mathlib

set_option autoImplicit false

open scoped BigOperators
noncomputable section

namespace CladeLaws

inductive PlaneTree where
  | leaf
  | fork (left right : PlaneTree)
  deriving DecidableEq

namespace PlaneTree

def leaves : PlaneTree → ℕ
  | .leaf => 1
  | .fork a b => a.leaves + b.leaves

def clades (m : ℕ) : PlaneTree → ℕ
  | .leaf => if m = 1 then 1 else 0
  | .fork a b => a.clades m + b.clades m + if a.leaves + b.leaves = m then 1 else 0

end PlaneTree

theorem PlaneTree.leaves_pos (t : PlaneTree) : 0 < t.leaves := by
  induction t with
  | leaf => decide
  | fork l r hl hr =>
    simp only [PlaneTree.leaves]
    omega

private def shapesWithinDepth : ℕ → Finset PlaneTree
  | 0 => {PlaneTree.leaf}
  | n + 1 => insert PlaneTree.leaf ((shapesWithinDepth n ×ˢ shapesWithinDepth n).image
      (fun (l,r) => PlaneTree.fork l r))

private theorem mem_shapesWithinDepth (n : ℕ) (t : PlaneTree) (h : t.leaves ≤ n) :
    t ∈ shapesWithinDepth n := by
  induction n generalizing t with
  | zero =>
    have hpos := t.leaves_pos
    omega
  | succ n ih =>
    cases t with
    | leaf => simp [shapesWithinDepth]
    | fork l r =>
      have hl := l.leaves_pos
      have hr := r.leaves_pos
      simp only [PlaneTree.leaves] at h
      have left := ih l (by omega)
      have right := ih r (by omega)
      rw [shapesWithinDepth]
      exact Finset.mem_insert_of_mem (Finset.mem_image.mpr
        ⟨(l,r), Finset.mem_product.mpr ⟨left,right⟩, rfl⟩)

/-- The mass of an ordered Yule shape from uniform root splitting. -/
noncomputable def PlaneTree.weight : PlaneTree → ℝ
  | .leaf => 1
  | .fork a b => a.weight * b.weight / (↑(a.leaves + b.leaves) - 1)

/-- The complete finite set of ordered binary shapes with exactly `n` leaves. -/
def shapes (n : ℕ) : Finset PlaneTree :=
  (shapesWithinDepth n).filter (fun t => t.leaves = n)

theorem mem_shapes (n : ℕ) (t : PlaneTree) : t ∈ shapes n ↔ t.leaves = n := by
  rw [shapes, Finset.mem_filter]
  exact ⟨And.right, fun h => ⟨mem_shapesWithinDepth n t h.le, h⟩⟩

noncomputable def shapeSum (n : ℕ) (f : PlaneTree → ℂ) : ℂ :=
  ∑ t ∈ shapes n, (t.weight : ℂ) * f t

abbrev Profile (d : ℕ) := Fin d → ℤ

def valid {d : ℕ} (marks : Fin d → ℕ) : Prop :=
  Function.Injective marks ∧ ∀ j, 2 ≤ marks j

def profile {d : ℕ} (marks : Fin d → ℕ) (tree : PlaneTree) : Profile d :=
  fun j => tree.clades (marks j)

/-- The mass of an integer profile under the uniform root-split shape law. -/
def mass {d : ℕ} (marks : Fin d → ℕ) (n : ℕ) (c : Profile d) : ℝ :=
  ∑ t ∈ (shapes n).filter (fun t => profile marks t = c), t.weight

def monomial {d : ℕ} (marks : Fin d → ℕ) (z : Fin d → ℂ) (t : PlaneTree) : ℂ :=
  ∏ j, z j ^ t.clades (marks j)

/-- Multivariate probability generating function. -/
def pgf {d : ℕ} (marks : Fin d → ℕ) (z : Fin d → ℂ) (n : ℕ) : ℂ :=
  shapeSum n (monomial marks z)

def rootMarker {d : ℕ} (marks : Fin d → ℕ) (z : Fin d → ℂ) (n : ℕ) : ℂ :=
  ∏ j, if marks j = n then z j else 1

def daughterConvolution {d : ℕ} (marks : Fin d → ℕ) (z : Fin d → ℂ) (n : ℕ) : ℂ :=
  ∑ a ∈ Finset.range (n - 1), pgf marks z (a + 1) * pgf marks z (n - (a + 1))

def correctionCoefficient {d : ℕ} (marks : Fin d → ℕ) (z : Fin d → ℂ) (k : ℕ) : ℂ :=
  ∑ j, if marks j = k + 2 then
    (z j - 1) * daughterConvolution marks z (k + 2) else 0

/-- Coefficients of the solution of U'' + R U = 0. -/
def kernelCoefficient {d : ℕ} (marks : Fin d → ℕ) (z : Fin d → ℂ) : ℕ → ℂ
  | 0 => 1
  | 1 => -1
  | n + 2 =>
      -(∑ i ∈ Finset.range (n + 1),
        correctionCoefficient marks z i * kernelCoefficient marks z (n - i)) /
          ((n + 2 : ℂ) * (n + 1 : ℂ))
  termination_by n => n
  decreasing_by omega

def pgfSeries {d : ℕ} (marks : Fin d → ℕ) (z : Fin d → ℂ) : PowerSeries ℂ :=
  PowerSeries.mk (fun n => pgf marks z (n+1))

def correctionSeries {d : ℕ} (marks : Fin d → ℕ) (z : Fin d → ℂ) : PowerSeries ℂ :=
  PowerSeries.mk (correctionCoefficient marks z)

def kernelSeries {d : ℕ} (marks : Fin d → ℕ) (z : Fin d → ℂ) : PowerSeries ℂ :=
  PowerSeries.mk (kernelCoefficient marks z)

def score {d : ℕ} (marks : Fin d → ℕ) (weights : Fin d → ℝ) (t : PlaneTree) : ℝ :=
  ∑ j, weights j * (profile marks t j : ℝ)

def scoreVariance {d : ℕ} (marks : Fin d → ℕ) (weights : Fin d → ℝ) (n : ℕ) : ℝ :=
  let mean := ∑ t ∈ shapes n, t.weight * score marks weights t
  ∑ t ∈ shapes n, t.weight * (score marks weights t - mean)^2

end CladeLaws
