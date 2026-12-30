module

public import OrientedBlocks.Defs

set_option autoImplicit false

@[expose] public section

noncomputable section
namespace OrientedBlocks
open Finset
open scoped Classical
open Filter Topology

def varies (f : Mass) : Prop :=
  ∃ m, minSupport f m ∧ ∃ k > m, 0 < f k

def tailPgf (f : Mass) (m : ℕ) (z : ℝ) : ℝ :=
  pgf (fun k => f (k+m)) z

def insertPgf (b : Parameters) (i : Fin 2) (z : ℝ) : ℝ :=
  1 - b.u i + b.u i * pgf b.insertion z

def margin (b : Parameters) (i : Fin 2) (z : ℝ) : ℝ :=
  (1 - b.p i + b.p i * pgf b.deletion z) * insertPgf b i z

def sameKernel (b c : Parameters) : Prop :=
  ∀ z ∈ Set.Icc (0 : ℝ) 1, ∀ w ∈ Set.Icc (0 : ℝ) 1,
    lengthKernel b z w = lengthKernel c z w

def U (s X : ℝ) : ℝ := s - (s - 1)*X

def shifted (f g : Mass) (s : ℝ) : Prop :=
  ∀ z ∈ Set.Ioo (0 : ℝ) 1, U s (pgf f z) * pgf g z = pgf f z

def covar (f : Mass) (z w : ℝ) : ℝ :=
  pgf f (z*w) - pgf f z * pgf f w

def relation (f : Mass) (s l : ℝ) : Prop :=
  ∀ z ∈ Set.Ioo (0 : ℝ) 1, ∀ w ∈ Set.Ioo (0 : ℝ) 1,
    l * covar f z w * U s (pgf f (z*w)) =
      pgf f (z*w) * U s (pgf f z) * U s (pgf f w) -
        pgf f z * pgf f w * U s (pgf f (z*w))

end OrientedBlocks
