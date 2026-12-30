module

public import TriangleRegions.ChartDefs

@[expose] public section

noncomputable section
namespace TriangleRegions
open scoped Classical

inductive Edge where
  | zeroH
  | oneH
  | zeroK
  | oneK
  deriving Fintype, DecidableEq

inductive Face where
  | hybrid (e : Edge)
  | stemX
  | stemY
  | stemZ
  deriving Fintype, DecidableEq

def Ratio.edge (v : Ratio) : Edge → ℝ → ℝ
  | .zeroH => v.N₁
  | .oneH => v.E₁
  | .zeroK => v.N₂
  | .oneK => v.E₂

def Values.face (d : Values) : Face → ℝ → ℝ
  | .hybrid e => d.ratios.edge e
  | .stemX => d.J
  | .stemY => d.Y
  | .stemZ => d.Z

def collision {ι : Type} (f : ι → ℝ → ℝ) (r : ℝ) :=
  ∃ i j, i ≠ j ∧ f i r = 0 ∧ f j r = 0

def Values.foldX (d : Values) (r : ℝ) :=
  d.J r = 0 ∧ d.ratios.a*d.ratios.u*r^2 = d.ratios.b

def Ratio.mixed (v : Ratio) := v.a < 0 ∨ v.b < 0

def Ratio.corner (v : Ratio) (r : ℝ) :=
  (v.N₁ r = 0 ∧ v.N₂ r = 0) ∨ (v.E₁ r = 0 ∧ v.N₂ r = 0) ∨
    (v.N₁ r = 0 ∧ v.E₂ r = 0)

def Ratio.attainable (v : Ratio) (m : Mode) := ∃ c : Cycle, c.valid m ∧ c.ratios = v

end TriangleRegions
