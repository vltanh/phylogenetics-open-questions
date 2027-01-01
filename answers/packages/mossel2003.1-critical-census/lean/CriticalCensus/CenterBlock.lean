module

public import CriticalCensus.Expect
public import CriticalCensus.Tiles
public import CriticalCensus.Phases

@[expose] public noncomputable section

namespace CriticalCensus

open MeasureTheory

abbrev Block (d : ℕ) := FinLaw (Level (d+1))

def divided {d : ℕ} (s : ℝ) (y : Level (d+1)) : Vec d :=
  s⁻¹ • realPoint (projected y)

def blockCenter {d : ℕ} (s : ℝ) (P : Block d) : Vec d :=
  fun i => P.avg (fun y => divided s y i)

def fluctuation {d : ℕ} (s : ℝ) (P : Block d) (y : Level (d+1)) : Vec d :=
  divided s y - blockCenter s P

def angle {d : ℕ} (L : Frame d) (s : ℝ) (P : Block d) (t : Vec d)
    (y : Level (d+1)) : ℝ := dotProduct t (L (fluctuation s P y))

def phi {d : ℕ} (L : Frame d) (s : ℝ) (P : Block d) (t : Vec d) : ℂ :=
  P.cavg (fun y => wave (angle L s P t y))

def rateForm {d : ℕ} (L : Frame d) (s : ℝ) (P : Block d) (t : Vec d) : ℝ :=
  P.avg (fun y => (2 * Real.pi * angle L s P t y)^2 / 2)

def inDomain {d : ℕ} (s : ℝ) (t : Vec d) : Prop := s⁻¹ • t ∈ cube d

end CriticalCensus
