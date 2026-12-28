module

public import SpectralRecovery.Model

set_option autoImplicit false

@[expose] public section

section IntegrationInput

namespace SpectralRecovery
noncomputable section
open scoped Classical

open MeasureTheory Set Filter Topology Sequence

def ExpEdge.life (e : ExpEdge) : Set ℝ := {x | e.Active x}

variable {ι : Type*} [Fintype ι]

def flatten (E : ι → ExpEdge) : List ExpEdge := Finset.univ.toList.map E

end
end SpectralRecovery

end IntegrationInput

section BlocksInput

namespace SpectralRecovery
noncomputable section
open scoped Classical

open MeasureTheory Sequence

def maskLaw (f : ℝ → ℝ) (ν : ℝ) (w : List Bool) : ℝ :=
  ∫ t, f t * patternProbability (Real.exp (-ν*t)) w

variable {f g : ℝ → ℝ} {ν : ℝ}

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

end
end SpectralRecovery

end BlocksInput

section SharedFiltersInput

namespace SpectralRecovery
noncomputable section
open scoped Classical

open Sequence

def groupedFilters (n : ℕ) (xs : List ℝ) : List ℝ :=
  xs.flatMap (List.replicate n)

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

def births (E : ι → ExpEdge) : Finset ℝ :=
  Finset.univ.image (fun i => (E i).birth)

def Linked (E : ι → ExpEdge) : Prop :=
  0 ∈ births E ∧ ∀ i d, (E i).death = some d → d ∈ births E

end
end SpectralRecovery

end SharedFiltersInput

section JumpsInput

namespace SpectralRecovery
noncomputable section
open scoped Classical

open Sequence MeasureTheory

def ExpEdge.jump (e : ExpEdge) (u : ℝ) : ℝ :=
  (if e.birth = u then e.amplitude else 0) -
  (if e.death = some u then e.amplitude else 0)

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

def spectrum (E : ι → ExpEdge) (r u : ℝ) : ℝ :=
  ∑ i, if (E i).rate = r then (E i).jump u else 0

def SameTimeLaw (E : ι → ExpEdge) (F : κ → ExpEdge) : Prop :=
  ∀ s : Set ℝ, MeasurableSet s →
    (∫ t in s, profileDensity E t) = ∫ t in s, profileDensity F t

def jumpMass (E : ι → ExpEdge) (u : ℝ) : ℝ :=
  ∑ i, (E i).jump u * (Real.exp (-(E i).rate*u) / (E i).rate)

end
end SpectralRecovery

end JumpsInput

section TrackingInput

namespace SpectralRecovery
noncomputable section
open scoped Classical

def ExpEdge.Incident (e : ExpEdge) (u : ℝ) : Prop :=
  e.birth = u ∨ e.death = some u

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- A rate occurs at most once at any particular boundary. Equal-rate,
equal-amplitude edges may recur if their lifetimes are disjoint. -/
def Trackable (E : ι → ExpEdge) : Prop :=
  (∀ i j u, (E i).rate = (E j).rate → (E i).Incident u → (E j).Incident u → i = j) ∧
  (∀ i j u, (E i).rate = (E j).rate → (E i).amplitude = (E j).amplitude →
    (E i).death = some u → ¬ (E j).Active u)

end
end SpectralRecovery

end TrackingInput

section ContactInput

namespace SpectralRecovery
noncomputable section
open scoped Classical

open Sequence MeasureTheory

variable {E F : Type*} [Fintype E] [Fintype F]

/-- Earliest positive population component of a cross-taxon pair law. -/
def Onset (P : E → ExpEdge) (s : ℝ) : Prop :=
  (∀ i, s ≤ (P i).birth) ∧ ∃ i, (P i).birth = s

def component (κ p b : ℝ) (d : Option ℝ) : ExpEdge :=
  ⟨κ,b,d,κ*p*Real.exp (κ*b)⟩

/-- A labelled exterior pair meets at s with probability p and otherwise
at the root r. The intervening boundary m may have equal adjacent rates. -/
def crossProfile (p s m r k a b : ℝ) : Fin 3 → ExpEdge
  | 0 => component k p s (some m)
  | 1 => component a (p*Real.exp (-k*(m-s))) m (some r)
  | 2 => component b (1-p+p*Real.exp (-k*(m-s))*Real.exp (-a*(r-m))) r none

end
end SpectralRecovery

end ContactInput
