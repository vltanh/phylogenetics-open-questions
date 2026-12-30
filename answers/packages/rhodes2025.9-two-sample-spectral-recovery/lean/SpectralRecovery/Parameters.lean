module

public import SpectralRecovery.Schedule
public import SpectralRecovery.Observation

set_option autoImplicit false

@[expose] public section

section BalanceInput

namespace SpectralRecovery
noncomputable section
open scoped Classical

open Kernel History MeasureTheory Set

variable {E : Type*} [Fintype E]

def total (P : PairState E) : ℝ := ∑ i, ∑ j, P i j

def shifted (r c p : ℝ) (x : ℝ) : ℝ := r * p * Real.exp (-r*(x-c))

end
end SpectralRecovery

end BalanceInput

section MixingInput

namespace SpectralRecovery
noncomputable section
open scoped Classical

open Kernel

variable {E : Type*}

def PairPositive (S : Finset E) (P : PairState E) : Prop :=
  ∀ i ∈ S, ∀ j ∈ S, 0 < P i j

variable [Fintype E]

end
end SpectralRecovery

end MixingInput

section BoundariesInput

namespace SpectralRecovery
noncomputable section
open scoped Classical

open Kernel History Hybrid

variable {E : Type*} [Fintype E]

def ExpEdge.mass (e : ExpEdge) (t : ℝ) : ℝ :=
  massAt e.amplitude e.rate t

end
end SpectralRecovery

end BoundariesInput

section IdentificationInput

namespace SpectralRecovery
noncomputable section
open scoped Classical

open Kernel History Hybrid MeasureTheory

def decode (c l r : ExpEdge) (t : ℝ) : ℝ × ℝ :=
  let u := l.mass t / c.mass t
  let v := r.mass t / c.mass t
  (decodeGamma u v, decodeRho u v)

namespace Dated

variable {E F : Type*} [Fintype E] [Fintype F] (G : Dated E)

def Geometry (t : ℝ) (c l r : E) : Prop :=
  l ≠ r ∧ G.death c = some t ∧ G.birth l = t ∧ G.birth r = t

def Identical (H : Dated F) : Prop :=
  ∃ e : E ≃ F, e G.leaf = H.leaf ∧ e G.stem = H.stem ∧
    (∀ i, G.records i = H.records (e i)) ∧
    (∀ i j, G.death i = some (G.birth j) ↔ H.death (e i) = some (H.birth (e j))) ∧
    (∀ t c l r γ ρ, G.HybridAt t c l r γ ρ ↔ H.HybridAt t (e c) (e l) (e r) γ ρ)

end Dated

end
end SpectralRecovery

end IdentificationInput

section SupportInput

namespace SpectralRecovery
noncomputable section
open scoped Classical

open Kernel

variable {E F : Type*} [Fintype E] [Fintype F]

namespace Dated

variable (G : Dated E)

/-- Suppress unary vertices that leave the population rate unchanged. -/
def Reduced : Prop :=
  ∀ t ∈ ages G.birth, 0 < t → ∀ c p, G.event t = Event.join {c} p → G.rate c ≠ G.rate p

def Fixed (q : ℝ) : Prop :=
  ∀ t ∈ ages G.birth, 0 < t → ∀ c l r γ ρ, G.event t = Event.split c l r γ ρ → ρ = q

end Dated

end
end SpectralRecovery

end SupportInput

section FiniteFiberInput

namespace SpectralRecovery
noncomputable section
open scoped Classical

open Kernel

abbrev Direction (E : Type*) := Option (E × E × E × Bool)

def Event.direction {E : Type*} : Event E → Direction E
  | .join _ _ => none
  | .split c l r γ _ => some (c,l,r,decide (γ ≤ 1/2))

abbrev Choices (E : Type*) (A R : Finset ℝ) :=
  E × (E → ↥A) × (E → Option ↥A) × (E → ↥R) × (↥A → Direction E)

namespace Dated
variable {E F : Type*} [Fintype E] [Fintype F]

def Described (G : Dated E) {A R : Finset ℝ} (c : Choices E A R) : Prop :=
  G.leaf = c.1 ∧ G.birth = (fun i => (c.2.1 i).val) ∧
  G.death = (fun i => (c.2.2.1 i).map Subtype.val) ∧
  G.rate = (fun i => (c.2.2.2.1 i).val) ∧
  (∀ u : ↥A, (G.event u).direction = c.2.2.2.2 u)

def Alternatives (G : Dated F) (q : ℝ) (E : Type*) [Fintype E] : Set (E → ExpEdge) :=
  {x | ∃ H : Dated E, H.Reduced ∧ H.Fixed q ∧ spectrum G.records = spectrum H.records ∧ x = H.records}

end Dated

end
end SpectralRecovery

end FiniteFiberInput

section ClockInput

namespace SpectralRecovery
noncomputable section
open scoped Classical

open Kernel History Sequence MeasureTheory

variable {E F : Type*} [Fintype E] [Fintype F]

theorem scaled_age (b : E → ℝ) {ν : ℝ} (hν : 0 < ν) (u : ℝ) :
    u ∈ ages (fun i => ν*b i) ↔ u/ν ∈ ages b := by
  simp only [ages,Finset.mem_image, Finset.mem_univ, true_and, eq_div_iff hν.ne']
  simp_rw [mul_comm ν]

theorem scaled_inputs (d : E → Option ℝ) {ν : ℝ} (hν : 0 < ν) (u : ℝ) :
    oldEdges (fun i => (d i).map (ν*·)) u = oldEdges d (u/ν) := by
  ext i
  cases hd : d i <;> simp [oldEdges,hd,eq_div_iff hν.ne',mul_comm ν]

theorem scaled_outputs (b : E → ℝ) {ν : ℝ} (hν : 0 < ν) (u : ℝ) :
    newEdges (fun i => ν*b i) u = newEdges b (u/ν) := by
  ext i
  simp [newEdges,eq_div_iff hν.ne',mul_comm ν]

namespace Dated

variable (G : Dated E) {ν : ℝ}

def scale (hν : 0 < ν) : Dated E where
  leaf := G.leaf
  stem := G.stem
  rate := fun i => G.rate i / ν
  birth := fun i => ν * G.birth i
  death := fun i => (G.death i).map (ν*·)
  event := fun u => G.event (u/ν)
  positive := fun i => div_pos (G.positive i) hν
  start := fun i => mul_nonneg hν.le (G.start i)
  source := fun i => by simp [hν.ne',G.source i]
  terminal := fun i => by simp [G.terminal i]
  duration := by
    intro i u hu
    obtain ⟨d,hd,rfl⟩ := Option.map_eq_some_iff.mp hu
    exact mul_lt_mul_of_pos_left (G.duration i d hd) hν
  attached := by
    intro i u hu
    obtain ⟨d,hd,rfl⟩ := Option.map_eq_some_iff.mp hu
    rw [scaled_age _ hν, mul_div_cancel_left₀ _ hν.ne']
    exact G.attached i d hd
  valid := fun u ha hu => G.valid _ ((scaled_age _ hν _).mp ha) (div_pos hu hν)
  inputs := by
    intro u ha hu
    rw [scaled_inputs _ hν]
    exact G.inputs _ ((scaled_age _ hν _).mp ha) (div_pos hu hν)
  outputs := by
    intro u ha hu
    rw [scaled_outputs _ hν]
    exact G.outputs _ ((scaled_age _ hν _).mp ha) (div_pos hu hν)

end Dated

end
end SpectralRecovery

end ClockInput
