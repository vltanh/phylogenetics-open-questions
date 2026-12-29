module

public import HaplotypeCuts.ParityDefs
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Finset.Powerset

@[expose] public section

namespace HaplotypeCuts

variable {J : Type*}

abbrev Vertices (J : Type*) := Finset (Haplotype J)
abbrev Edges (J : Type*) := Finset (Vertices J)

def Cross (i : J) (e : Vertices J) : Prop := ∃ u ∈ e, ∃ v ∈ e, u i ≠ v i

instance (i : J) (e : Vertices J) : Decidable (Cross i e) := by
  unfold Cross
  infer_instance

structure Narrow (V : Vertices J) (E : Edges J) : Prop where
  edge : ∀ e ∈ E, e ⊆ V ∧ e.card = 2
  capacity : ∀ i : J, (E.filter (Cross i)).card ≤ 2

variable [Fintype J]

def incident (E : Edges J) (v : Haplotype J) := E.filter fun e => v ∈ e

def neighbors (E : Edges J) (v : Haplotype J) :=
  (incident E v).biUnion fun e => e.erase v

def away (E : Edges J) (v : Haplotype J) := E.filter fun e => v ∉ e

def fill (E : Edges J) (v : Haplotype J) :=
  let N := neighbors E v
  if N.card = 2 then insert N (away E v) else away E v

def fringe (V : Vertices J) (E : Edges J) := V.filter fun v => (incident E v).card ≤ 2

variable [LinearOrder J]

def phaseEdge (S : Finset (Genotype J)) (g : Genotype J) : Vertices J :=
  let p := phasePair S g
  {p.1, p.2}

def phaseGraph (S : Finset (Genotype J)) : Edges J :=
  (S.image (phaseEdge S)).filter fun e => e.card = 2

end HaplotypeCuts
