module

public import CalibratedDates.GallDefs
public import CalibratedDates.SampleDefs

@[expose] public section

open Filter Finset
open scoped BigOperators Classical Topology
noncomputable section

namespace CalibratedDates

open MeasureTheory Real

abbrev PairIndex := Fin 3 × Bool
abbrev Index := Option (PairIndex × Bool)
abbrev Network := Fin 3 × (Fin 6 → ℝ)

def decode (x : Fin 6 → ℝ) : Gall :=
  ⟨x 0,x 1,x 2,x 3,x 4,x 5⟩

def legal (x : Network) := Allowed (decode x.2)

/-- The first parental pair excludes the hybrid species. Other pairs exclude a parent. -/
def role (h i : Fin 3) : Pair :=
  if i = h then .parents else if i = h+1 then .first else .second

def marginal (x : Network) (i : PairIndex) : (ℝ → ℝ) → ℝ :=
  let p := decode x.2
  if i.2 then
    if i.1 = x.1 then pairLaw p .both else meet p.compression 0
  else pairLaw p (role x.1 i.1)

def order (b : Bool) : ℕ := if b then 2 else 1

def signature (x : Network) : Index → ℝ
  | none => 0
  | some (i,b) => marginal x i (laplace (order b))

def feature : Index → (PairIndex → ℝ) → ℝ
  | none => zeroTest (0,false)
  | some (i,b) => fun y => laplace (order b) (y i)

/-- The marginal law refers to compressed times before the shared clipping error. -/
structure Marginals (x : Network) (P : Measure (PairIndex → ℝ)) : Prop where
  positive : P {y | y (0,false) ≤ 0} = 0
  waiting : ∀ i f, Measurable f → InRange f →
    (∫ y, f (y i) ∂P) = marginal x i f

def signal (p : Gall) (j : Pair) (s : ℕ) : ℝ :=
  match j with
  | .parents => stamp p.compression p.root ^ s
  | .first => affineMoment p.compression p.root p.left p.share s
  | .second => affineMoment p.compression p.root p.right (1-p.share) s
  | .both => 1 - splitChance p.share * exp (-p.join) *
        (stamp p.compression p.join ^ s - stamp p.compression p.root ^ s)

/-- Recovery requires inclusion of the true parameters and excludes every distant fit. -/
def NetworkRegion (K U : Set Network) (x : Network) (M : Index × Bool → ℝ) (r ρ δ : ℝ) : Prop :=
  Fits M r ρ (signature x) ∧
  ∀ y ∈ K, ∀ σ, ErrorRate σ → Fits M r σ (signature y) → y ∈ U ∧ |σ-ρ| < δ

end CalibratedDates
