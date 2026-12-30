module

public import HaplotypeCuts.TableDefs
public import Mathlib.Data.Finset.Prod

@[expose] public section

namespace HaplotypeCuts

variable {J : Type*}

structure Plan (J : Type*) where
  pool : Vertices J
  paid : Vertices J

def Valid (S : Finset (Genotype J)) (d : Genotype J → Bool) (A : Plan J) : Prop :=
  Perfect A.pool ∧ ∀ g ∈ S, ∃ u ∈ A.pool, ∃ v ∈ A.pool,
    blend u v = g ∧ u ∈ A.paid ∧ (d g → v ∈ A.paid)

def Exact (S : Finset (Genotype J)) (d : Genotype J → Bool) : Option (Plan J) → Prop
  | none => ∀ H, ¬ Pays S d H
  | some A => Valid S d A ∧ ∀ H, Pays S d H → A.paid.card ≤ H.card

def Optimal (S : Finset (Genotype J)) : Option (Vertices J) → Prop
  | none => ∀ p, ¬ MPPH S p
  | some X => Perfect X ∧ Covers S X ∧ ∀ p, MPPH S p → X.card ≤ p

variable [Fintype J]

instance (S : Finset (Genotype J)) (g : Genotype J) (i : J) (c : Bool) :
    Decidable (Pendant S g i c) := by
  unfold Pendant
  infer_instance

instance (P : Vertices J) : Decidable (Perfect P) := by
  unfold Perfect Missing
  infer_instance

def Meets (b : Bool) (e X : Vertices J) : Prop := X.Nonempty ∧ (b → e ⊆ X)

instance (b : Bool) (e X : Vertices J) : Decidable (Meets b e X) := by
  unfold Meets
  infer_instance

def unitPrice (x : Haplotype J) := tabulate {x} Finset.card

def penalty (m : ℕ) (b : Bool) (e : Vertices J) :=
  tabulate e (fun X => if Meets b e X then 0 else m + 1)

abbrev Peel (J : Type*) := Genotype J × J × Bool

def options (S : Finset (Genotype J)) : Finset (Peel J) :=
  (S ×ˢ (Finset.univ ×ˢ Finset.univ)).filter fun t => Pendant S t.1 t.2.1 t.2.2

variable [LinearOrder J]

def objective (S : Finset (Genotype J)) (d : Genotype J → Bool) : Tables J :=
  let V := support S
  V.val.map unitPrice + S.val.map (fun g => penalty V.card (d g) (phaseEdge S g))

def finish (pick : Pick (Haplotype J)) (S : Finset (Genotype J))
    (d : Genotype J → Bool) : Option (Plan J) :=
  if Perfect (support S) then
    some ⟨support S, minimize pick (support S) (phaseGraph S) (objective S d)⟩
  else none

def expand (pick : Pick (Haplotype J)) (d : Genotype J → Bool) (g : Genotype J)
    (i : J) (c : Bool) (A : Plan J) : Plan J :=
  let f := Function.update g i (fixed c)
  let U := A.pool.filter fun u => u ∈ A.paid ∧ ∃ v ∈ A.pool, blend u v = f
  let a := if h : U.Nonempty then (pick U h).val else fun _ => false
  let w := Function.update (otherHaplotype f a) i (!c)
  ⟨insert w (A.pool.filter fun x => x i = c), if d g then insert w A.paid else A.paid⟩

/-- A recursive call fixes a column and reduces the number of active sites. -/
def solve (pick : Pick (Haplotype J)) (step : Pick (Peel J)) :
    ℕ → Finset (Genotype J) → (Genotype J → Bool) → Option (Plan J)
  | 0, S, d => finish pick S d
  | n + 1, S, d =>
    if h : (options S).Nonempty then
      let t := (step (options S) h).val
      let g := t.1
      let i := t.2.1
      let c := t.2.2
      (solve pick step n (strip S g i c) (relax S d g)).map (expand pick d g i c)
    else finish pick S d

def mpph (pick : Pick (Haplotype J)) (step : Pick (Peel J)) (S : Finset (Genotype J)) :=
  (solve pick step (activeSites S).card S (fun _ => true)).map fun A => A.pool ∩ A.paid

end HaplotypeCuts
