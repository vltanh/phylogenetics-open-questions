module

public import TemporalRefinement.Observed

@[expose] public section

open Finset
open scoped BigOperators Classical
noncomputable section

namespace TemporalRefinement

variable {X D C : Finset ℕ} {P Q : Profile} {m : Bool} {x y z k j : ℕ} {t u : Row}


def selections (m : Bool) (P : Profile) (k : ℕ) : Finset Attempt :=
  if h : (freePairs P).Nonempty then
    let a := chooseOne _ h
    {(a.1,{a.2})}
  else if (chart P).card ≤ chartBound k then
    options m P (chart P) (level P) k
  else ∅

def plans (m : Bool) : ℕ → Profile → ℕ → Finset Plan
  | 0, _, _ => ∅
  | i+1, P, k =>
    if P.taxa.card = 1 then {[]}
    else (selections m P k).biUnion fun a =>
      (plans m i (restrict P a.1) (k - (a.2.card - 1))).image (List.cons a)

def nodes (m : Bool) : ℕ → Profile → ℕ → ℕ
  | 0, _, _ => 0
  | i+1, P, k =>
    if P.taxa.card = 1 then 1
    else 1 + ∑ a ∈ selections m P k, nodes m i (restrict P a.1) (k - (a.2.card - 1))

def affordable (m : Bool) (P : Profile) (k : ℕ) : Finset ℕ :=
  (range (k+1)).filter fun j => (plans m P.taxa.card P j).Nonempty

def optimal (m : Bool) (P : Profile) (k : ℕ) (s : Plan) : Prop :=
  ∃ j ∈ affordable m P k, s ∈ plans m P.taxa.card P j ∧ ∀ i ∈ affordable m P k, j ≤ i

def workload (m : Bool) (P : Profile) (k : ℕ) : ℕ :=
  ∑ j ∈ range (k+1), nodes m P.taxa.card P j

def workBound (k : ℕ) : ℕ := (k+1) * searchNodes (rankFanout k) k

def trialBill (P : Profile) (k : ℕ) : ℕ :=
  if (freePairs P).Nonempty then 0
  else if (chart P).card ≤ chartBound k then
    ∑ x ∈ nearEnds (chart P) (level P) k,
      ∑ e ∈ trials (chart P) (level P) x k, (1 + ∑ A ∈ e.1, A.card)
  else 0

def charges (m : Bool) : ℕ → Profile → ℕ → ℕ
  | 0, _, _ => 0
  | i+1, P, k =>
    if P.taxa.card = 1 then 1
    else (1 + trialBill P k) + ∑ a ∈ selections m P k,
      charges m i (restrict P a.1) (k - (a.2.card - 1))

def total (m : Bool) (P : Profile) (k : ℕ) :=
  ∑ j ∈ range (k+1), charges m P.taxa.card P j

def nodeCost (n k : ℕ) := 1 + n * (trialBound k * (1+n))

end TemporalRefinement
