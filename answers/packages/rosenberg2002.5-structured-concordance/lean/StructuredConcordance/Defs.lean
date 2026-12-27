module

public import Mathlib

@[expose] public section

open scoped BigOperators

namespace StructuredConcordance

def occupants {I D C : Type*} [Fintype I] [DecidableEq D] [DecidableEq C]
    (position : I → D) (typeOf : I → C) (deme : D) (kind : C) : Finset I :=
  Finset.univ.filter (fun i => position i = deme ∧ typeOf i = kind)

def count {I D C : Type*} [Fintype I] [DecidableEq D] [DecidableEq C]
    (position : I → D) (typeOf : I → C) (deme : D) (kind : C) : ℕ :=
  (occupants position typeOf deme kind).card

def pairsWithin {I : Type*} [LinearOrder I] (lineages : Finset I) : Finset (I × I) :=
  (lineages.product lineages).filter (fun ij => ij.1 < ij.2)

noncomputable def countBoundary
    {I D E C : Type*} [Fintype I] [Fintype E] [Fintype C] [DecidableEq E] [DecidableEq C]
    (position : I → D) (typeOf : I → C) (kernel : D → E → ℝ) (target : E → C → ℕ) : ℝ := by
  classical
  exact ∑ ending : I → E,
    if (fun e c => count ending typeOf e c) = target then
      ∏ i : I, kernel (position i) (ending i)
    else 0

noncomputable def pushCount {S T : Type*} [Fintype S] [DecidableEq T]
    (project : S → T) (p : S → ℝ) (t : T) : ℝ :=
  ∑ s ∈ Finset.univ.filter (fun s => project s = t), p s

noncomputable def forward {S : Type*} [Fintype S]
    (p : S → ℝ) (q : S → S → ℝ) (u : S) : ℝ :=
  ∑ s, p s * q s u

end StructuredConcordance
