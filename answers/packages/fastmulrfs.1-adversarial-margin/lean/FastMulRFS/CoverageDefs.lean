module
public import FastMulRFS.CounterexampleDefs

@[expose] public section
namespace FastMulRFS.Counterexample
open Finset

/-- Onto mark assignments from k sampled tips to d species, for 1 ≤ d ≤ 4. -/
def ontoMarks (d k : ℕ) : ℚ :=
  if k = 0 then 0 else
  match d with
  | 1 => 1
  | 2 => 2^k - 2
  | 3 => 3^k - 3*2^k + 3
  | 4 => 4^k - 4*3^k + 6*2^k - 4
  | _ => 0

/-- YHK clade coefficient for m tips and a fixed set of n ingroup species.
The oriented side away from the outgroup has d species. -/
def markedClade (m n d : ℕ) : ℚ :=
  ∑ k ∈ range m, ontoMarks d k * ontoMarks (n-d) (m-k) / (k * ((k : ℚ)+1))

def core : Finset Taxon := {2,3,4,5,6}
def coreA : Finset Taxon := insert 0 core
def coreB : Finset Taxon := insert 1 core
def informativeSets : Finset (Finset Taxon) := {core, coreA, coreB, univ}

noncomputable section

def denseBirth (C : ℝ) : ℝ := 1/C^4
def denseSurvival (C : ℝ) : ℝ := 1/C^3
def denseMass (C : ℝ) (j : ℕ) : ℝ :=
  thinningMass (denseBirth C) (exactlyOne (denseSurvival C)) j
def cladeFactor (C : ℝ) (j : ℕ) : ℝ :=
  denseMass C j * (2*(j+1) / 6^(j+1))

/-- Marginals of a thinned Yule genealogy with iid uniform ingroup marks
and a fixed outgroup. The index j counts tips in excess of one. -/
structure CoverageContract {Ω : Type*} [Fintype Ω] (μ : FamilyLaw Ω)
    (actual ideal : Ω → Observation Split) (seen marks : Ω → Finset Taxon)
    (bad : Ω → Prop) (C : ℝ) : Prop where
  outside : ∀ x, ¬ bad x → actual x = ideal x ∧ seen x = marks x
  defect : eventMass μ bad ≤ defectProbability (denseBirth C) (denseSurvival C) 0 + 1/C^2
  absence : ∀ i ∈ ingroup, eventMass μ (fun x => i ∉ seen x) ≤
    geometricPGF (denseBirth C) (1 - denseSurvival C) + 1/C^2
  anchor : ∀ x, 6 ∈ seen x ∧ 6 ∈ marks x
  valid : ∀ x, ValidAt (ideal x) (marks x)
  exchange : ∀ R : Finset Taxon, 6 ∈ R → 2 ∈ R → 3 ∈ R → (4 ∈ R ↔ 5 ∉ R) →
    sliceMarginal μ (fun x => marks x = R) ideal (projectSplit R cladeTwo) =
      sliceMarginal μ (fun x => marks x = R) ideal (projectSplit R cladeThree)
  clade : ∀ R ∈ informativeSets, ∀ d : ℕ, d = 2 ∨ d = 3 →
    HasSum (fun j => cladeFactor C j * markedClade (j+1) (R.card-1) d)
      (sliceMarginal μ (fun x => marks x = R) ideal
        (projectSplit R (if d = 2 then cladeTwo else cladeThree)))
  visible : ∃ v : ℕ → ℝ,
    HasSum (fun j => denseMass C j * v j) (eventMass μ (fun x => (ideal x).splits ≠ ∅)) ∧
    ∀ j, v j ≤ 128 * (j+1) * (5/6 : ℝ)^(j+1)
  witness : 0 < eventMass μ (fun x => seen x = univ ∧ FullWitness rivalSplits (actual x))

end
end FastMulRFS.Counterexample
