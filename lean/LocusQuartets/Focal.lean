module

public import LocusQuartets.Draw

@[expose] public noncomputable section

namespace LocusQuartets.Focal

open Root Kingman

/-- Name the two affected species first, then order the remaining two
so that the two score entries refer to the desired comparison. -/
def compare (g : Split → Split → ℝ) (s : Split) :=
  match s with
  | .xy => g .xy .xz
  | .xz => g .xz .xy
  | .xw => g .xz .xw

/-- Actual subtrees borne by the root lineages. Each may have any
internal binary shape on its prescribed gene copies. -/
structure Below (m : ℕ) (desc : ℕ → ℕ) where
  genes : ℕ → Tree
  correct : ∀ i ∈ lineages m, (genes (2^i)).On (desc (2^i))

def Below.test {m : ℕ} {desc : ℕ → ℕ} (d : Below m desc) (pat : Pattern)
    (agg : Bool) (s : Split) (f : ℝ → ℝ) :=
  compare (fun a b => ranked (forestTest (selectionTest pat agg a b f ∘ decorate d.genes)
    (initial m)) (size m) []) s

/-- Conditional draws of the daughter shapes at the designated births. -/
structure Daughters where
  separate : ∀ i j, Draw (Below (mask i j) (doublesDesc i j))
  common : ∀ i, Draw (Below (centralMask i) (centralDesc i))

variable (d : Daughters) (agg : Bool)

def Daughters.twice (i j : Bool) (s : Split) (f : ℝ → ℝ) :=
  (d.separate i j).run fun a => a.test doublesPhysical agg s f

def Daughters.once (extra : Bool) (s : Split) (f : ℝ → ℝ) :=
  (d.common extra).run fun a => a.test centralPhysical agg s f

theorem Daughters.twice_eq (i j : Bool) (s : Split) (f : ℝ → ℝ) :
    d.twice agg i j s f = distinct agg i j s f := by
  refine Draw.run_const _ _ _ fun a => ?_
  cases s <;> exact ranked_doubles_copy a.correct _ _ _ _

theorem Daughters.once_eq (i : Bool) (s : Split) (f : ℝ → ℝ) :
    d.once agg i s f = shared agg i s f := by
  refine Draw.run_const _ _ _ fun a => ?_
  cases s <;> exact ranked_central_copy a.correct _ _ _ _

/-- Marked resolution after ordinary mergers. The masks can include
arbitrary additional, neutral lineages. -/
structure Plain where
  separate : ℕ
  together : ℕ
  both : Bool
  allFour : separate &&& 15 = 15
  allGroups : together &&& mergedMask both = mergedMask both

def Plain.test (a : Plain) (resolved : Bool) (agg : Bool) (s : Split) (f : ℝ → ℝ) :=
  let m := if resolved then a.together else a.separate
  let p := if resolved then merged a.both else unmerged
  compare (fun i j => ranked (forestTest (selectionTest p agg i j f) (initial m))
    (size m) []) s

theorem Plain.separate_test (a : Plain) (s : Split) (f : ℝ → ℝ) :
    a.test false agg s f = fair f := by
  have hp : 0 < a.separate :=
    lt_of_lt_of_le (by rw [a.allFour]; decide : 0 < a.separate &&& 15) Nat.and_le_left
  cases s <;> simp only [test,compare,Bool.false_eq_true,ite_false,ranked_selections _ _ _ _ _ _ hp]
  all_goals exact unmerged_fair a.allFour _ _ _ (by decide) f

theorem Plain.together_test (a : Plain) (s : Split) (f : ℝ → ℝ) :
    a.test true agg s f = f (sign s) := by
  have hp : 0 < a.together :=
    lt_of_lt_of_le (by rw [a.allGroups]; cases a.both <;> decide :
      0 < a.together &&& mergedMask a.both) Nat.and_le_left
  have h (i j : Split) (h : i ≠ j) := merged_fixed a.allGroups agg i j h f
  cases s <;> simp only [test,compare,ite_true,ranked_selections _ _ _ _ _ _ hp]
  · rw [h _ _ (by decide)]; simp [sign]
  · rw [h _ _ (by decide)]; simp [sign]
  · rw [h _ _ (by decide)]; simp [sign]

end LocusQuartets.Focal
