module

public import AstralRatio.Restrict
public import AstralRatio.Score

@[expose] public section

namespace AstralRatio

open AstralHierarchy

instance separatesDecidable (S : Finset (Fin 4)) (a b c d : Fin 4) :
    Decidable (Separates S a b c d) := by
  unfold Separates
  infer_instance

instance optDisplaysDecidable (t : Option (AstralHierarchy.Tree (Fin 4))) (a b c d : Fin 4) :
    Decidable (OptDisplays t a b c d) := by
  unfold OptDisplays
  infer_instance

/-- Four retained taxa in their order P,B,C,D; if the outgroup is retained,
    it is the last coordinate and is absent from the rooted hierarchy. -/
def fourLabels : List (Fin 4) := [0, 1, 2, 3]

def aLabels (a : Fin 5) : List (Fin 4) := fourLabels.take a.val
def cLabels (a c : Fin 5) : List (Fin 4) := (fourLabels.drop a.val).take c.val
def dLabels (a c : Fin 5) (outgroup : Bool) : List (Fin 4) :=
  (fourLabels.drop (a.val + c.val)).take
    ((if outgroup then 3 else 4) - (a.val + c.val))

def diagramValid (a c : Fin 5) (outgroup : Bool) : Prop :=
  a.val + c.val ≤ 4 ∧ (outgroup = true → a.val + c.val ≤ 3)

instance diagramValidDecidable (a c : Fin 5) (r : Bool) :
    Decidable (diagramValid a c r) := by
  unfold diagramValid
  infer_instance

def listTree (xs : List (Fin 4)) : Option (AstralHierarchy.Tree (Fin 4)) := prependOpt xs none

def smallCentral (a c : Fin 5) (outgroup : Bool) : Option (AstralHierarchy.Tree (Fin 4)) :=
  prependOpt (dLabels a c outgroup) (join (listTree (aLabels a)) (listTree (cLabels a c)))

def smallMoved (a c : Fin 5) (outgroup : Bool) (mover : Fin 4) :
    Option (AstralHierarchy.Tree (Fin 4)) :=
  prependOpt (dLabels a c outgroup)
    (join (listTree ((aLabels a).filter (fun x => x ≠ mover)))
      (join (some (.leaf mover)) (listTree (cLabels a c))))

def rawState (t : Option (AstralHierarchy.Tree (Fin 4))) : Fin 4 :=
  if OptDisplays t 0 1 2 3 then 0 else
  if OptDisplays t 0 2 1 3 then 1 else
  if OptDisplays t 0 3 1 2 then 2 else 3

def exceptionalPositions (a c : Fin 5) : Finset (Fin 4) :=
  if a.val = 4 then {2, 3} else
  if a.val = 3 then {1, 2} else
  if a.val = 2 ∧ c.val = 1 then {0, 1} else ∅

/-- This is a bounded *restriction* lemma. It verifies the complete catalogue
    of at-most-four-leaf diagrams, not trees with a fixed global taxon count.
    Restrict.lean supplies the uniform graph-to-diagram reduction. `decide`
    uses kernel reduction, not a native-decide axiom or a computation oracle. -/
theorem small_chart_complete :
    ∀ (a c : Fin 5) (r : Bool), diagramValid a c r →
      (rawState (smallCentral a c r)).val < 3 ∧
      (∀ x : Fin 4, x.val < a.val →
        (rawState (smallMoved a c r x)).val < 3 ∧
        (rawState (smallMoved a c r x) = rawState (smallCentral a c r) ↔
          x ∉ exceptionalPositions a c)) ∧
      (∀ x y : Fin 4, x ≠ y → x ∈ exceptionalPositions a c →
        y ∈ exceptionalPositions a c →
        rawState (smallMoved a c r x) ≠ rawState (smallMoved a c r y)) := by
  decide

/-- Three changing patterns: two A leaves with one C and one D; three A
    leaves with one outside leaf; four A leaves. -/
def distributionErrors (p b c d : ℕ) : ℕ :=
  if p + b = 2 ∧ c = 1 ∧ d = 1 then p else
  if p + b = 3 ∧ c + d = 1 then p - 1 else
  if p + b = 4 then p - 2 else 0

def movablePositions (p : Fin 5) : Finset (Fin 4) :=
  Finset.univ.filter (fun i => i.val < p.val)

theorem exceptional_count :
    ∀ (p b c d : Fin 5) (hsum : p.val + b.val + c.val + d.val = 4),
      (exceptionalPositions ⟨p.val + b.val, by omega⟩ c ∩ movablePositions p).card =
        distributionErrors p.val b.val c.val d.val := by
  decide

theorem errors_at_most_two (p b c d : ℕ) (hsum : p+b+c+d=4) :
    distributionErrors p b c d ≤ 2 := by
  unfold distributionErrors
  split_ifs <;> omega

def delta (x y : Fin 4) : ℤ := if x = y then 0 else 1

/-- The k-dependent part of a quartet's cost is k·delta(truth,target).
    The remaining correction comes only from movable taxa present in it. -/
def smallCorrection (p a c : Fin 5) (r : Bool) (target : Fin 4) : ℤ :=
  ∑ x : Fin 4, if x.val < p.val then
    delta (rawState (smallMoved a c r x)) target -
      delta (rawState (smallCentral a c r)) target else 0

theorem small_cost_chart :
    ∀ (p b c d : Fin 5) (hsum : p.val+b.val+c.val+d.val=4)
      (r : Bool), (r = true → 1 ≤ d.val) →
      let a : Fin 5 := ⟨p.val+b.val, by omega⟩
      let truth := rawState (smallCentral a c r)
      smallCorrection p a c r truth =
          (distributionErrors p.val b.val c.val d.val : ℤ) ∧
      (∀ target : Fin 4, target ≠ truth →
        -1 ≤ smallCorrection p a c r target ∧ smallCorrection p a c r target ≤ 0) ∧
      (∀ x : Fin 4, x.val < p.val →
        rawState (smallMoved a c r x) ≠ truth →
        smallCorrection p a c r (rawState (smallMoved a c r x)) = -1) := by
  decide

/-- The first A leaf changes only central two-A/C/D supports. -/
theorem first_mover_chart :
    ∀ (a c : Fin 5) (r : Bool), diagramValid a c r → 1 ≤ a.val →
      (rawState (smallMoved a c r 0) ≠ rawState (smallCentral a c r) ↔
        a.val = 2 ∧ c.val = 1) := by
  decide

theorem central_mover_chart :
    ∀ (r : Bool) (x : Fin 4), x.val < 2 →
      rawState (smallMoved 2 1 r x) = if x = 0 then 1 else 2 := by
  decide

theorem central_truth_chart :
    ∀ (r : Bool), rawState (smallCentral 2 1 r) = 0 := by
  decide

end AstralRatio
