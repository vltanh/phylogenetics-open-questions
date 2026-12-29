module

public import DSelection.Defs
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section
noncomputable section
namespace DSelection

abbrev Slot (ps : List Trial) := Fin (leaveOne ps).length

def slotTrial (ps : List Trial) (i : Slot ps) : Trial := ((leaveOne ps).get i).1
def slotRest (ps : List Trial) (i : Slot ps) : List Trial := ((leaveOne ps).get i).2
def slotT (ps : List Trial) (i : Slot ps) := trialInfo (slotTrial ps i)
def slotD (ps : List Trial) (i : Slot ps) := trialDelta (slotTrial ps i) / slotT ps i
def slotE (ps : List Trial) (i : Slot ps) := reciprocalCount ((slotRest ps i).map trialInfo) 1
def slotK (ps : List Trial) (i j : Slot ps) :=
  reciprocalGap (((slotRest ps i).erase (slotTrial ps j)).map trialInfo)

end DSelection
