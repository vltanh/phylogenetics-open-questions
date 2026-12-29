module

public import AffineSP.Defs

public section

namespace AffineSP

theorem two_excursions_interact :
    departures reference reference = 0 ∧ departures reference firstEdit = 1 ∧
    departures reference secondEdit = 1 ∧ departures reference bothEdits = 2 ∧
    fixtureCost reference = 12 ∧ fixtureCost firstEdit = 16 ∧
    fixtureCost secondEdit = 16 ∧ fixtureCost bothEdits = 19 := by
  decide +kernel

theorem anchored_excursion_costs :
    departures anchoredReference anchoredFirst = 1 ∧
    departures anchoredReference anchoredSecond = 1 ∧
    departures anchoredReference anchoredBoth = 2 ∧
    anchoredCost anchoredReference = 11 ∧ anchoredCost anchoredFirst = 19 ∧
    anchoredCost anchoredSecond = 19 ∧ anchoredCost anchoredBoth = 26 := by
  decide +kernel

end AffineSP
