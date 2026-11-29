module

public import BinaryPLR.WitnessDefs

@[expose] public section

namespace BinaryPLR

open Tree Event

theorem label_admissible :
    AdmissibleTriple labelSpecies labelMap labelA labelB labelC := by decide +kernel


theorem path_admissible :
    AdmissibleTriple pathSpecies pathMap pathA pathB pathC := by decide +kernel

theorem label_size :
    (leafList labelA).length = 4 ∧ labelSpecies.length = 2 := by decide +kernel

theorem path_size :
    (leafList pathA).length = 5 ∧ pathSpecies.length = 3 := by decide +kernel

/-- Six exact directed-cost checks, independent of the real parameter. -/
theorem label_directed_costs :
    (directedPath labelMap labelA labelB, directedLabel labelA labelB) = (0, 0) ∧
    (directedPath labelMap labelB labelA, directedLabel labelB labelA) = (0, 0) ∧
    (directedPath labelMap labelA labelC, directedLabel labelA labelC) = (0, 2) ∧
    (directedPath labelMap labelC labelA, directedLabel labelC labelA) = (0, 2) ∧
    (directedPath labelMap labelB labelC, directedLabel labelB labelC) = (0, 1) ∧
    (directedPath labelMap labelC labelB, directedLabel labelC labelB) = (0, 2) := by decide +kernel

theorem path_directed_costs :
    (directedPath pathMap pathA pathB, directedLabel pathA pathB) = (0, 0) ∧
    (directedPath pathMap pathB pathA, directedLabel pathB pathA) = (0, 0) ∧
    (directedPath pathMap pathA pathC, directedLabel pathA pathC) = (2, 0) ∧
    (directedPath pathMap pathC pathA, directedLabel pathC pathA) = (0, 0) ∧
    (directedPath pathMap pathB pathC, directedLabel pathB pathC) = (1, 0) ∧
    (directedPath pathMap pathC pathB, directedLabel pathC pathB) = (0, 0) := by decide +kernel

theorem label_component_costs :
    (totalPath labelMap labelA labelB, totalLabel labelA labelB) = (0, 0) ∧
    (totalPath labelMap labelB labelC, totalLabel labelB labelC) = (0, 3) ∧
    (totalPath labelMap labelA labelC, totalLabel labelA labelC) = (0, 4) := by decide +kernel

theorem path_component_costs :
    (totalPath pathMap pathA pathB, totalLabel pathA pathB) = (0, 0) ∧
    (totalPath pathMap pathB pathC, totalLabel pathB pathC) = (1, 0) ∧
    (totalPath pathMap pathA pathC, totalLabel pathA pathC) = (2, 0) := by decide +kernel

theorem positive_label_admissible :
    AdmissibleTriple labelSpecies labelMap labelA positiveLabelB labelC := by decide +kernel

theorem positive_path_admissible :
    AdmissibleTriple pathSpecies pathMap positivePathA positivePathB positivePathC := by decide +kernel

theorem positive_label_component_costs :
    (totalPath labelMap labelA positiveLabelB, totalLabel labelA positiveLabelB) = (0, 2) ∧
    (totalPath labelMap positiveLabelB labelC, totalLabel positiveLabelB labelC) = (0, 1) ∧
    (totalPath labelMap labelA labelC, totalLabel labelA labelC) = (0, 4) := by decide +kernel

theorem positive_path_component_costs :
    (totalPath pathMap positivePathA positivePathB, totalLabel positivePathA positivePathB) = (1, 0) ∧
    (totalPath pathMap positivePathB positivePathC, totalLabel positivePathB positivePathC) = (1, 0) ∧
    (totalPath pathMap positivePathA positivePathC, totalLabel positivePathA positivePathC) = (3, 0) := by decide +kernel

theorem uniform_admissible :
    AdmissibleTriple uniformSpecies uniformMap uniformA uniformB uniformC := by decide +kernel

theorem uniform_size :
    (leafList uniformA).length = 9 ∧ uniformSpecies.length = 5 := by decide +kernel

theorem uniform_component_costs :
    (totalPath uniformMap uniformA uniformB, totalLabel uniformA uniformB) = (1, 2) ∧
    (totalPath uniformMap uniformB uniformC, totalLabel uniformB uniformC) = (1, 1) ∧
    (totalPath uniformMap uniformA uniformC, totalLabel uniformA uniformC) = (3, 4) := by decide +kernel

theorem compact_admissible :
    AdmissibleTriple pathSpecies pathMap compactA compactB compactC := by decide +kernel

theorem compact_size :
    (leafList compactA).length = 5 ∧ pathSpecies.length = 3 := by decide +kernel

theorem compact_component_costs :
    (totalPath pathMap compactA compactB, totalLabel compactA compactB) = (1, 0) ∧
    (totalPath pathMap compactB compactC, totalLabel compactB compactC) = (1, 2) ∧
    (totalPath pathMap compactA compactC, totalLabel compactA compactC) = (3, 3) := by decide +kernel

theorem uniform_directed_costs :
    (directedPath uniformMap uniformA uniformB, directedLabel uniformA uniformB) = (0, 1) ∧
    (directedPath uniformMap uniformB uniformA, directedLabel uniformB uniformA) = (1, 1) ∧
    (directedPath uniformMap uniformA uniformC, directedLabel uniformA uniformC) = (0, 2) ∧
    (directedPath uniformMap uniformC uniformA, directedLabel uniformC uniformA) = (3, 2) ∧
    (directedPath uniformMap uniformB uniformC, directedLabel uniformB uniformC) = (0, 0) ∧
    (directedPath uniformMap uniformC uniformB, directedLabel uniformC uniformB) = (1, 1) := by decide +kernel

theorem compact_directed_costs :
    (directedPath pathMap compactA compactB, directedLabel compactA compactB) = (0, 0) ∧
    (directedPath pathMap compactB compactA, directedLabel compactB compactA) = (1, 0) ∧
    (directedPath pathMap compactA compactC, directedLabel compactA compactC) = (0, 2) ∧
    (directedPath pathMap compactC compactA, directedLabel compactC compactA) = (3, 1) ∧
    (directedPath pathMap compactB compactC, directedLabel compactB compactC) = (0, 1) ∧
    (directedPath pathMap compactC compactB, directedLabel compactC compactB) = (1, 1) := by decide +kernel

end BinaryPLR
