module
public import BlockInformation.Defs

@[expose] public section
namespace BlockInformationProof
open scoped BigOperators
open BlockInformation Filter

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem exact_site_information : siteInformation = 57 / 52 := by
  decide +kernel

theorem contrast_row_sum (i : Fin 4) : (∑ j : Fin 4, splitContrast i j) = 0 := by
  fin_cases i <;> decide +kernel

theorem exact_gaussian_information : gaussianInformation = 4 / 3 := by
  decide +kernel

end BlockInformationProof
