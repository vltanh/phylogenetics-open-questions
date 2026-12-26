module
public import SiteFilter.Parsimony
@[expose] public noncomputable section
namespace SiteFilter
open Finset
open scoped Classical

theorem allDNA (w : Cuts → ℝ) (hw : ∀ c, 0 ≤ w c) (total : ∑ c, w c = 1) :
    (∑ c, w c * conditionalWrong dna c) ≤ 3/16 := by
  rw [← uniform.1]
  exact site_wrong_le dna (by intro;norm_num [dna]) (by norm_num [dna]) w hw total

theorem varyingDNA (w : Cuts → ℝ) (hw : ∀ c, 0 ≤ w c)
    (keep : ℝ) (positive : 0 < keep)
    (large : ∑ c, w c * variableMass dna (blocks c) ≤ keep) :
    (∑ c, w c * conditionalWrong dna c) / keep ≤ 1/5 := by
  rw [← uniform.2.1]
  exact selected dna (by intro;norm_num [dna]) (by norm_num [dna])
    (by norm_num [variableMass,dna]) w hw keep positive large

theorem dnaBoundary :
    conditionalWrong dna boundaryCuts = 3/16 ∧
    variableMass dna (blocks boundaryCuts) = 15/16 ∧
    conditionalWrong dna boundaryCuts / variableMass dna (blocks boundaryCuts) = 1/5 := by
  refine ⟨(boundary_wrong_mass dna).trans uniform.1,?_,(attain dna).trans uniform.2.1⟩
  rw [show blocks boundaryCuts = 3 by decide +kernel]
  norm_num [variableMass,dna]

end SiteFilter
