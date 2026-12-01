module

public import ConcatenationNNI.Quantitative
public import ConcatenationNNI.Transfer

/-! Main source-reviewed statements are proved in `Fitch`, `Bias`, `Quantitative`, and `Transfer`. The application to
MSC-generated alignments uses Roch--Steel's published Claims 1--6, identified explicitly in the
paper. No definition in this project represents those stochastic claims as proved. -/

@[expose] public section

noncomputable section
namespace ConcatenationNNI

/-- Paper Theorem 4.4(c): a uniform coefficient certificate at every taxon count. -/
theorem all_taxon_uniform_certificate {n : ℕ} (hn : 6 ≤ n) :
    ∃ C D : Tree, leaves (worse C D) = n ∧ leaves (better C D) = n ∧
      (1 : ℝ)/60 ≤ firstOrderGap C D := by
  rcases all_taxon_certificate hn with ⟨C, D, hZ, hY, hgap⟩
  rcases (firstOrderGap_pos_iff C D).mp hgap with ⟨hC, hD⟩
  exact ⟨C, D, hZ, hY, firstOrderGap_ge_one_sixtieth C D hC hD⟩

end ConcatenationNNI
