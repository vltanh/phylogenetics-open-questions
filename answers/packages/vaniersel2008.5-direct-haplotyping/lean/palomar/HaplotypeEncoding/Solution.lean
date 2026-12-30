module

public import HaplotypeEncoding.Results

noncomputable section

public section

namespace HaplotypeEncodingChallenge

open HaplotypeEncoding

variable {n m q t : ℕ}

theorem affine_phase_space (G : GenoMatrix n m) (anchor : Fin n → Option (Fin m))
    (ha : IsAnchor G anchor) :
    PhaseSpace G anchor = ∅ ∨
      ∃ (x₀ : PhaseCoords n m) (V : Submodule (ZMod 2) (PhaseCoords n m)),
        PhaseSpace G anchor = {x | x - x₀ ∈ V} := by
  exact HaplotypeEncoding.affine_phase_space G anchor ha

theorem tag_criterion (G : GenoMatrix n m) (hF : ∃ a b, FeasiblePhase G a b) :
    Containment G ↔ ∃ (u : ℕ) (tag : Fin n → Hap u),
      TagsPreserveShares G tag ∧ TagsMakePrivate G tag := by
  exact HaplotypeEncoding.tag_criterion G hF

theorem tagged_optimum (G : GenoMatrix n m) (tag : Fin n → Hap t)
    (hF : ∃ a b, FeasiblePhase G a b) (hI : RowIndependent G) (hC : Containment G)
    (ht : ∀ i j, tag i = tag j ↔ SameComponent G i j) :
    (∀ B, Threshold (Tagged G tag) false B ↔ Threshold G true B) ∧
    (∀ i, rowCount (Tagged G tag i) = rowCount (G i)) ∧
    (∀ j : Fin m, colCount (Tagged G tag) (Fin.castAdd t j) = colCount G j) ∧
    (∀ j : Fin t, colCount (Tagged G tag) (Fin.natAdd m j) = 0) := by
  exact HaplotypeEncoding.tagged_optimum G tag hF hI hC ht

theorem strict_gap_example :
    Threshold gapExample false 5 ∧ ¬ Threshold gapExample false 4 ∧
    Threshold gapExample true 6 ∧ ¬ Threshold gapExample true 5 ∧
    RowIndependent gapExample ∧ Containment gapExample ∧
    (∀ i, rowCount (gapExample i) ≤ 3) ∧ (∀ j, colCount gapExample j ≤ 2) := by
  exact HaplotypeEncoding.strict_gap_example

theorem classify_code (k : ℕ) (f : Hap m → Hap q) (encode : Row m → Row q)
    (hk : 2 ≤ k) (hm : k ≤ m) (hinj : Function.Injective f)
    (hfaith : Faithful k f encode) :
    ∃ source : Fin q → SourceBit m,
      (∀ h j, f h j = (source j).eval h) ∧ (∀ i, ∃ j, Copies source i j) ∧
      (∀ g, rowCount g ≤ k →
        rowCount (encode g) = ∑ i ∈ Finset.univ.filter (fun i => g i = .het),
                                copyCount source i) ∧
      (∀ (r : ℕ) (G : GenoMatrix r m), (∀ i, rowCount (G i) ≤ k) → ∀ j,
        colCount (encode ∘ G) j = match source j with
          | .const _ => 0
          | .copy i _ => colCount G i) ∧
      (PhaseSurjective k f encode ↔ ∀ i, copyCount source i = 1) ∧
      ((∀ g, rowCount g ≤ k → rowCount (encode g) ≤ k) ↔
        ∀ i, copyCount source i = 1) := by
  exact HaplotypeEncoding.classify_code k f encode hk hm hinj hfaith

theorem classify_edge_code (f : Hap m → Hap q) (encode : Row m → Row q)
    (hinj : Function.Injective f) (hfaith : Faithful 1 f encode)
    (hbound : ∀ g, rowCount g ≤ 1 → rowCount (encode g) ≤ 1) :
    ∃ source : Fin q → SourceBit m,
      (∀ h j, f h j = (source j).eval h) ∧ (∀ i, copyCount source i = 1) := by
  exact HaplotypeEncoding.classify_edge_code f encode hinj hfaith hbound

theorem copied_code_preserves (k : ℕ) (f : Hap m → Hap q)
    (encode : Row m → Row q) (source : Fin q → SourceBit m)
    (hf : ∀ h j, f h j = (source j).eval h)
    (hc : ∀ i, ∃ j, Copies source i j) (hfaith : Faithful k f encode)
    (G : GenoMatrix n m) (hbound : ∀ i, rowCount (G i) ≤ k) :
    ∀ perfect B, Threshold (encode ∘ G) perfect B ↔ Threshold G perfect B := by
  exact HaplotypeEncoding.copied_code_preserves k f encode source hf hc hfaith G hbound

end HaplotypeEncodingChallenge
