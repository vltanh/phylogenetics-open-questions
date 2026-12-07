import SuperquartetAmbiguity.Defs

noncomputable section

namespace SuperquartetAmbiguity

theorem normalized_box_iff (b : Box) (p : Row) :
    RowPoly b p ↔ ∃ L : Row, InBox b L ∧ normalize L = p := by
  sorry

theorem normalization_scale_iff (b : Box) (p : Row) :
    RowPoly b p ↔ LiftedPoly b p := by
  sorry

theorem corner_extrema (b : Box) (c : Row) :
    ∃ lo hi : Row, Corner b lo ∧ Corner b hi ∧
      ∀ L : Row, InBox b L → weighted c lo ≤ weighted c L ∧ weighted c L ≤ weighted c hi := by
  sorry

variable {Q E : Type*} [DecidableEq Q] [LinearOrder E]

omit [DecidableEq Q] [LinearOrder E] in
theorem aggregate_corner_extrema (boxes : Q → Box) (s : Stage Q E) (a b : E) :
    ∃ lo hi : Q → Row,
      (∀ q, Corner (boxes q) (lo q) ∧ Corner (boxes q) (hi q)) ∧
      ∀ L : Q → Row, (∀ q, InBox (boxes q) (L q)) →
        score s (fun q => normalize (lo q)) a - score s (fun q => normalize (lo q)) b ≤
          score s (fun q => normalize (L q)) a - score s (fun q => normalize (L q)) b ∧
        score s (fun q => normalize (L q)) a - score s (fun q => normalize (L q)) b ≤
          score s (fun q => normalize (hi q)) a - score s (fun q => normalize (hi q)) b := by
  sorry

theorem prefix_program_iff (boxes : Q → Box) (keys : Finset Q)
    (history : List (Stage Q E)) (keysCover : ∀ s ∈ history, s.keys ⊆ keys) :
    Program boxes keys history ↔ Realized boxes history := by
  sorry

theorem output_set_exact {T : Type*} (boxes : Q → Box)
    (histories : Set (List (Stage Q E))) (topology : List (Stage Q E) → T)
    (keys : List (Stage Q E) → Finset Q)
    (keysCover : ∀ history ∈ histories, ∀ s ∈ history, s.keys ⊆ keys history) :
    {t | ∃ h ∈ histories, topology h = t ∧ Program boxes (keys h) h} =
      {t | ∃ h ∈ histories, topology h = t ∧ Realized boxes h} := by
  sorry

omit [DecidableEq Q] in
theorem target_cherry_strict (H : ℝ) (height : 1 < H)
    (cherry other : Finset Q) (nEqual : cherry.card = other.card)
    (displays : Q → Prop) [DecidablePred displays]
    (discordant : ∃ q ∈ other, ¬ displays q) :
    (∑ q ∈ other, if displays q then H / (H+2) else 1 / (H+2)) <
      (∑ _q ∈ cherry, H / (H+2)) := by
  sorry

theorem shared_row_excludes_prefix (x : ℝ)
    (first : 0 ≤ (4247 : ℝ)/9360 - x)
    (second : 0 < x - (97 : ℝ)/180) : False := by
  sorry

end SuperquartetAmbiguity
