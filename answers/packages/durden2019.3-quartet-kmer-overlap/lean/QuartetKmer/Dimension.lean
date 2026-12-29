module

public import QuartetKmer.Results

@[expose] public section
namespace QuartetKmer

section

open Finset

theorem source_realization (k m : ℕ) (p : E) (hp : p ∈ positiveDomain) :
    ∃ a ∈ sourceDomain, sourceDistances k m sourcePath12 a = expectedDistance k m (merChart12 k p) ∧
      sourceDistances k m sourcePath14 a = expectedDistance k m (merChart14 k p) := by
  let a : E := ![p 0, p 1, p 2, p 3, 1 - p 4, 3 * p 5 / 8]
  have ha : a ∈ sourceDomain := by
    rcases hp with ⟨⟨h0, h0', h1, h1', h2, h2', h3, h3', h4, hs⟩, hh⟩
    have hh' : 0 < p 4 := hh
    refine ⟨h0,h0'.le,h1,h1'.le,h2,h2'.le,h3,h3'.le,sub_pos.mpr h4,?_,?_⟩
    · change 1 - p 4 ≤ 1
      linarith
    · change 0 < 3 * p 5 / 8
      positivity
  have hs : 8 * a 5 / 3 = p 5 := by simp [a]; ring
  refine ⟨a, ha, ?_, ?_⟩
  · ext i
    rw [← show expectedDistance k m (fun t => merSignal k (8*a 5/3) (sourcePath12 a t)) i =
      sourceDistances k m sourcePath12 a i from source_formula k m (a 5) (sourcePath12 a) i, hs]
    rfl
  · ext i
    rw [← show expectedDistance k m (fun t => merSignal k (8*a 5/3) (sourcePath14 a t)) i =
      sourceDistances k m sourcePath14 a i from source_formula k m (a 5) (sourcePath14 a) i, hs]
    rfl

theorem source_open_overlap (k m : ℕ) (hk : 2 ≤ k) (hkm : k ≤ m) :
    ∃ W : Set E, IsOpen W ∧ W.Nonempty ∧
      W ⊆ sourceImage k m sourcePath12 ∩ sourceImage k m sourcePath14 := by
  obtain ⟨W, ho, hn, hw⟩ :=
    band_expected_distance_overlap k m hk hkm 1 1 1 zero_lt_one zero_lt_one zero_lt_one
  refine ⟨W, ho, hn, ?_⟩
  intro z hz
  obtain ⟨⟨p, hp, hpz⟩, ⟨q, hq, hqz⟩⟩ := hw hz
  obtain ⟨a, ha, hap, _⟩ := source_realization k m p hp.1
  obtain ⟨b, hb, _, hbq⟩ := source_realization k m q hq.1
  exact ⟨⟨a, ha, hap.trans hpz⟩, ⟨b, hb, hbq.trans hqz⟩⟩

theorem dimension_of_open_subset (X W : Set E) (ho : IsOpen W) (hn : W.Nonempty)
    (hw : W ⊆ X) : coordinateDimension X = 6 := by
  let S := {d : ℕ | ∃ f : Fin d → Fin 6, Function.Injective f ∧
    (interior ((fun y : E => fun i => y (f i)) '' X)).Nonempty}
  have h : 6 ∈ upperBounds S := by
    rintro d ⟨f, hf, _⟩
    simpa using Fintype.card_le_of_injective f hf
  change sSup S = 6
  refine le_antisymm (csSup_le' h) (le_csSup ⟨6,h⟩ ?_)
  refine ⟨id, Function.injective_id, ?_⟩
  change (interior ((id : E → E) '' X)).Nonempty
  rw [Set.image_id]
  exact hn.mono (interior_maximal hw ho)

theorem definition_4_1_fails (k m : ℕ) (hk : 2 ≤ k) (hkm : k ≤ m) :
    coordinateDimension (sourceImage k m sourcePath12) = 6 ∧
    coordinateDimension (sourceImage k m sourcePath14) = 6 ∧
    coordinateDimension (sourceImage k m sourcePath12 ∩ sourceImage k m sourcePath14) = 6 ∧
    ¬ coordinateDimension (sourceImage k m sourcePath12 ∩ sourceImage k m sourcePath14) <
      min (coordinateDimension (sourceImage k m sourcePath12))
        (coordinateDimension (sourceImage k m sourcePath14)) := by
  obtain ⟨W, ho, hn, hw⟩ := source_open_overlap k m hk hkm
  have hl := dimension_of_open_subset _ W ho hn (hw.trans Set.inter_subset_left)
  have hr := dimension_of_open_subset _ W ho hn (hw.trans Set.inter_subset_right)
  have hb := dimension_of_open_subset _ W ho hn hw
  simp [hl, hr, hb]

end

end QuartetKmer
