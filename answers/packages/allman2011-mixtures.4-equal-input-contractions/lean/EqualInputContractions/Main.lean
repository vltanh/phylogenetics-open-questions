import EqualInputContractions.Fibre

namespace EqualInputContractions

lemma canonical_correct {m : Mass} (hm : Good m) {u : ℝ} (hu : Admissible m u) :
    Interior (canonical m u) ∧ mixMass (canonical m u) = m ∧
      extractU (canonical m u) = u ∧ extractAlpha (canonical m u) = splitAlpha m u :=
  reconstruction_correct hm (admissible_split hm hu)

theorem mass_fibre {m : Mass} (hm : Good m) (p : Mix) :
    (Interior p ∧ mixMass p = m) ↔
      ∃! u : ℝ, Admissible m u ∧ canonical m u = p := by
  constructor
  · rintro ⟨hp,he⟩
    have hs : Split m (extractU p) (extractAlpha p) := by
      simpa only [he] using extract_split p hp
    have hu := split_admissible hm hs
    have hα := split_unique hm hs
    have hrec : canonical m (extractU p) = p := by
      dsimp [canonical]
      rw [← hα, ← he]
      exact reconstruction_inverse p hp
    refine ⟨extractU p,⟨hu,hrec⟩,?_⟩
    intro u h
    have hc := (canonical_correct hm h.1).2.2.1
    rw [h.2] at hc
    exact hc.symm
  · rintro ⟨u,⟨hu,hp⟩,_⟩
    rw [← hp]
    exact ⟨(canonical_correct hm hu).1,(canonical_correct hm hu).2.1⟩

theorem equal_input_mimicking {S : Type*} [DecidableEq S] (π : S → ℝ)
    {a b c : ℝ} (ha : a ∈ Set.Ioo 0 1) (hb : b ∈ Set.Ioo 0 1)
    (hc : c ∈ Set.Ioo 0 1) :
    ∃ p : Mix, Interior p ∧ starLaw π a b c = mixLaw π p := by
  let m := starMass a b c
  have hm : Good m := star_positive ha hb hc
  have hl : 0 < m.A*m.B/m.E := (admissible_intervals hm).1
  let u := (m.A*m.B/m.E)/2
  have hu : Admissible m u := Or.inl ⟨by dsimp [u]; positivity,by dsimp [u]; linarith⟩
  have hp := canonical_correct hm hu
  refine ⟨canonical m u,hp.1,?_⟩
  rw [← law_mixMass, hp.2.1]
  rfl

theorem observable_fibre {S : Type*} [DecidableEq S] (π : S → ℝ)
    (hπ : EmissionInjective π) {m : Mass} (hm : Good m) (p : Mix) :
    (Interior p ∧ mixLaw π p = law π m) ↔
      ∃! u : ℝ, Admissible m u ∧ canonical m u = p := by
  rw [← mass_fibre hm p]
  constructor
  · rintro ⟨hp,he⟩
    refine ⟨hp,hπ ?_⟩
    change law π (mixMass p) = law π m
    exact (law_mixMass π p).trans he
  · rintro ⟨hp,he⟩
    refine ⟨hp,?_⟩
    rw [← law_mixMass,he]

theorem single_contraction_impossible {S : Type*} [DecidableEq S] (π : S → ℝ)
    (hπ : EmissionInjective π) {a b c : ℝ}
    (ha : a ∈ Set.Ioo 0 1) (hb : b ∈ Set.Ioo 0 1) (hc : c ∈ Set.Ioo 0 1)
    (x y z w : ℝ) :
    starLaw π a b c ≠ starLaw π 1 x y ∧
      starLaw π a b c ≠ starLaw π z 1 w := by
  have hm := star_positive ha hb hc
  constructor
  · intro h
    have he : starMass a b c = starMass 1 x y := hπ h
    have hz : (starMass a b c).C = 0 := by
      have h' := congrArg Mass.C he
      simpa only [starMass, sub_self, mul_zero] using h'
    have hpos := hm.2.2.1
    linarith
  · intro h
    have he : starMass a b c = starMass z 1 w := hπ h
    have hz : (starMass a b c).B = 0 := by
      have h' := congrArg Mass.B he
      simpa only [starMass, sub_self, mul_zero] using h'
    have hpos := hm.2.1
    linarith

end EqualInputContractions
