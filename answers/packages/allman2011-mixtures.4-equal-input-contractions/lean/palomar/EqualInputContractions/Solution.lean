import EqualInputContractions.Main

namespace EqualInputContractionsChallenge
open EqualInputContractions

-- Lemma 1: gap identity
theorem star_gap (a b c : ℝ) :
    (starMass a b c).E * (starMass a b c).D -
      (starMass a b c).A * ((starMass a b c).B + (starMass a b c).C) =
      a*b*c*(1-a)*(1-b) := by
  exact EqualInputContractions.star_gap a b c

-- Lemma 1: positivity and normalization
theorem star_positive {a b c : ℝ} (ha : a ∈ Set.Ioo 0 1)
    (hb : b ∈ Set.Ioo 0 1) (hc : c ∈ Set.Ioo 0 1) : Good (starMass a b c) := by
  exact EqualInputContractions.star_positive ha hb hc

-- Lemma 1: three-state emission independence
theorem law_injective {S : Type*} [DecidableEq S] (π : S → ℝ)
    (i j k : S) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hi : 0 < π i) (hj : 0 < π j) (hk : 0 < π k) : EmissionInjective π := by
  exact EqualInputContractions.law_injective π i j k hij hik hjk hi hj hk

-- Lemma 1: unequal-frequency emission independence
theorem law_injective_unequal {S : Type*} [DecidableEq S] (π : S → ℝ)
    (i j : S) (hij : i ≠ j) (hi : 0 < π i) (hj : 0 < π j)
    (hne : π i ≠ π j) : EmissionInjective π := by
  exact EqualInputContractions.law_injective_unequal π i j hij hi hj hne

-- Theorem 2: disjoint nonempty intervals
theorem admissible_intervals {m : Mass} (hm : Good m) :
    0 < m.A*m.B/m.E ∧ m.A*m.B/m.E < m.D-m.A*m.C/m.E ∧
      m.D-m.A*m.C/m.E < m.D := by
  exact EqualInputContractions.admissible_intervals hm

-- Theorem 2: exact admissibility and unique scalar split
theorem split_iff_admissible {m : Mass} (hm : Good m) (u α : ℝ) :
    Split m u α ↔ Admissible m u ∧ α = splitAlpha m u := by
  exact EqualInputContractions.split_iff_admissible hm u α

-- Theorem 2: positive reconstruction and exact inverse coordinates
theorem reconstruction_correct {m : Mass} (hm : Good m) {u α : ℝ} (hs : Split m u α) :
    Interior (reconstruct m u α) ∧ mixMass (reconstruct m u α) = m ∧
      extractU (reconstruct m u α) = u ∧ extractAlpha (reconstruct m u α) = α := by
  exact EqualInputContractions.reconstruction_correct hm hs

-- Theorem 2: all original parameters recovered
theorem reconstruction_inverse (p : Mix) (hp : Interior p) :
    reconstruct (mixMass p) (extractU p) (extractAlpha p) = p := by
  exact EqualInputContractions.reconstruction_inverse p hp

-- Theorem 2: complete positive fibre bijection
theorem mass_fibre {m : Mass} (hm : Good m) (p : Mix) :
    (Interior p ∧ mixMass p = m) ↔
      ∃! u : ℝ, Admissible m u ∧ canonical m u = p := by
  exact EqualInputContractions.mass_fibre hm p

-- Theorem 3: every equal-input star is mimicked
theorem equal_input_mimicking {S : Type*} [DecidableEq S] (π : S → ℝ)
    {a b c : ℝ} (ha : a ∈ Set.Ioo 0 1) (hb : b ∈ Set.Ioo 0 1)
    (hc : c ∈ Set.Ioo 0 1) :
    ∃ p : Mix, Interior p ∧ starLaw π a b c = mixLaw π p := by
  exact EqualInputContractions.equal_input_mimicking π ha hb hc

-- Theorem 3: complete observable fibre
theorem observable_fibre {S : Type*} [DecidableEq S] (π : S → ℝ)
    (hπ : EmissionInjective π) {m : Mass} (hm : Good m) (p : Mix) :
    (Interior p ∧ mixLaw π p = law π m) ↔
      ∃! u : ℝ, Admissible m u ∧ canonical m u = p := by
  exact EqualInputContractions.observable_fibre π hπ hm p

-- Theorem 3: two components are necessary
theorem single_contraction_impossible {S : Type*} [DecidableEq S] (π : S → ℝ)
    (hπ : EmissionInjective π) {a b c : ℝ}
    (ha : a ∈ Set.Ioo 0 1) (hb : b ∈ Set.Ioo 0 1) (hc : c ∈ Set.Ioo 0 1)
    (x y z w : ℝ) :
    starLaw π a b c ≠ starLaw π 1 x y ∧
      starLaw π a b c ≠ starLaw π z 1 w := by
  exact EqualInputContractions.single_contraction_impossible π hπ ha hb hc x y z w

-- Theorem 4: common finite attachments preserve the identity
theorem attach_mixture {S Ω : Type*} [Fintype S]
    (K : S → S → S → Ω → ℝ) (P Q : S → S → S → ℝ) (t : ℝ) :
    attach K (fun i j k => t * P i j k + (1-t) * Q i j k) =
      fun ω => t * attach K P ω + (1-t) * attach K Q ω := by
  exact EqualInputContractions.attach_mixture K P Q t

end EqualInputContractionsChallenge
