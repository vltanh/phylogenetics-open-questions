import KimuraMimic.Main

namespace KimuraMimicChallenge
open KimuraMimic
noncomputable section
open scoped BigOperators

theorem generator_exponential (a b c : ℝ) :
    NormedSpace.exp (generator a b c) =
      kimura (Real.exp (-2*a)) (Real.exp (-2*b)) (Real.exp (-2*c)) := by
  exact KimuraMimic.generator_exponential a b c

theorem kimura_strictCT {a b c : ℝ}
    (ha : 0 < a ∧ a < 1) (hb : 0 < b ∧ b < 1) (hc : 0 < c ∧ c < 1) :
    StrictCT (kimura a b c) := by
  exact KimuraMimic.kimura_strictCT ha hb hc

theorem jc_strictCT {d : ℝ} (hd : 0 < d ∧ d < 1) :
    StrictCT (jukesCantor d) := by
  exact KimuraMimic.jc_strictCT hd

theorem exact_mimicry (x₁ x₂ x₃ x₄ : State) :
    mixture x₁ x₂ x₃ x₄ = quartet13 targetEdges x₁ x₂ x₃ x₄ := by
  exact KimuraMimic.exact_mimicry x₁ x₂ x₃ x₄

theorem positive_kimura_mimic : PositiveKimuraMimic := by
  exact KimuraMimic.positive_kimura_mimic

theorem all_edges_invertible :
    (∀ a b c e, IsUnit (sourceEdges a b c e)) ∧
    (∀ e, IsUnit (targetEdges e)) := by
  exact KimuraMimic.all_edges_invertible

theorem target_internal_positive :
    0 < -Real.log (targetFidelity 4) / 4 := by
  exact KimuraMimic.target_internal_positive

theorem components_distinct (a b c a' b' c' : Bool)
    (h : ∀ x₁ x₂ x₃ x₄,
      quartet12 (sourceEdges a b c) x₁ x₂ x₃ x₄ =
      quartet12 (sourceEdges a' b' c') x₁ x₂ x₃ x₄) :
    a = a' ∧ b = b' ∧ c = c' := by
  exact KimuraMimic.components_distinct a b c a' b' c' h

theorem quartet12_extend (M : Edges) (C : Kernel) (x₁ x₂ x₃ y : State) :
    quartet12 (extendLast M C) x₁ x₂ x₃ y =
      ∑ z : State, quartet12 M x₁ x₂ x₃ z * C z y := by
  exact KimuraMimic.quartet12_extend M C x₁ x₂ x₃ y

theorem quartet13_extend (M : Edges) (C : Kernel) (x₁ x₂ x₃ y : State) :
    quartet13 (extendLast M C) x₁ x₂ x₃ y =
      ∑ z : State, quartet13 M x₁ x₂ x₃ z * C z y := by
  exact KimuraMimic.quartet13_extend M C x₁ x₂ x₃ y

theorem common_pendant_extension (C : Kernel) (x₁ x₂ x₃ y : State) :
    (∑ a : Bool, ∑ b : Bool, ∑ c : Bool, classWeight a b c *
      quartet12 (extendLast (sourceEdges a b c) C) x₁ x₂ x₃ y) =
      quartet13 (extendLast targetEdges C) x₁ x₂ x₃ y := by
  exact KimuraMimic.common_pendant_extension C x₁ x₂ x₃ y

theorem family_source_continuous {s : ℝ} (hs : 0 < s ∧ s < 1)
    (a b c : Bool) (e : Edge) : StrictCT (familySource s a b c e) := by
  exact KimuraMimic.family_source_continuous hs a b c e

theorem family_target_continuous {s : ℝ} (hs : 0 < s ∧ s < 1)
    (e : Edge) : StrictCT (familyTarget s e) := by
  exact KimuraMimic.family_target_continuous hs e

theorem family_stochastic {s : ℝ} (hs : 0 < s ∧ s < 1) :
    (∀ a b c e, StochasticPositive (familySource s a b c e)) ∧
    (∀ e, StochasticPositive (familyTarget s e)) := by
  exact KimuraMimic.family_stochastic hs

theorem family_exact (s : ℝ) (x₁ x₂ x₃ x₄ : State) :
    familyMixture s x₁ x₂ x₃ x₄ =
      quartet13 (familyTarget s) x₁ x₂ x₃ x₄ := by
  exact KimuraMimic.family_exact s x₁ x₂ x₃ x₄

theorem family_parameter_injective {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (h : familyTarget s 3 0 0 = familyTarget t 3 0 0) : s = t := by
  exact KimuraMimic.family_parameter_injective hs ht h

theorem family_coordinate (s : ℝ) :
    quartet13 (familyTarget s) 0 0 0 0 =
      163169393183/41231686041600 + (903073583427/27487790694400000) * s^2 := by
  exact KimuraMimic.family_coordinate s

theorem family_observed_injective {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (h : ∀ x₁ x₂ x₃ x₄,
      quartet13 (familyTarget s) x₁ x₂ x₃ x₄ =
      quartet13 (familyTarget t) x₁ x₂ x₃ x₄) : s = t := by
  exact KimuraMimic.family_observed_injective hs ht h

end
end KimuraMimicChallenge
