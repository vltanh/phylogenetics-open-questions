module

public import ResistanceKalmanson.Graph

@[expose] public section


/-! Finite forest coefficients, exact quartet identities, and a quantitative
monomial-isolation construction. All sums are over actual spanning subgraphs. -/
noncomputable section
open Finset SimpleGraph
open scoped BigOperators
namespace ResistanceKalmanson
variable {V : Type*} [Fintype V] [DecidableEq V]
attribute [local instance] Classical.propDecidable

omit [DecidableEq V] in
lemma weight_pos {F G : SimpleGraph V} {w : Sym2 V → ℝ}
    (hFG : F ≤ G) (hw : PositiveWeights G w) : 0 < weight F w := by
  classical
  unfold weight
  exact Finset.prod_pos fun e he => hw e (SimpleGraph.edgeFinset_mono hFG he)

lemma treeMass_pos {G : SimpleGraph V} (hG : G.Connected)
    {w : Sym2 V → ℝ} (hw : PositiveWeights G w) : 0 < treeMass G w := by
  classical
  obtain ⟨T, hTG, hT⟩ := hG.exists_isTree_le
  have hm : T ∈ trees G := by simp [trees, hTG, hT]
  have hnon : ∀ F ∈ trees G, 0 ≤ weight F w := by
    intro F hF
    exact (weight_pos (Finset.mem_filter.mp hF).2.1 hw).le
  have hle := Finset.single_le_sum hnon hm
  exact lt_of_lt_of_le (weight_pos hTG hw) hle

lemma pairingMass_nonneg {G : SimpleGraph V} {w : Sym2 V → ℝ}
    (hw : PositiveWeights G w) (a b c d : V) : 0 ≤ pairingMass G w a b c d := by
  classical
  apply Finset.sum_nonneg
  intro F hF
  split_ifs
  · exact (weight_pos (Finset.mem_filter.mp hF).2.1 hw).le
  · rfl

/-- A Boolean partition checks all 1|3, 2|2 and 4|0 distributions explicitly. -/
lemma forest_slack {F G : SimpleGraph V} (hF : F ∈ twoForests G)
    (a b c d : V) :
    separated F a c + separated F b d - separated F a b - separated F c d =
      2 * ((if pairing F a b c d then (1 : ℝ) else 0) -
        (if pairing F a c b d then (1 : ℝ) else 0)) := by
  classical
  obtain ⟨s, hs⟩ := twoForest_color hF
  simp only [separated, pairing, hs]
  cases s a <;> cases s b <;> cases s c <;> cases s d <;> norm_num

lemma forest_slack_second {F G : SimpleGraph V} (hF : F ∈ twoForests G)
    (a b c d : V) :
    separated F a c + separated F b d - separated F a d - separated F b c =
      2 * ((if pairing F a d b c then (1 : ℝ) else 0) -
        (if pairing F a c b d then (1 : ℝ) else 0)) := by
  classical
  obtain ⟨s, hs⟩ := twoForest_color hF
  simp only [separated, pairing, hs]
  cases s a <;> cases s b <;> cases s c <;> cases s d <;> norm_num

theorem resistance_slack {G : SimpleGraph V} (w : Sym2 V → ℝ)
    (a b c d : V) :
    resistance G w a c + resistance G w b d -
      resistance G w a b - resistance G w c d =
    2 * (pairingMass G w a b c d - pairingMass G w a c b d) / treeMass G w := by
  classical
  have hnum : separationMass G w a c + separationMass G w b d -
      separationMass G w a b - separationMass G w c d =
      2 * (pairingMass G w a b c d - pairingMass G w a c b d) := by
    unfold separationMass pairingMass
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
      ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro F hF
    have h := congrArg (fun z : ℝ => weight F w * z) (forest_slack hF a b c d)
    split_ifs at * <;> nlinarith [h]
  unfold resistance
  rw [← add_div, ← sub_div, ← sub_div, hnum]

theorem resistance_slack_second {G : SimpleGraph V} (w : Sym2 V → ℝ)
    (a b c d : V) :
    resistance G w a c + resistance G w b d -
      resistance G w a d - resistance G w b c =
    2 * (pairingMass G w a d b c - pairingMass G w a c b d) / treeMass G w := by
  classical
  have hnum : separationMass G w a c + separationMass G w b d -
      separationMass G w a d - separationMass G w b c =
      2 * (pairingMass G w a d b c - pairingMass G w a c b d) := by
    unfold separationMass pairingMass
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
      ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro F hF
    have h := congrArg (fun z : ℝ => weight F w * z)
      (forest_slack_second hF a b c d)
    split_ifs at * <;> nlinarith [h]
  unfold resistance
  rw [← add_div, ← sub_div, ← sub_div, hnum]

theorem fixed_weight_criterion {G : SimpleGraph V} (hG : G.Connected)
    {w : Sym2 V → ℝ} (hw : PositiveWeights G w) (a b c d : V) :
    quartetKalmanson (resistance G w) a b c d ↔
      pairingMass G w a c b d ≤ pairingMass G w a b c d ∧
        pairingMass G w a c b d ≤ pairingMass G w a d b c := by
  have ht := treeMass_pos hG hw
  have h₁ := resistance_slack (G := G) w a b c d
  have h₂ := resistance_slack_second (G := G) w a b c d
  have hsign₁ : 0 ≤ resistance G w a c + resistance G w b d -
      resistance G w a b - resistance G w c d ↔
      0 ≤ pairingMass G w a b c d - pairingMass G w a c b d := by
    rw [h₁, le_div_iff₀ ht]
    norm_num
  have hsign₂ : 0 ≤ resistance G w a c + resistance G w b d -
      resistance G w a d - resistance G w b c ↔
      0 ≤ pairingMass G w a d b c - pairingMass G w a c b d := by
    rw [h₂, le_div_iff₀ ht]
    norm_num
  unfold quartetKalmanson
  constructor
  · rintro ⟨h₁', h₂'⟩
    exact ⟨by have := hsign₁.mp (by linarith); linarith,
      by have := hsign₂.mp (by linarith); linarith⟩
  · rintro ⟨h₁', h₂'⟩
    exact ⟨by have := hsign₁.mpr (by linarith); linarith,
      by have := hsign₂.mpr (by linarith); linarith⟩

lemma twoForests_equal_card {F H G : SimpleGraph V}
    (hF : F ∈ twoForests G) (hH : H ∈ twoForests G) :
    F.edgeFinset.card = H.edgeFinset.card := by
  classical
  have hf := (Finset.mem_filter.mp hF).2
  have hh := (Finset.mem_filter.mp hH).2
  have hfc := hf.2.1.ncard_edgeSet_add_card_connectedComponent
  have hhc := hh.2.1.ncard_edgeSet_add_card_connectedComponent
  rw [hf.2.2] at hfc
  rw [hh.2.2] at hhc
  have he : F.edgeSet.ncard = H.edgeSet.ncard := by omega
  simpa only [SimpleGraph.edgeFinset, Set.ncard_eq_toFinset_card'] using he

lemma twoForests_card_le (G : SimpleGraph V) :
    (twoForests G).card ≤ 2 ^ G.edgeFinset.card := by
  classical
  have hsub : (twoForests G).image (fun F => F.edgeFinset) ⊆ G.edgeFinset.powerset := by
    intro s hs
    obtain ⟨F, hF, rfl⟩ := Finset.mem_image.mp hs
    exact Finset.mem_powerset.mpr
      (SimpleGraph.edgeFinset_mono (Finset.mem_filter.mp hF).2.1)
  have hi : Set.InjOn (fun F : SimpleGraph V => F.edgeFinset) (↑(twoForests G)) := by
    intro F _ H _ he
    exact SimpleGraph.edgeFinset_inj.mp he
  simpa [Finset.card_image_of_injOn hi] using Finset.card_le_card hsub

omit [DecidableEq V] in
lemma witnessEpsilon_pos (G : SimpleGraph V) : 0 < witnessEpsilon G := by
  unfold witnessEpsilon
  positivity

omit [DecidableEq V] in
lemma witnessEpsilon_le_one (G : SimpleGraph V) : witnessEpsilon G ≤ 1 := by
  unfold witnessEpsilon
  have hp : 0 ≤ (2 : ℝ) ^ G.edgeFinset.card := by positivity
  apply (div_le_one (by positivity)).mpr
  linarith

omit [DecidableEq V] in
lemma witnessEpsilon_small (G : SimpleGraph V) :
    (2 : ℝ) ^ G.edgeFinset.card * witnessEpsilon G < 1 := by
  unfold witnessEpsilon
  have hp : 0 ≤ (2 : ℝ) ^ G.edgeFinset.card := by positivity
  rw [mul_one_div]
  exact (div_lt_one (by positivity)).mpr (by linarith)

lemma witness_positive (G F : SimpleGraph V) :
    PositiveWeights G (witnessWeight F (witnessEpsilon G)) := by
  intro e _
  unfold witnessWeight
  split_ifs
  · norm_num
  · exact witnessEpsilon_pos G

lemma weight_witness_self (F : SimpleGraph V) (ε : ℝ) :
    weight F (witnessWeight F ε) = 1 := by
  classical
  unfold weight
  apply Finset.prod_eq_one
  intro e he
  simp [witnessWeight, he]

lemma weight_witness_other {F H G : SimpleGraph V}
    (hF : F ∈ twoForests G) (hH : H ∈ twoForests G) (hne : F ≠ H) :
    weight F (witnessWeight H (witnessEpsilon G)) ≤ witnessEpsilon G := by
  classical
  have he : ∃ e ∈ F.edgeFinset, e ∉ H.edgeFinset := by
    by_contra! h
    have hs : F.edgeFinset ⊆ H.edgeFinset := h
    have heq := Finset.eq_of_subset_of_card_le hs (twoForests_equal_card hF hH).ge
    exact hne (SimpleGraph.edgeFinset_inj.mp heq)
  obtain ⟨e, heF, heH⟩ := he
  have hbound : ∀ x, witnessWeight H (witnessEpsilon G) x ≤ 1 := by
    intro x
    unfold witnessWeight
    split_ifs
    · rfl
    · exact witnessEpsilon_le_one G
  have hnon : ∀ x, 0 ≤ witnessWeight H (witnessEpsilon G) x := by
    intro x
    unfold witnessWeight
    split_ifs
    · norm_num
    · exact (witnessEpsilon_pos G).le
  unfold weight
  rw [← Finset.mul_prod_erase F.edgeFinset _ heF]
  simp only [witnessWeight, ite_eq_right heH]
  have hp : (∏ x ∈ F.edgeFinset.erase e,
      witnessWeight H (witnessEpsilon G) x) ≤ 1 :=
    Finset.prod_le_one₀ (fun x _ => hnon x) (fun x _ => hbound x)
  calc
    witnessEpsilon G * (∏ x ∈ F.edgeFinset.erase e,
      if x ∈ H.edgeFinset then 1 else witnessEpsilon G)
      ≤ witnessEpsilon G * 1 := mul_le_mul_of_nonneg_left hp (witnessEpsilon_pos G).le
    _ = witnessEpsilon G := mul_one _

lemma pairingMass_witness_small {F G : SimpleGraph V}
    (hF : F ∈ twoForests G) (a b c d : V) (hn : ¬pairing F a b c d) :
    pairingMass G (witnessWeight F (witnessEpsilon G)) a b c d < 1 := by
  classical
  have hle : pairingMass G (witnessWeight F (witnessEpsilon G)) a b c d ≤
      (twoForests G).card * witnessEpsilon G := by
    unfold pairingMass
    calc
      (∑ H ∈ twoForests G,
        if pairing H a b c d then weight H (witnessWeight F (witnessEpsilon G)) else 0)
        ≤ ∑ _H ∈ twoForests G, witnessEpsilon G := by
          apply Finset.sum_le_sum
          intro H hH
          split_ifs with hp
          · exact weight_witness_other hH hF (by rintro rfl; exact hn hp)
          · exact (witnessEpsilon_pos G).le
      _ = (twoForests G).card * witnessEpsilon G := by simp
  have hc : ((twoForests G).card : ℝ) ≤ (2 : ℝ) ^ G.edgeFinset.card := by
    exact_mod_cast twoForests_card_le G
  exact lt_of_le_of_lt
    (hle.trans (mul_le_mul_of_nonneg_right hc (witnessEpsilon_pos G).le))
    (witnessEpsilon_small G)

lemma pairingMass_witness_large {F G : SimpleGraph V}
    (hF : F ∈ twoForests G) (a b c d : V) (hp : pairing F a b c d) :
    1 ≤ pairingMass G (witnessWeight F (witnessEpsilon G)) a b c d := by
  classical
  have hnon : ∀ H ∈ twoForests G,
      0 ≤ if pairing H a b c d then
        weight H (witnessWeight F (witnessEpsilon G)) else 0 := by
    intro H hH
    split_ifs
    · exact (weight_pos (Finset.mem_filter.mp hH).2.1 (witness_positive G F)).le
    · rfl
  have hle := Finset.single_le_sum hnon hF
  simpa [pairingMass, hp, weight_witness_self] using hle

end ResistanceKalmanson
