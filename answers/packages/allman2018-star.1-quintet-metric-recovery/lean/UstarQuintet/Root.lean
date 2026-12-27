import UstarQuintet.Inversion

namespace UstarQuintet

/- The root contrasts specialize the published split-invariant root tests. -/
theorem cat_signals (p : Parameters) :
    leftSignal (caterpillar p) = 0 ∧ rightSignal (caterpillar p) = catGap p := by
  refine ⟨?_, ?_⟩ <;>
    norm_num [leftSignal, rightSignal, caterpillar, catGap] <;> ring

theorem bal_signals (p : Parameters) :
    leftSignal (balanced p) = 0 ∧ rightSignal (balanced p) = 0 ∧
    middleSignal (balanced p) = balGap p := by
  refine ⟨?_, ?_, ?_⟩ <;>
    norm_num [leftSignal, rightSignal, middleSignal, balanced, balGap] <;> ring

theorem pseudo_signals (p : Parameters) :
    leftSignal (pseudo p) = 0 ∧ rightSignal (pseudo p) = 0 ∧
    middleSignal (pseudo p) = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    norm_num [leftSignal, rightSignal, middleSignal, pseudo] <;> ring

theorem reverse_left (q : Data) : leftSignal (reverseData q) = -rightSignal q := by
  norm_num [leftSignal, rightSignal, reverseData] <;> ring

theorem reverse_right (q : Data) : rightSignal (reverseData q) = -leftSignal q := by
  norm_num [leftSignal, rightSignal, reverseData] <;> ring

theorem reverse_middle (q : Data) : middleSignal (reverseData q) = -middleSignal q := by
  norm_num [middleSignal, reverseData] <;> ring

theorem swap_left (q : Data) : leftSignal (swapDE q) = leftSignal q := by rfl

theorem swap_right (q : Data) : rightSignal (swapDE q) = -rightSignal q := by
  norm_num [rightSignal, swapDE] <;> ring

theorem swap_middle (q : Data) : middleSignal (swapDE q) = middleSignal q := by
  norm_num [middleSignal, swapDE] <;> ring

theorem cat_gap_positive (p : Parameters) (hp : Positive p) : 0 < catGap p := by
  have hz6 : p.z^6 < 1 := by
    simpa using pow_lt_pow_left₀ hp.2.2.2 hp.2.2.1.le (by norm_num : 6 ≠ 0)
  unfold catGap
  exact div_pos (mul_pos (mul_pos hp.1.1 (pow_pos hp.2.1.1 3))
    (sub_pos.mpr hz6)) (by norm_num)

theorem bal_gap_positive (p : Parameters) (hp : Positive p) : 0 < balGap p := by
  have hy2 : p.y^2 < 1 := by
    simpa using pow_lt_pow_left₀ hp.2.1.2 hp.2.1.1.le (by norm_num : 2 ≠ 0)
  unfold balGap
  exact div_pos (mul_pos (mul_pos (mul_pos (mul_pos (by norm_num) hp.1.1)
    hp.2.1.1) hp.2.2.1) (sub_pos.mpr hy2)) (by norm_num)

theorem model_signature (r : Root) (p : Parameters) (hp : Positive p) :
    RootSignature r (model r p) := by
  rcases cat_signals p with ⟨hcl,hcr⟩
  rcases bal_signals p with ⟨hbl,hbr,hbk⟩
  rcases pseudo_signals p with ⟨hpl,hpr,hpk⟩
  have hc := cat_gap_positive p hp
  have hb := bal_gap_positive p hp
  cases r <;>
    simp only [RootSignature, model, reverse_left, reverse_right, reverse_middle,
      swap_left, swap_right, hcl, hcr, hbl, hbr, hbk, hpl, hpr, hpk,
      neg_zero, neg_neg, neg_lt_zero, hc, hb, and_true]

theorem signature_unique (r s : Root) (q : Data)
    (hr : RootSignature r q) (hs : RootSignature s q) : r = s := by
  cases r <;> cases s <;> simp_all [RootSignature] <;> linarith

theorem model_root_injective (r s : Root) (p q : Parameters)
    (hp : Positive p) (hq : Positive q) (h : model r p = model s q) : r = s := by
  apply signature_unique r s (model r p) (model_signature r p hp)
  rw [h]
  exact model_signature s q hq

/-- Complete root and parameter recovery on the seven roots of a fixed skeleton. -/
theorem metric_identifiable (r s : Root) (p q : Parameters)
    (hp : Positive p) (hq : Positive q)
    (h : ustar (model r p) = ustar (model s q)) : r = s ∧ p = q := by
  have he := ustar_injective (model r p) (model s q)
    (model_total r p) (model_total s q) h
  have hrs := model_root_injective r s p q hp hq he
  subst s
  exact ⟨rfl, model_parameters_injective r p q hp hq he⟩

theorem signal_distance_formulas (d : Data) :
    leftSignal (recoverSplits d) = (d 2 + d 3 - d 5 - d 6)/2 ∧
    rightSignal (recoverSplits d) = (d 2 + d 5 - d 3 - d 6)/2 ∧
    middleSignal (recoverSplits d) = (3*d 0 + d 1 + d 4 - d 7 - d 8 - 3*d 9)/2 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    norm_num [leftSignal, rightSignal, middleSignal, recoverSplits] <;> ring

theorem signal_distance_bounds (ε : ℝ) (d d' : Data) (h : Within ε d d') :
    |leftSignal (recoverSplits d) - leftSignal (recoverSplits d')| ≤ 2*ε ∧
    |rightSignal (recoverSplits d) - rightSignal (recoverSplits d')| ≤ 2*ε ∧
    |middleSignal (recoverSplits d) - middleSignal (recoverSplits d')| ≤ 5*ε := by
  rcases signal_distance_formulas d with ⟨hl,hr,hk⟩
  rcases signal_distance_formulas d' with ⟨hl',hr',hk'⟩
  rw [hl,hl',hr,hr',hk,hk']
  have h0 := abs_le.mp (h 0)
  have h1 := abs_le.mp (h 1)
  have h2 := abs_le.mp (h 2)
  have h3 := abs_le.mp (h 3)
  have h4 := abs_le.mp (h 4)
  have h5 := abs_le.mp (h 5)
  have h6 := abs_le.mp (h 6)
  have h7 := abs_le.mp (h 7)
  have h8 := abs_le.mp (h 8)
  have h9 := abs_le.mp (h 9)
  refine ⟨?_, ?_, ?_⟩ <;> apply abs_le.mpr <;> constructor <;>
    linarith [h0.1, h0.2, h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2,
      h5.1, h5.2, h6.1, h6.2, h7.1, h7.2, h8.1, h8.2, h9.1, h9.2]

end UstarQuintet
