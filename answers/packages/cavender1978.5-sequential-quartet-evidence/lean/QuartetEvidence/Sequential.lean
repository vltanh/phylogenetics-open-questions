import QuartetEvidence.Evidence

set_option autoImplicit false

noncomputable section

namespace QuartetEvidence

theorem identity_admissible : Admissible identity := by
  norm_num [Admissible, Nonnegative, identity]

theorem capital_nonnegative (f : History → Triple)
    (hf : ∀ h, Admissible (f h)) (h : History) : 0 ≤ capital f h := by
  induction h with
  | nil => norm_num [capital]
  | cons z h ih =>
    have hz : 0 ≤ (f h).at z := by
      cases z
      · exact (hf h).1.1
      · exact (hf h).1.2.1
      · exact (hf h).1.2.2
    exact mul_nonneg ih hz

theorem capital_step (p : Triple) (hp : Null p) (f : History → Triple)
    (hf : ∀ h, Admissible (f h)) (h : History) :
    p.plus * capital f (.plus :: h) +
      p.minus * capital f (.minus :: h) +
      p.zero * capital f (.zero :: h) ≤ capital f h := by
  have he := ((admissible_iff_universal (f h)).mp (hf h)).2 p hp
  have hw := capital_nonnegative f hf h
  have hmul := mul_le_mul_of_nonneg_left he hw
  simp only [expectation] at hmul
  simp only [capital, Triple.at]
  nlinarith only [hmul]

/-- Elementary finite-path proof of Ville's maximal inequality. -/
theorem finite_hitting_bound (p : Triple) (hp : Law p) (W : History → ℝ)
    (hW : ∀ h, 0 ≤ W h)
    (hstep : ∀ h, p.plus * W (.plus :: h) + p.minus * W (.minus :: h) +
      p.zero * W (.zero :: h) ≤ W h)
    (B : ℝ) (hB : 0 < B) (n : ℕ) (h : History) :
    B * hitProb p W B n h ≤ W h := by
  induction n generalizing h with
  | zero =>
    simp only [hitProb]
    split_ifs with hh
    · simpa using hh
    · simpa using hW h
  | succ n ih =>
    simp only [hitProb]
    split_ifs with hh
    · simpa using hh
    · calc
        B * (p.plus * hitProb p W B n (.plus :: h) +
          p.minus * hitProb p W B n (.minus :: h) +
          p.zero * hitProb p W B n (.zero :: h)) =
          p.plus * (B * hitProb p W B n (.plus :: h)) +
          p.minus * (B * hitProb p W B n (.minus :: h)) +
          p.zero * (B * hitProb p W B n (.zero :: h)) := by ring
        _ ≤ p.plus * W (.plus :: h) + p.minus * W (.minus :: h) +
            p.zero * W (.zero :: h) := by
          exact add_le_add
            (add_le_add (mul_le_mul_of_nonneg_left (ih _) hp.1)
              (mul_le_mul_of_nonneg_left (ih _) hp.2.1))
            (mul_le_mul_of_nonneg_left (ih _) hp.2.2.1)
        _ ≤ W h := hstep h

theorem sequential_bound (p : Triple) (hp : Null p) (f : History → Triple)
    (hf : ∀ h, Admissible (f h)) (B : ℝ) (hB : 0 < B) (n : ℕ) :
    hitProb p (capital f) B n [] ≤ 1/B := by
  have h := finite_hitting_bound p hp.1 (capital f) (capital_nonnegative f hf)
    (capital_step p hp f hf) B hB n []
  apply (le_div_iff₀ hB).2
  simpa [capital, mul_comm] using h

theorem anytime_bound (p : Triple) (hp : Null p) (f : History → Triple)
    (hf : ∀ h, Admissible (f h)) (B : ℝ) (hB : 0 < B) :
    anytimeHit p (capital f) B ≤ 1/B := by
  apply csSup_le
  · exact Set.range_nonempty _
  · rintro x ⟨n, rfl⟩
    exact sequential_bound p hp f hf B hB n

/-- Both alternative quartet topologies are covered by the actual model. -/
theorem cfn_anytime_bound {a b c d t : ℝ}
    (ha : InUnit a) (hb : InUnit b) (hc : InUnit c) (hd : InUnit d) (ht : InUnit t)
    (f : History → Triple) (hf : ∀ h, Admissible (f h))
    (B : ℝ) (hB : 0 < B) :
    anytimeHit (observedLaw (spectrum13 a b c d t)) (capital f) B ≤ 1/B ∧
    anytimeHit (observedLaw (spectrum14 a b c d t)) (capital f) B ≤ 1/B := by
  have hn := wrong_observation_null ha hb hc hd ht
  exact ⟨anytime_bound _ hn.1 f hf B hB, anytime_bound _ hn.2 f hf B hB⟩

theorem convex_factors (e f : Triple) (he : Admissible e) (hf : Admissible f)
    (w : ℝ) (hw : InUnit w) :
    Admissible ⟨w*e.plus+(1-w)*f.plus,
      w*e.minus+(1-w)*f.minus, w*e.zero+(1-w)*f.zero⟩ := by
  have hw' : 0 ≤ 1-w := sub_nonneg.mpr hw.2
  rcases he with ⟨⟨hep, hem, hez⟩, hez1, heb, hen⟩
  rcases hf with ⟨⟨hfp, hfm, hfz⟩, hfz1, hfb, hfn⟩
  refine ⟨⟨add_nonneg (mul_nonneg hw.1 hep) (mul_nonneg hw' hfp),
    add_nonneg (mul_nonneg hw.1 hem) (mul_nonneg hw' hfm),
    add_nonneg (mul_nonneg hw.1 hez) (mul_nonneg hw' hfz)⟩, ?_, ?_, ?_⟩
  · nlinarith [mul_le_mul_of_nonneg_left hez1 hw.1,
      mul_le_mul_of_nonneg_left hfz1 hw']
  · nlinarith [mul_le_mul_of_nonneg_left heb hw.1,
      mul_le_mul_of_nonneg_left hfb hw']
  · nlinarith [mul_le_mul_of_nonneg_left hen hw.1,
      mul_le_mul_of_nonneg_left hfn hw']

theorem sign_factor (w : ℝ) (hw : InUnit w) : Admissible ⟨1+w, 1-w, 1⟩ := by
  rcases hw with ⟨hw0, hw1⟩
  refine ⟨⟨by linarith, by linarith, by norm_num⟩, by norm_num, ?_, ?_⟩ <;> linarith

/-- A finite mixture of capital processes needs no independence among its components. -/
theorem mixed_step (p : Triple) (W V : History → ℝ) (w : ℝ)
    (hw : InUnit w)
    (hW : ∀ h, p.plus*W (.plus::h)+p.minus*W (.minus::h)+p.zero*W (.zero::h) ≤ W h)
    (hV : ∀ h, p.plus*V (.plus::h)+p.minus*V (.minus::h)+p.zero*V (.zero::h) ≤ V h)
    (h : History) :
    p.plus*(w*W (.plus::h)+(1-w)*V (.plus::h)) +
    p.minus*(w*W (.minus::h)+(1-w)*V (.minus::h)) +
    p.zero*(w*W (.zero::h)+(1-w)*V (.zero::h)) ≤ w*W h+(1-w)*V h := by
  have h1 := mul_le_mul_of_nonneg_left (hW h) hw.1
  have h2 := mul_le_mul_of_nonneg_left (hV h) (sub_nonneg.mpr hw.2)
  nlinarith only [h1, h2]

end QuartetEvidence
