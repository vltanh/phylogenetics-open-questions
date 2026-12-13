import QuartetAML.Defs

namespace QuartetAML

open Filter
open scoped BigOperators Classical

/-- Projection of the Bernoulli mismatch rate under a short-edge bound. -/
theorem profile_edge (q floor : ℝ) (hq : q ∈ Set.Icc 0 1)
    (hf : floor ∈ Set.Icc 0 (1/2)) :
    ∀ r ∈ Set.Icc floor (1/2),
      edgeCost q (max floor (min q (1/2))) ≤ edgeCost q r := by
  sorry

/-- The exact population mask table and its strict gap. -/
theorem exact_mask_certificate :
    (∀ k : Split, ∀ m : Edge → ℕ, listed k m → ∃ a : Choice, masks k a = m) ∧
    ∀ (k : Split) (a : Choice),
      let v := entropyScore referenceLaw (masks k a)
      let best := entropyScore referenceLaw starLeft
      if listed k (masks k a) then v = best else best + 1/500 < v := by
  sorry

/-- The sign test for every global fit on the certified neighborhood. -/
theorem sign_rule (mu : Law) (hm : ∀ x, 0 ≤ mu x)
    (hsum : ∑ x, mu x = 1) (hclose : totalVariation mu referenceLaw ≤ 1/100000) :
    (contrasts mu).1 * (contrasts mu).2 < 0 → allWrong mu 0 0 0 := by
  sorry

/-- The other strict sign gives contraction. -/
theorem sign_rule_contraction (mu : Law) (hm : ∀ x, 0 ≤ mu x)
    (hsum : ∑ x, mu x = 1) (hclose : totalVariation mu referenceLaw ≤ 1/100000) :
    0 < (contrasts mu).1 * (contrasts mu).2 → allContracted mu := by
  sorry

/-- Covariance is shared by the two endpoint signs when the short rates agree. -/
theorem contrast_moments (p : Rates) (hp : ∀ e, p e ∈ Set.Ioo 0 (1/2)) :
    let u := contrasts (pureLaw trueSplit p)
    u.1 = (p 2 - p 3) * (1 - 2 * p internal) * (1 - 2 * p 0) ∧
    u.2 = (p 2 - p 3) * (1 - 2 * p internal) * (1 - 2 * p 1) := by
  sorry

/-- Ordinary AML's sampling limits in the certified family of CFN quartets. -/
theorem ordinary_sampling_limit (p : Rates) (hp : ∀ e, p e ∈ Set.Ioo 0 (1/2))
    (hnear : rateDistance p ≤ 1/100000) :
    let mu := pureLaw trueSplit p
    (Tendsto (fun n => sampleProbability mu n (fun v => allWrong v 0 0 0)) atTop
      (nhds (if p 2 = p 3 then wrongLimit p else 0))) ∧
    (Tendsto (fun n => sampleProbability mu n allContracted) atTop
      (nhds (if p 2 = p 3 then 1 - wrongLimit p else 1))) := by
  sorry

/-- Differential vanishing floors give a strictly positive wrong internal edge. -/
theorem differential_floor_limit (delta eta : ℕ → ℝ)
    (hdpos : ∀ n, delta n ∈ Set.Ioo 0 (1/2)) (hepos : ∀ n, eta n ∈ Set.Ioo 0 (1/2))
    (hdzero : Tendsto delta atTop (nhds 0))
    (hrate : Tendsto (fun n : ℕ => Real.sqrt (n : ℝ) * delta n) atTop atTop)
    (he : Tendsto (fun n => eta n / delta n) atTop (nhds 0)) :
    ∃ bound : ℝ, 0 < bound ∧
      Tendsto (fun n => sampleProbability referenceLaw n
        (fun mu => allWrong mu (delta n) (eta n) bound)) atTop (nhds 1) := by
  sorry

end QuartetAML
