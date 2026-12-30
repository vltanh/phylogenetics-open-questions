import NonbinaryME.Main


namespace NonbinaryMEChallenge

open NonbinaryME

/-- Lemma 1: actual unique star minimizer. -/
theorem fitStar_spec (v d : Pair → ℝ) (hv : ∀ p, 0 < v p) :
    Minimizes (fun p => (v p)⁻¹) d starMatrix (fitStar v d) ∧
    ∀ y, loss (fun p => (v p)⁻¹) d starMatrix y =
      loss (fun p => (v p)⁻¹) d starMatrix (fitStar v d) → y = fitStar v d := by
  exact NonbinaryME.fitStar_spec v d hv

/-- Lemma 1: star total score. -/
theorem fitStar_total (v d : Pair → ℝ) (hv : ∀ p, 0 < v p) :
    total (fitStar v d) = starScore v d := by
  exact NonbinaryME.fitStar_total v d hv

/-- Lemma 1: actual unique binary minimizer. -/
theorem fitBinary_spec (v d : Pair → ℝ) (hv : ∀ p, 0 < v p) (s : Split) :
    Minimizes (fun p => (v p)⁻¹) d (binaryMatrix s) (fitBinary v d s) ∧
    ∀ y, loss (fun p => (v p)⁻¹) d (binaryMatrix s) y =
      loss (fun p => (v p)⁻¹) d (binaryMatrix s) (fitBinary v d s) →
      y = fitBinary v d s := by
  exact NonbinaryME.fitBinary_spec v d hv s

/-- Lemma 1: binary total score. -/
theorem fitBinary_total (v d : Pair → ℝ) (hv : ∀ p, 0 < v p)
    (s : Split) : total (fitBinary v d s) = binaryScore v d s := by
  exact NonbinaryME.fitBinary_total v d hv s

/-- Theorem 2: all quartet candidates. -/
theorem full_quartet_classification (v : Pair → ℝ) (hv : ∀ p, 0 < v p)
    (b : Leaf → ℝ) (h : ℝ) (hh : 0 < h) (t : Split) :
    total (fitBinary v (quartet b h t) t) = total b + h ∧
    (∀ s, s ≠ t → total b + h < total (fitBinary v (quartet b h t) s)) ∧
    (total (fitStar v (quartet b h t)) < total b + h ↔
      starGapNumerator v t < 0) := by
  exact NonbinaryME.full_quartet_classification v hv b h hh t

/-- Theorem 2: safe-star criterion. -/
theorem star_safe_iff (v : Pair → ℝ) (hv : ∀ p, 0 < v p) :
    StarSafe v ↔ ∀ (b : Leaf → ℝ) (h : ℝ), 0 < h → ∀ s,
      total b + h ≤ total (fitStar v (quartet b h s)) := by
  exact NonbinaryME.star_safe_iff v hv

/-- Theorem 3: ordered weights. -/
theorem ordered_star_safe_iff (a b c d : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) :
    StarSafe (objectVariance ![a, b, c, d]) ↔
      (a * b + c * d) * (a * c + b * d) ≤
        (a * d + b * c) * ((a * b + c * d) + (a * c + b * d)) := by
  exact NonbinaryME.ordered_star_safe_iff a b c d ha hb hc hd hab hbc hcd

/-- Theorem 3: universal safe range. -/
theorem weight_range_safe (a b c d : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d)
    (hbound : (a + d) ^ 2 ≤ 16 * a * d) :
    StarSafe (objectVariance ![a, b, c, d]) := by
  exact NonbinaryME.weight_range_safe a b c d ha hb hc hd hab hbc hcd hbound

/-- Theorem 3: sharpness of the range. -/
theorem family_range_sharp (r : ℝ) (hr : 1 ≤ r) :
    ((1 + r ^ 2) ^ 2 ≤ 16 * r ^ 2 ↔ r ^ 2 - 4 * r + 1 ≤ 0) ∧
    (0 < r ^ 2 - 4 * r + 1 →
      ¬StarSafe (objectVariance (familyWeights r))) := by
  exact NonbinaryME.family_range_sharp r hr

/-- Theorem 4: positive family. -/
theorem positive_family (r : ℝ) (hr : 4 ≤ r) (b : Leaf → ℝ)
    (h : ℝ) (hh : 0 < h) (hb : ∀ i, h ≤ b i) :
    Minimizes (fun p => (objectVariance (familyWeights r) p)⁻¹)
      (quartet b h 2) starMatrix (familyFit r b h) ∧
    (∀ i, 0 < familyFit r b h i) ∧
    total (familyFit r b h) = total b + 8 * r * h / familyDen r ∧
    total (familyFit r b h) < total b + h := by
  exact NonbinaryME.positive_family r hr b h hh hb

/-- Theorem 4: vanishing internal-edge multiplier. -/
theorem arbitrarily_small_multiplier (eps : ℝ) (heps : 0 < eps) :
    ∃ r : ℝ, 4 ≤ r ∧ 0 < 8 * r / familyDen r ∧ 8 * r / familyDen r < eps := by
  exact NonbinaryME.arbitrarily_small_multiplier eps heps

/-- Theorem 4: rational positive witness. -/
theorem rational_witness :
    let w := familyWeights 4
    let b : Leaf → ℝ := fun _ => 1
    let d := quartet b 1 2
    let x : Leaf → ℝ := ![26 / 33, 41 / 33, 41 / 33, 56 / 33]
    Minimizes (fun p => (objectVariance w p)⁻¹) d starMatrix x ∧
    (∀ i, 0 < x i) ∧ total x = 164 / 33 ∧ total x < total b + 1 := by
  exact NonbinaryME.rational_witness

/-- Theorem 5: four-block extension. -/
theorem positive_grafted_obstruction {X E : Type*} [Fintype X]
    [DecidableEq X] [Fintype E]
    (g : X → Leaf) (w : X → ℝ) (S : E → Finset X)
    (base : Sum Leaf E → ℝ) (r : ℝ) (hr : 4 ≤ r) (h : ℝ) (hh : 0 < h)
    (hw : ∀ x, 0 < w x)
    (hm : ∀ i, groupMass g w i = familyWeights r i)
    (hs : ∀ e, ∃ i, ∀ x ∈ S e, g x = i)
    (hb : ∀ i, h ≤ base (.inl i)) (he : ∀ e, 0 < base (.inr e)) :
    Minimizes (fun p : X × X => w p.1 * w p.2)
      (graftData g S base h) (decoratedMatrix g S) (graftFit r base h) ∧
    (∀ e, 0 < graftFit r base h e) ∧
    total (graftFit r base h) = total base + 8 * r * h / familyDen r ∧
    total (graftFit r base h) < total base + h := by
  exact NonbinaryME.positive_grafted_obstruction g w S base r hr h hh hw hm hs hb he

/-- Theorem 6: exact score contrast. -/
theorem witness_score_identity (d : Pair → ℝ) :
    total (fitStar (objectVariance (familyWeights 4)) d) -
      total (fitBinary (objectVariance (familyWeights 4)) d 2) =
        quartetContrast d / 132 := by
  exact NonbinaryME.witness_score_identity d

/-- Theorem 6: open robustness radius. -/
theorem witness_score_robust (b : Leaf → ℝ) (h eps : ℝ)
    (hh : 0 < h) (heps : 0 ≤ eps) (hsmall : eps < h / 2)
    (e : Pair → ℝ) (he : ∀ p, |e p| ≤ eps) :
    total (fitStar (objectVariance (familyWeights 4))
      (fun p => quartet b h 2 p + e p)) <
    total (fitBinary (objectVariance (familyWeights 4))
      (fun p => quartet b h 2 p + e p) 2) := by
  exact NonbinaryME.witness_score_robust b h eps hh heps hsmall e he

/-- Theorem 6: sharp boundary. -/
theorem witness_score_boundary (b : Leaf → ℝ) (h : ℝ) :
    let e : Pair → ℝ := ![-h/2, -h/2, h/2, h/2, -h/2, -h/2]
    total (fitStar (objectVariance (familyWeights 4))
      (fun p => quartet b h 2 p + e p)) =
    total (fitBinary (objectVariance (familyWeights 4))
      (fun p => quartet b h 2 p + e p) 2) := by
  exact NonbinaryME.witness_score_boundary b h

/-- Theorem 7: constrained loss certificate. -/
theorem constrained_loss_gap (s : Split) (hs : s ≠ 2) (y : BinaryEdge → ℝ) :
    loss (fun p => (objectVariance (familyWeights 4) p)⁻¹)
      (quartet (fun _ => 1) 1 2) (binaryMatrix s) y -
    loss (fun p => (objectVariance (familyWeights 4) p)⁻¹)
      (quartet (fun _ => 1) 1 2) (binaryMatrix s) constrainedWitness =
      (∑ p, (objectVariance (familyWeights 4) p)⁻¹ *
        (predict (binaryMatrix s) y p -
         predict (binaryMatrix s) constrainedWitness p) ^ 2) +
        (512 / 33 : ℝ) * y 4 := by
  exact NonbinaryME.constrained_loss_gap s hs y

/-- Theorem 7: wrong binary NNLS fits. -/
theorem nonnegative_binary_witness (s : Split) (hs : s ≠ 2) :
    NonnegativeMinimizes (fun p => (objectVariance (familyWeights 4) p)⁻¹)
      (quartet (fun _ => 1) 1 2) (binaryMatrix s) constrainedWitness ∧
    total constrainedWitness = (164 / 33 : ℝ) ∧ total constrainedWitness < 5 := by
  exact NonbinaryME.nonnegative_binary_witness s hs

end NonbinaryMEChallenge
