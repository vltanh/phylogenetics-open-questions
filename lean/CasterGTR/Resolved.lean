module

public import CasterGTR.Limit
public import CasterGTR.Difference
import Wastral.Length.Symmetry

/-!
# The score gap on a resolved species quartet

A merger in the cherry forces the species split. Otherwise exchanging the
first pair in the ingroup or above the root preserves the total pendant
length and the internal edge. The resulting histories cancel in pairs.
-/

@[expose] public noncomputable section

open Finset MeasureTheory ProbabilityTheory Wastral Phylogenetics

namespace CasterGTR.History

/-- The first pair above the root determines a split modulo three. The
permutation exchanges the candidate splits on each side of the quartet. -/
private def swapRoot : Fin 6 → Fin 6 := ![1, 0, 2, 4, 3, 5]

private theorem swapRoot_involutive : Function.Involutive swapRoot := by
  intro p
  fin_cases p <;> rfl

private theorem swapRoot_split (p : Fin 6) :
    Fin.ofNat 3 (swapRoot p).val = symThree (Fin.ofNat 3 p.val) := by
  fin_cases p <;> rfl

private def exchange : Draw ≃ᵐ Draw :=
  (MeasurableEquiv.refl ℝ).prodCongr ((MeasurableEquiv.refl ℝ).prodCongr
    ((MeasurableEquiv.refl ℝ).prodCongr
      ((MeasurableEquiv.ofInvolutive symThree involutive_symThree
        (measurable_of_finite _)).prodCongr
        (permPicksEquiv involutive_id_three swapRoot_involutive))))

private theorem exchange_preserving : MeasurePreserving exchange law law := by
  have hq : MeasurePreserving symThree (uniformOn Set.univ) (uniformOn Set.univ) := by
    refine ⟨measurable_of_finite _, Measure.ext_of_singleton fun q => ?_⟩
    have he : symThree ⁻¹' {q} = {symThree q} := by
      ext k
      exact involutive_symThree.eq_iff
    rw [Measure.map_apply (measurable_of_finite _) (measurableSet_singleton q), he]
    simp [uniformOn_univ]
  exact (MeasurePreserving.id (expMeasure 1)).prod ((MeasurePreserving.id (expMeasure 3)).prod
    ((MeasurePreserving.id (expMeasure 1)).prod
      (hq.prod (measurePreserving_permPicks involutive_id_three swapRoot_involutive))))

private theorem early_pos {h : ℝ} (hh : 0 < h) : 0 < law {a | a.1 < h} := by
  have he : {a : Draw | a.1 < h} = Set.Iio h ×ˢ Set.univ := by ext a; simp
  rw [he, law, Measure.prod_prod, measure_univ, mul_one, pos_iff_ne_zero,
    ← measureReal_ne_zero_iff, expMeasure_real_Iio one_pos hh.le, one_mul]
  exact (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hh))).ne'

private theorem integral_exchange_pos {h : ℝ} (hh : 0 < h) {F : Draw → ℝ}
    (hF : Integrable F law) (hearly : ∀ a, a.1 < h → 0 < F a)
    (hlate : ∀ᵐ a ∂law, ¬a.1 < h → F (exchange a) = -F a) :
    0 < ∫ a, F a ∂law := by
  have hF' : Integrable (fun a => F (exchange a)) law :=
    (exchange_preserving.integrable_comp hF.aestronglyMeasurable).mpr hF
  have hp (a : Draw) (ha : a.1 < h) : 0 < F a + F (exchange a) :=
    add_pos (hearly a ha) (hearly (exchange a) ha)
  have hnonneg : 0 ≤ᵐ[law] (fun a => F a + F (exchange a)) := by
    filter_upwards [hlate] with a ha
    change 0 ≤ F a + F (exchange a)
    by_cases ht : a.1 < h
    · exact (hp a ht).le
    · rw [ha ht, add_neg_cancel]
  have hpos : 0 < ∫ a, F a + F (exchange a) ∂law := by
    rw [integral_pos_iff_support_of_nonneg_ae hnonneg (hF.add hF')]
    exact (early_pos hh).trans_le (measure_mono fun a ha => (hp a ha).ne')
  rw [integral_add hF hF', exchange_preserving.integral_comp' F] at hpos
  linarith

/-- The quantities in the score formula for histories related by the
exchange. The split changes by the transposition of the candidates. -/
private def Paired (g g' : Raw) : Prop :=
  g'.1 = symThree g.1 ∧ (∑ k, g'.2.1 k) = (∑ k, g.2.1 k) ∧ g'.2.2 = g.2.2

private theorem Paired.attach {g g' : Raw} (h : Paired g g') {s s' : Leaves → ℝ}
    (hs : (∑ k, s' k) = ∑ k, s k) (x : ℝ) : Paired (attach g s x) (attach g' s' x) := by
  refine ⟨h.1, ?_, congrArg (x + ·) h.2.2⟩
  simp only [History.attach, Pi.add_apply, sum_add_distrib, hs, h.2.1]

private theorem sum_shift (s : Leaves → ℝ) (i : Leaves) (x : ℝ) :
    (∑ k, shift s i x k) = (∑ k, s k) + x := by
  simp [shift, sum_add_distrib]

private theorem sum_singletons {i j : Leaves} (hij : i ≠ j) (x y : ℝ) :
    (∑ k, if k = i then x else if k = j then y else 0) = x + y := by
  have he (k : Leaves) : (if k = i then x else if k = j then y else 0) =
      (if k = i then x else 0) + (if k = j then y else 0) := by
    by_cases hk : k = i
    · simp [hk, hij]
    · simp [hk]
  simp [he, sum_add_distrib]

private theorem paired_lastThree {q q' : Fin 3} {i j i' j' : Leaves} (r : ℝ) (ω : Sources)
    (hq : q' = symThree q) (hij : i ≠ j) (hij' : i' ≠ j') :
    Paired (lastThree q i j r ω) (lastThree q' i' j' r (permPicks id swapRoot ω)) := by
  refine ⟨hq, ?_, ?_⟩ <;>
    simp only [lastThree, clock_permPicks, pick3_two_permPicks, sum_singletons hij,
      sum_singletons hij']

private theorem mate_ne (o : Leaves) (q : Fin 3) : o ≠ mate o q := by
  fin_cases o <;> fin_cases q <;> decide

private theorem remaining_ne (o : Leaves) (q : Fin 3) (p : Prop) [Decidable p] :
    (if p then o else mate o (q+1)) ≠ (if p then mate o q else mate o (q+2)) := by
  split
  · exact mate_ne o q
  · fin_cases o <;> fin_cases q <;> decide

private theorem paired_lastFour (o : Leaves) (r : ℝ) (ω : Sources) :
    Paired (lastFour o r ω) (lastFour o r (permPicks id swapRoot ω)) := by
  simp only [lastFour, clock_permPicks, pick4_two_permPicks]
  refine Paired.attach ?_ rfl 0
  exact paired_lastThree r ω (swapRoot_split _) (remaining_ne _ _ _) (remaining_ne _ _ _)

private theorem paired_finish (o : Leaves) (q : Fin 3) (s : Leaves → ℝ) (r t v : ℝ)
    (ω : Sources) :
    Paired (finish o q s 0 r t v ω)
      (finish o (symThree q) s 0 r t v (permPicks id swapRoot ω)) := by
  dsimp only [finish]
  split
  · exact ⟨rfl, by simp only [sum_shift, clock_permPicks], rfl⟩
  · refine Paired.attach (paired_lastThree r ω rfl (mate_ne o q) (mate_ne o _)) ?_ _
    simp only [sum_shift]

private theorem paired_boundary (o : Leaves) (s : Leaves → ℝ) (r T : ℝ)
    (u v : ℝ) (q : Fin 3) (ω : Sources) :
    Paired (boundary o s r T (u, v, q, ω))
      (boundary o s r T (u, v, symThree q, permPicks id swapRoot ω)) := by
  dsimp only [boundary]
  split
  · exact paired_finish _ _ _ _ _ _ _
  · exact (paired_lastFour o r ω).attach rfl _

private theorem paired_draw (b : Bool) (o : Leaves) (v : Leaves → ℝ) (r τ T h : ℝ) (a : Draw)
    (ha : ¬a.1 < h) :
    Paired (draw b o v r τ T h a) (draw b o v r τ T h (exchange a)) := by
  obtain ⟨z, u, w, q, ω⟩ := a
  change ¬z < h at ha
  change Paired _ (draw b o v r τ T h (z, u, w, symThree q, permPicks id swapRoot ω))
  simp only [draw, ha, ↓reduceIte]
  exact paired_boundary _ _ _ _ _ _ _ _

private theorem early_split (b : Bool) (o : Leaves) (v : Leaves → ℝ) (r τ T : ℝ) (n : ℕ)
    (a : Draw) (ha : a.1 < width τ n) :
    ((sample b o v r τ T).gene n a).split = if b then 0 else 1 := by
  change (draw b o v r τ T (width τ n) a).1 = _
  simp only [draw, ha, ↓reduceIte, finish]
  split <;> rfl

private theorem split_sign (q : Fin 3) :
    (![1, -1, 0] (symThree q) : ℝ) = -(![1, -1, 0] q : ℝ) := by
  fin_cases q <;> simp [symThree]

variable {α : Type*} [Fintype α] [DecidableEq α] {π : α → ℝ} {Q : Matrix α α ℝ}

private theorem Paired.cancel {d d' : Raw} (hd : Paired d d') (π : α → ℝ)
    {rate : ℝ} {f g : α → ℝ} (hf : Repeated.Mode Q rate f) (hg : Repeated.Mode Q rate g) (b : Bool) :
    oriented b (evaluate (patternMean π Q (difference f g)) d') =
      -oriented b (evaluate (patternMean π Q (difference f g)) d) := by
  unfold evaluate
  rw [difference_mean π hf hg, difference_mean π hf hg, hd.1, hd.2.1, hd.2.2, split_sign, neg_mul]
  cases b <;> rfl

private theorem oriented_pos (hπ : ∀ i, 0 < π i) (hQ : IsRateMatrix Q)
    {rate : ℝ} {f g : α → ℝ} (hf : Repeated.Mode Q rate f) (hg : Repeated.Mode Q rate g)
    (hi : Repeated.Visible Q f g) (b : Bool) (d : Gene)
    (hd : d.split = if b then 0 else 1) :
    0 < oriented b (patternMean π Q (difference f g) d.split d.tips d.edge) := by
  have hp := Repeated.visible_gap_pos hπ hQ hi rate (∑ k, d.tips k) d.edge d.edge_pos
  rw [difference_mean π hf hg, hd]
  cases b <;> simpa [oriented] using hp

private theorem oriented_integrable (hπ : ∀ i, 0 < π i) (hn : ∑ i, π i = 1)
    (hQ : IsRateMatrix Q) (W : Pattern α → ℝ) (b : Bool) (G : Sample Draw) (n : ℕ) :
    Integrable (fun a => oriented b (patternMean π Q W (G.gene n a).split
      (G.gene n a).tips (G.gene n a).edge)) law := by
  have hi : Integrable (fun a => patternMean π Q W (G.gene n a).split
      (G.gene n a).tips (G.gene n a).edge) law := by
    refine Integrable.of_bound
      (measurable_eval _ (pattern_continuous π Q W) G n).aestronglyMeasurable
      (∑ z, |W z|) (ae_of_all _ fun a => ?_)
    rw [Real.norm_eq_abs]
    exact pattern_bounded hπ hn hQ W _ (G.gene n a).tips_nonneg (G.gene n a).edge_pos.le
  cases b
  · exact hi.neg
  · exact hi

/-- The contrast from independent modes of equal rate has a strictly
positive mean in favor of the species split at every positive width. -/
theorem resolved_gap (hπ : ∀ i, 0 < π i) (hn : ∑ i, π i = 1) (hQ : IsRateMatrix Q)
     {rate : ℝ} {f g : α → ℝ}
    (hf : Repeated.Mode Q rate f) (hg : Repeated.Mode Q rate g)
    (hi : Repeated.Visible Q f g) (b : Bool) (o : Leaves) {v : Leaves → ℝ} {r τ T : ℝ}
    (hv : ∀ i, 0 < v i) (hr : 0 < r) (hτ : 0 < τ) (hT : 0 < T) (n : ℕ) :
    0 < oriented b ((sample b o v r τ T).mean law (patternMean π Q (difference f g)) n) := by
  let G := sample b o v r τ T
  let D := patternMean π Q (difference f g)
  have he : oriented b (G.mean law D n) =
      ∫ a, oriented b (D (G.gene n a).split (G.gene n a).tips (G.gene n a).edge) ∂law := by
    cases b <;> simp [oriented, Sample.mean, integral_neg]
  rw [he]
  refine integral_exchange_pos (width_pos hτ n)
    (oriented_integrable hπ hn hQ (difference f g) b G n) ?_ ?_
  · exact fun a ha => oriented_pos hπ hQ hf hg hi b (G.gene n a)
      (early_split b o v r τ T n a ha)
  · have hx := sample_exact b o v r τ T hv hr hτ hT
    filter_upwards [hx, exchange_preserving.quasiMeasurePreserving.ae hx] with a ha ha'
    intro h
    have hp := paired_draw b o v r τ T (width τ n) a h
    rw [← ha n, ← ha' n] at hp
    exact hp.cancel π hf hg b

end CasterGTR.History
