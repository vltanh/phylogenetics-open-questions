module

public import CasterGTR.MixedLaw
public import CasterGTR.MixedOrder
public import CasterGTR.CalibrateGeometry

/-! # Single-site recovery with fitted tables in the absence of a molecular clock -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Wastral Caster Phylogenetics Finset Filter

namespace CasterGTR.Calibration.Mixed

variable {X α Ω : Type*} [MeasurableSpace Ω] [Fintype X] [DecidableEq X] [Fintype α] [DecidableEq α]
    {σ : SpeciesTree X} {ρ : Ω → MSCRateField X} {ν : Measure Ω}
    {m : Finset X → MeasurableSpace Ω} {π : α → ℝ} {Q : Matrix α α ℝ}
    {b : Module.Basis α ℝ (α → ℝ)} {f : α → ℝ}

def share (σ : SpeciesTree X) (ν : Measure Ω) (ρ : Ω → MSCRateField X) (r : X) (k : ℝ) (x y : X) :=
  anchor (signal σ ν ρ k) r x y / (leaf σ ν ρ k r)^2

theorem value_expansion (σ : SpeciesTree X) (hρ : IsRateLaw ν ρ) (hind : Independent ν ρ m)
    (hQ : IsRateMatrix Q) (hm : ∀ i, Repeated.Mode Q (f i) (b i))
    (r : X) {x y : X} (hxy : x ≠ y) :
    value (averageMatrix σ ν ρ Q) r x y = ∑ i, share σ ν ρ r (f i) x y := by
  have hp (a c : X) (i : α) := average_decay_pos σ hρ (decay_nonneg hQ hm i) a c
  by_cases hx : x = r
  · simp [hx, value, share, anchor]
  by_cases hy : y = r
  · simp [hy, value, share, anchor]
  simp only [value, hx, hy, hxy, or_self, ↓reduceIte, ratio_eq (average_scales σ hρ hQ hm x r)
    (average_scales σ hρ hQ hm x y) (average_scales σ hρ hQ hm y r) (hp x r) (hp y r)]
  refine sum_congr rfl fun i _ => ?_
  have ht (a : X) : 0 < leaf σ ν ρ (f i) a := leaf_pos σ hρ hind (decay_nonneg hQ hm i) a
  have hs (a : X) := signal_pos σ hρ hind (decay_nonneg hQ hm i) a r
  simp only [share, anchor, hx, hy, or_self, ↓reduceIte, factor σ hρ hind (decay_nonneg hQ hm i)]
  have := ht x
  have := ht y
  have := ht r
  have := hs x
  have := hs y
  field_simp

private theorem within_expansion (σ : SpeciesTree X)
    (hρ : IsRateLaw ν ρ) (hind : Independent ν ρ m)
    (hQ : IsRateMatrix Q) (hm : ∀ i, Repeated.Mode Q (f i) (b i))
    (r : X) {x y : X} (hxy : x ≠ y) :
    within (value (averageMatrix σ ν ρ Q) r) x y = ∑ i, share σ ν ρ r (f i) x y := by
  rw [within, value_expansion σ hρ hind hQ hm r hxy, value_expansion σ hρ hind hQ hm r hxy.symm,
    ← sum_add_distrib, sum_div]
  refine sum_congr rfl fun i _ => ?_
  simp only [share, anchor, signal_symm σ hρ (f i) y x, mul_comm
    (signal σ ν ρ (f i) y r), or_comm (a := y = r) (b := x = r)]
  ring

private theorem quartet_expansion (σ : SpeciesTree X)
    (hρ : IsRateLaw ν ρ) (hind : Independent ν ρ m)
    (hQ : IsRateMatrix Q) (hm : ∀ i, Repeated.Mode Q (f i) (b i))
    (r : X) (e : Fin 4 ↪ X) {q : QuartetTree (Fin 4)} {i j k l : Fin 4}
    (hq : q.val = {{i, j}, {k, l}}) (hd : [i, j, k, l].Nodup) :
    score (value (averageMatrix σ ν ρ Q) r) (q.map e.injective) =
      ∑ a, (share σ ν ρ r (f a) (e i) (e j) + share σ ν ρ r (f a) (e k) (e l)) := by
  have hs := hd
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hs
  rw [score, cons_quartetWeight_map (total_symmetric _) e hq hd, total]
  dsimp only [id]
  rw [within_expansion σ hρ hind hQ hm r (e.injective.ne hs.1.1),
    within_expansion σ hρ hind hQ hm r (e.injective.ne hs.2.2.1), sum_add_distrib]

private theorem share_gap (hρ : IsRateLaw ν ρ) (hind : Independent ν ρ m)
    (r : X) {e : Fin 4 ↪ X} {U : QuartetSpeciesTree} (hS : U.IsInducedBy σ e)
    {k : ℝ} (hk : 0 ≤ k) :
    let K := fun i j => share σ ν ρ r k (e i) (e j)
    K 0 2 + K 1 3 ≤ K 0 1 + K 2 3 ∧ K 0 2 + K 1 3 = K 0 3 + K 1 2 ∧
    (0 < k → K 0 2 + K 1 3 < K 0 1 + K 2 3) := by
  dsimp only [share]
  simp only [← add_div]
  rcases hk.eq_or_lt with he | h
  · subst k
    rw [signal_zero σ hρ]
    obtain ⟨h₁,h₂⟩ := anchor_one r e
    rw [← h₁, ← h₂]
    simp
  obtain ⟨h₁,h₂⟩ := anchor_comparison (signal_symm σ hρ k)
    (signal_pos σ hρ hind h.le) (signal_le σ hρ hind h) (signal_lt σ hρ hind h) r hS
  have hlt := div_lt_div_of_pos_right h₁ (pow_pos (leaf_pos σ hρ hind h.le r) 2)
  exact ⟨hlt.le, congrArg (· / _) h₂, fun _ => hlt⟩

/-- Row normalization and the matrix inverses cancel terminal factors in
each mode. All positive rates favor the displayed split, with equal scores
on the crossed splits. -/
theorem quartet_comparison (hρ : IsRateLaw ν ρ) (hind : Independent ν ρ m)
    (hπ : ∀ i, 0 < π i) (hQ : IsRateMatrix Q) (hrev : IsReversible π Q) (hne : Q ≠ 0)
    (r : X) {e : Fin 4 ↪ X} {U : QuartetSpeciesTree} (hS : U.IsInducedBy σ e) :
    let F := fun q : QuartetTree (Fin 4) => score (value (averageMatrix σ ν ρ Q) r) (q.map e.injective)
    F quartetACBD < F quartetABCD ∧ F quartetACBD = F quartetADBC := by
  obtain ⟨b,f,hm⟩ := eigenbasis hπ hrev
  obtain ⟨i,hi⟩ := exists_rate_pos hQ hne hm
  dsimp only
  rw [quartet_expansion σ hρ hind hQ hm r e quartetACBD_val (by decide),
    quartet_expansion σ hρ hind hQ hm r e quartetABCD_val (by decide),
    quartet_expansion σ hρ hind hQ hm r e quartetADBC_val (by decide)]
  have hg (j) := share_gap hρ hind r hS (decay_nonneg hQ hm j)
  exact ⟨sum_lt_sum (fun j _ => (hg j).1) ⟨i, mem_univ i, (hg i).2.2 hi⟩,
    sum_congr rfl fun j _ => (hg j).2.1⟩

variable [MeasurableSpace α] [MeasurableSingletonClass α]

/-- Fit the site tables on the same sample used to score the trees. Any
taxon serves as reference. Independent random rate functions on the
populations may be redrawn at every locus. The matrix and the rate
functions are unknown to the statistic. Paper `ext:fit`. -/
theorem consistent (hσ : σ.IsBinary) (hρ : IsRateLaw ν ρ) (hind : Independent ν ρ m)
    (hπ : ∀ i, 0 < π i) (hn : ∑ i, π i = 1)
    (hQ : IsRateMatrix Q) (hrev : IsReversible π Q) (hne : Q ≠ 0) (r : X) :
    ∀ᵐ z ∂Measure.infinitePi (fun _ : ℕ => Repeated.geneLaw σ ν ρ π Q), ∀ᶠ n in atTop,
      IsUniqueMax (fun T => ∑ i ∈ range n,
        quartetSupport (score (site (fun k => (z k).2) n r (z i).2)) T)
        (unroot σ.clusters) := by
  refine array_unique_of_convergence hσ (P := Measure.infinitePi (fun _ : ℕ => Repeated.geneLaw σ ν ρ π Q))
    (c := score (value (averageMatrix σ ν ρ Q) r)) (w := fun n i z =>
    score (site (fun k => (z k).2) n r (z i).2)) ?_ (fitted_limit σ hρ hπ hn hQ hrev r)
  intro q s hq hs
  obtain ⟨e,U,rfl,hS⟩ := exists_isInducedBy σ hσ hq
  have hgap := quartet_comparison hρ hind hπ hQ hrev hne r hS
  rw [alternatives_map_quartetABCD, mem_insert, mem_singleton] at hs
  rcases hs with rfl | rfl
  · exact hgap.1
  · exact hgap.2.symm.trans_lt hgap.1

/-- A common deterministic field can vary between populations and within
each population, without any information about it in the score. Paper `ext:fit`. -/
theorem fixed (hσ : σ.IsBinary) {R : MSCRateField X}
    (hR : IsRateLaw (Measure.dirac ()) (fun _ => R))
    (hπ : ∀ i, 0 < π i) (hn : ∑ i, π i = 1)
    (hQ : IsRateMatrix Q) (hrev : IsReversible π Q) (hne : Q ≠ 0) (r : X) :
    ∀ᵐ z ∂Measure.infinitePi (fun _ : ℕ => law σ R π Q), ∀ᶠ n in atTop,
      IsUniqueMax (fun T => ∑ i ∈ range n,
        quartetSupport (score (site (fun k => (z k).2) n r (z i).2)) T)
        (unroot σ.clusters) := by
  refine consistent hσ hR (m := fun _ => inferInstance) ⟨fun _ => le_rfl, ?_, hR.measurable⟩
    hπ hn hQ hrev hne r
  refine (iIndep_iff _ _).mpr ?_
  intro s f _
  by_cases h : ∀ i ∈ s, () ∈ f i
  · rw [prod_eq_one (fun i hi => by simp [h i hi])]
    have he : () ∈ ⋂ j ∈ s, f j := by simpa only [Set.mem_iInter] using h
    simp [he]
  push Not at h
  obtain ⟨i, hi, hn⟩ := h
  rw [prod_eq_zero hi (by simp [hn])]
  have he : () ∉ ⋂ j ∈ s, f j := by
    simp only [Set.mem_iInter]
    exact fun hc => hn (hc i hi)
  simp [he]

end CasterGTR.Calibration.Mixed
