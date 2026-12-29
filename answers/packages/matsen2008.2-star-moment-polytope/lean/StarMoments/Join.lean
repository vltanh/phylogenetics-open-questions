module

public import StarMoments.FaceDefs

@[expose] public section

noncomputable section
open scoped Classical BigOperators

namespace StarMoments

variable {ι : Type} [Fintype ι]

theorem unit_pair (i : ι) (f : ι → ℝ) : pair (unitRow i) f = f i := by
  simp [pair,unitRow]

theorem pair_shift (p f g : ι → ℝ) (t : ℝ) :
    pair p (fun i => f i + t * g i) = pair p f + t * pair p g := by
  simp [pair,mul_add,Finset.sum_add_distrib,Finset.mul_sum,mul_left_comm]

theorem blend_pair (g p q f : ι → ℝ) :
    pair (blend g p q) f =
      (pair p g * pair q f - pair q g * pair p f) / (pair p g - pair q g) := by
  simp only [blend,pair,Finset.sum_div,Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem row_cases {R : Finset (ι → ℝ)} {g p : ι → ℝ} :
    p ∈ joinRows g R ↔ (p ∈ R ∧ pair p g = 0) ∨
      ∃ a ∈ R, 0 < pair a g ∧ ∃ b ∈ R, pair b g < 0 ∧ blend g a b = p := by
  simp only [joinRows, Finset.mem_union, Finset.mem_filter, Finset.mem_image,
    Finset.mem_product, Prod.exists]
  grind

theorem join_balanced {R : Finset (ι → ℝ)} {l : List (ι → ℝ)} (g : ι → ℝ)
    (hR : ∀ p ∈ R, balanced l p) : ∀ p ∈ joinRows g R, balanced (g :: l) p := by
  intro p hp
  rcases row_cases.mp hp with ⟨hp,hz⟩ | ⟨a,ha,ha',b,hb,hb',rfl⟩
  · obtain ⟨hw,ht,hh⟩ := hR _ hp
    exact ⟨hw,ht,fun f hf => (List.mem_cons.mp hf).elim
      (fun e => e.symm ▸ hz) (hh f)⟩
  · obtain ⟨hw,ht,hh⟩ := hR _ ha
    obtain ⟨hv,hs,hk⟩ := hR _ hb
    have hd : 0 < pair a g - pair b g := by linarith
    refine ⟨fun i => div_nonneg (sub_nonneg.mpr ?_) hd.le,?_,?_⟩
    · exact (mul_nonpos_of_nonpos_of_nonneg hb'.le (hw i)).trans
        (mul_nonneg ha'.le (hv i))
    · simp only [blend, ← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum, ht, hs,
        mul_one, div_self hd.ne']
    · intro f hf
      rw [blend_pair]
      rcases List.mem_cons.mp hf with rfl | h
      · rw [mul_comm, sub_self, zero_div]
      · simp [hh _ h,hk _ h]

theorem adjustable_nonneg {l : List (ι → ℝ)} {f p : ι → ℝ}
    (hf : adjustable l f) (hp : balanced l p) : 0 ≤ pair p f := by
  induction l generalizing f with
  | nil =>
    exact Finset.sum_nonneg (fun i _ => mul_nonneg (hp.1 i) (hf i))
  | cons g l ih =>
    obtain ⟨t,ht⟩ := hf
    have h := ih ht ⟨hp.1,hp.2.1,fun a ha => hp.2.2 a (List.mem_cons_of_mem _ ha)⟩
    simpa [pair_shift,hp.2.2 g List.mem_cons_self] using h

/-- `lem:join` Opposite-sign pairs give compatible scalar bounds. -/
theorem feasible_shift {R : Finset (ι → ℝ)} {g f : ι → ℝ}
    (h : passes (joinRows g R) f) :
    ∃ t : ℝ, passes R (fun i => f i + t * g i) := by
  let bound (p : ι → ℝ) := -pair p f / pair p g
  let P := R.filter (fun p => 0 < pair p g)
  let N := R.filter (fun p => pair p g < 0)
  have compatible (p) (hp : p ∈ P) (q) (hq : q ∈ N) : bound p ≤ bound q := by
    obtain ⟨ha,ha'⟩ := Finset.mem_filter.mp hp
    obtain ⟨hb,hb'⟩ := Finset.mem_filter.mp hq
    have hz := h _ (row_cases.mpr (Or.inr ⟨p,ha,ha',q,hb,hb',rfl⟩))
    rw [blend_pair] at hz
    have hd : 0 < pair p g - pair q g := by linarith
    have hh := (le_div_iff₀ hd).mp hz
    unfold bound
    rw [div_le_iff₀ ha',div_mul_eq_mul_div,le_div_iff_of_neg hb']
    nlinarith
  have ht : ∃ t : ℝ, (∀ p ∈ P, bound p ≤ t) ∧ (∀ q ∈ N, t ≤ bound q) := by
    by_cases hp : P.Nonempty
    · obtain ⟨p,ha,hmax⟩ := Finset.exists_max_image P bound hp
      exact ⟨bound p,hmax,compatible p ha⟩
    by_cases hq : N.Nonempty
    · obtain ⟨q,hb,hmin⟩ := Finset.exists_min_image N bound hq
      exact ⟨bound q,fun a ha => (hp ⟨a,ha⟩).elim,hmin⟩
    exact ⟨0,fun a ha => (hp ⟨a,ha⟩).elim,fun a ha => (hq ⟨a,ha⟩).elim⟩
  obtain ⟨t,hp,hq⟩ := ht
  refine ⟨t,?_⟩
  intro p ha
  rw [pair_shift]
  rcases lt_trichotomy (pair p g) 0 with hn | hz | hh
  · linarith [(le_div_iff_of_neg hn).mp (hq p (Finset.mem_filter.mpr ⟨ha,hn⟩))]
  · rw [hz,mul_zero,add_zero]
    exact h _ (row_cases.mpr (Or.inl ⟨ha,hz⟩))
  · linarith [(div_le_iff₀ hh).mp (hp p (Finset.mem_filter.mpr ⟨ha,hh⟩))]

end StarMoments
