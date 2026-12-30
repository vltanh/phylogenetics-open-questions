module

public import LocusQuartets.Selection

@[expose] public noncomputable section

namespace LocusQuartets

open LocusQuartets.Frame Filter Topology MeasureTheory
open scoped Classical

theorem preference_min (q : Profile) : -1 ≤ q.preference := by
  obtain ⟨x,y,z,w⟩ := q
  cases x <;> cases y <;> cases z <;> cases w <;> norm_num [Profile.preference]

namespace Rates

variable {α ι Ω : Type*} [Finite α] [MeasurableSpace Ω]
variable {p : Rates} {e : Pairs ι α} {T B : Geometry.Topology α}

theorem signal_pos (p : Rates) (agg : Bool) :
    0 < 2 * (p.coal + p.birth * upperBias agg) :=
  mul_pos two_pos (add_pos p.coal_pos (mul_pos p.birth_pos (upperBias_pos agg)))

theorem bias_mass_pos (p : Rates) (agg : Bool) :
    0 < p.birth^2 * bias agg := mul_pos (pow_pos p.birth_pos _) (bias_pos _)

theorem threshold_pos (p : Rates) (agg : Bool) : 0 < p.threshold agg :=
  div_pos (p.bias_mass_pos agg) (p.signal_pos agg)

theorem threshold_order (p : Rates) : p.threshold true < p.threshold false := by
  rw [threshold,threshold,div_lt_div_iff₀ (p.signal_pos true) (p.signal_pos false)]
  norm_num [bias,upperBias]
  nlinarith [mul_pos (sq_pos_of_pos p.birth_pos) p.coal_pos, pow_pos p.birth_pos 3]

theorem low_signal (agg : Bool) (h : p.u < p.threshold agg) (q : Profile)
    (hq : q.preference = 1) (s : Root.Split) : 0 < p.crossTerm agg q s := by
  have hl := (lt_div_iff₀ (p.signal_pos agg)).mp h
  have hn := p.bias_mass_pos agg
  have hc := mul_nonneg p.u_nonneg (p.signal_pos agg).le
  rw [crossTerm,hq,mul_one]
  cases s <;> rw [sign] <;> linarith

theorem high_signal (agg : Bool) (h : p.threshold agg < p.u) (q : Profile) :
    0 < p.crossTerm agg q .xy := by
  have hl := (div_lt_iff₀ (p.signal_pos agg)).mp h
  have hm := mul_le_mul_of_nonneg_left (preference_min q) (p.bias_mass_pos agg).le
  rw [crossTerm,sign]
  linarith

theorem strict_criterion (p : Rates) (agg : Bool) (e : Pairs ι α) (B T : Geometry.Topology α)
    (hk : e.Keeps T) (h : ∀ f : Frame α, f.Shows T → ¬e.Whole f → 0 < p.second agg e B f) :
    p.Criterion agg e B T (fun U => U = T) := by
  refine ⟨hk,fun f hf hw => (h f hf hw).le,?_⟩
  intro U hu
  obtain ⟨f,hf,hU⟩ := Frame.witness (show U ≠ T from hu).symm
  exact ⟨f,mem_disagreements.mpr ⟨hf,hU⟩,or_iff_not_imp_left.mpr (h f hf)⟩

theorem true_criterion (p : Rates) (agg : Bool) (h : p.threshold agg < p.u)
    (hk : e.Keeps B) : p.Criterion agg e B B (fun U => U = B) := by
  apply p.strict_criterion _ _ _ _ hk
  intro f hf _
  simp only [second,Frame.split,ite_eq_left hf]
  exact high_signal agg h _

theorem false_criterion (p : Rates) (agg : Bool) (h : p.u < p.threshold agg)
    (hk : e.Keeps T) (hf : ∀ f : Frame α, f.Shows T → ¬e.Whole f →
      (e.profile f).preference = 1) : p.Criterion agg e B T (fun U => U = T) :=
  p.strict_criterion agg e B T hk fun f hs hw => low_signal agg h _ (hf f hs hw) _

theorem group_criterion (p : Rates) (agg : Bool) (h : p.u = 0) (hg : e.Groups T)
    (ha : (Set.range e).Nonempty) (hb : (Set.range e)ᶜ.Nonempty) :
    p.Criterion agg e B T e.Groups := by
  refine ⟨hg.1,?_,?_⟩
  · intro f hf _
    simpa only [second,crossTerm,h,mul_zero,zero_mul,add_zero] using
      mul_nonneg (p.bias_mass_pos agg).le (hg.nonneg hf)
  · intro U hu
    by_cases hk : e.Keeps U
    · obtain ⟨f,hf,hU,hp⟩ := hg.separate (U := U) (fun he => hu ⟨hk,he⟩) ha hb
      refine ⟨f,mem_disagreements.mpr ⟨hf,hU⟩,.inr ?_⟩
      simpa only [second,crossTerm,h,hp,mul_zero,mul_one,zero_mul,add_zero] using
        p.bias_mass_pos agg
    · obtain ⟨f,hf,hU,hw⟩ := hg.1.missing hk hb
      exact ⟨f,mem_disagreements.mpr ⟨hf,hU⟩,.inl hw⟩

/-- At the rapid radiation scale, every optimum contains the prescribed
cherries and the edge separating them from the singleton blocks. -/
theorem grouping (p : Rates) (agg : Bool) (e : Pairs ι α) (B : Geometry.Topology α)
    (h : p.u = 0) (ha : (Set.range e).Nonempty) (hb : (Set.range e)ᶜ.Nonempty) :
    ∀ᶠ t in 𝓝[>] 0, ∀ (μ : Measure Ω) [IsProbabilityMeasure μ]
      (W : ℕ → Ω → Weights α), p.Observations agg e B t μ W → Selects μ W e.Groups := by
  obtain ⟨T,he,hk⟩ := Geometry.exists_cherries e ha hb
  exact (p.group_criterion (T:=T) (B:=B) agg h ⟨hk,he⟩ ha hb).selection

end Rates

end LocusQuartets
