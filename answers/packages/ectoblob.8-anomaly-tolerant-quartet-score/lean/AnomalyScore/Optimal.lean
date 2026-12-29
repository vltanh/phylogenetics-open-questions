module

public import AnomalyScore.Global

@[expose] public section

open Phylogenetics Phylogenetics.RootedNetwork PhyloNetwork Phylogenetics.QuartetTests
open TreeOfBlobs Ectoblob Ectoblob.Remarks Ectoblob.Coarsening
open Finset Filter Topology

open scoped Classical

namespace AnomalyScore

variable {X : Type*} [Fintype X] [DecidableEq X]

variable {V E : Type*} {N : RootedNetwork V E X}
  {T : Finset (Finset X)} {p : QuartetTree X → ℝ}
  {dist : BinaryGeneTree X → ℝ}

theorem source_gap (hw : ∀ s, Displays T s → Winner (square p) s) :
    ∃ γ : ℝ, 0 < γ ∧ SourceGap T p γ := by
  let D := univ.filter (fun u : QuartetTree X × QuartetTree X =>
    Displays T u.1 ∧ u.2 ∈ u.1.alternatives)
  have hm {s t : QuartetTree X} (hs : Displays T s) (ht : t ∈ s.alternatives) :
      (s,t) ∈ D := mem_filter.mpr ⟨mem_univ _,hs,ht⟩
  by_cases h : D.Nonempty
  · obtain ⟨⟨s,t⟩,hu,hl⟩ := exists_min_image D (fun u => |p u.1 - p u.2|) h
    obtain ⟨_,hs,ht⟩ := mem_filter.mp hu
    refine ⟨|p s - p t|,abs_pos.mpr (sub_ne_zero.mpr ?_),fun _ hs' _ ht' => hl _ (hm hs' ht')⟩
    intro he
    have hlt := hw _ hs t ht
    exact hlt.ne (congrArg centeredSquare he.symm)
  · exact ⟨1,one_pos,fun _ hs _ ht => (h ⟨_,hm hs ht⟩).elim⟩

/-- `cor:opt` Every empirical optimum for either criterion is a resolution with high probability. -/
theorem all_starts (hN : N.IsPhylogenetic) (hd : IsDist dist)
    (hw : ∀ s, Displays (treeOfBlobs N) s → Winner (square (displayCF dist Subtype.val)) s)
    (hl : ∀ s, Displays (treeOfBlobs N) s → LineNull (displayCF dist Subtype.val) s)
    (hx : CutExchangeable N (displayCF dist Subtype.val)) :
    Tendsto (fun m => iidProb dist m fun ω => ∀ T,
      Near (square (plugin ω)) 0 T ∨ Near (unbiased ω) 0 T →
      IsResolutionOf T (treeOfBlobs N)) atTop (𝓝 1) := by
  obtain ⟨γ,hγ,hg⟩ := source_gap hw
  let K := ((Fintype.card X).choose 4 : ℝ)
  have hK : 0 ≤ K := by unfold K; positivity
  let ε := γ^2 / (24 * (K + 1))
  have he : 0 < ε := by unfold ε; positivity
  have hsize : 2 * K * (12 * ε + ε) + 0 < 3 * γ^2 := by
    unfold ε
    field_simp
    nlinarith [mul_nonneg hK (sq_nonneg γ)]
  have hε : Tendsto (fun m : ℕ => 9 / (4 * ((m : ℝ) - 1))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun m : ℕ => (m : ℝ) - 1) atTop atTop := by
      apply tendsto_atTop.mpr
      intro b
      filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
        (eventually_ge_atTop (b + 1))] with m hm
      exact le_sub_iff_add_le.mpr hm
    exact (h1.const_mul_atTop (by norm_num : (0 : ℝ) < 4)).const_div_atTop _
  have hlim : Tendsto (fun m : ℕ => 1 - 6 * K * Real.exp (-2 * (m : ℝ) * ε^2)) atTop (𝓝 1) := by
    have h₁ : Tendsto (fun m : ℕ => 2 * (m : ℝ) * ε^2) atTop atTop :=
      (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 2)).atTop_mul_const
        (sq_pos_of_pos he)
    have h₂ := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp h₁)
    simpa [Function.comp_def, neg_mul] using
      tendsto_const_nhds (x := (1 : ℝ)) |>.sub (h₂.const_mul (6 * K))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim tendsto_const_nhds ?_
    (Eventually.of_forall fun m => iidProb_le_one hd _ _)
  filter_upwards [eventually_gt_atTop 1,hε.eventually_lt_const he] with m hm hc
  have hh := global_bound hN hd (by omega : 0 < m) he.le hl hx hγ hg he.le le_rfl hsize
  apply sub_le_comm.mp
  rw [← iidProb_not hd]
  refine (iidProb_mono hd ?_).trans hh
  intro ω hbad
  push Not at hbad
  obtain ⟨T,hT,hfail⟩ := hbad
  rcases hT with ht | ht
  · exact ⟨_, T,fun _ => by simpa using he.le, ht,hfail⟩
  · exact ⟨_, T,fun s => (unbiased_error hm ω s).trans hc.le, ht,hfail⟩

end AnomalyScore
