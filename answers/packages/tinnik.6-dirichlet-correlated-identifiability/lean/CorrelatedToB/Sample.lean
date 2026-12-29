module

public import CorrelatedToB.Boundary
public import CorrelatedToB.SampleDefs

@[expose] public noncomputable section

namespace CorrelatedToB

open Phylogenetics Phylogenetics.RootedNetwork Phylogenetics.NMSC
open Allman2023 Finset Filter Topology
open scoped Classical
open Tinnik

variable {V E X Γ : Type*} [Fintype X] [DecidableEq X] [Fintype Γ]
  {N : RootedNetwork V E X} {dist : Γ → ℝ} {sides : Γ → Finset (Finset X)}
  {on : (m : ℕ) → Fin m → Finset X} {α : ℕ → ℝ}


/-- `lem:levels` The coverage design alone supplies admissible test levels. -/
theorem design_levels (hon : Covers on) :
    Levels on (designLevel on) := by
  let Q := {q : Finset X // q.card = 4}
  have ex {g : ℕ → ℕ} (h : Tendsto g atTop atTop) :
      Tendsto (fun m => Real.exp (-Real.sqrt (g m))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp h))
  have vanish : Tendsto (designLevel on) atTop (𝓝 0) := by
    have aux (q : Q) : Tendsto (fun m => Real.exp (-Real.sqrt (coverCount (on m) q.1))) atTop (𝓝 0) :=
      ex (g := fun m => coverCount (on m) q.1) (hon q.1 q.2)
    have hsum := tendsto_finsetSum (a := fun _ : Q => (0 : ℝ))
      (x := atTop) (f := fun (q : Q) (m : ℕ) => Real.exp (-Real.sqrt (coverCount (on m) q.1))) univ
      (fun q _ => aux q)
    unfold designLevel
    simp only [sum_const_zero] at hsum
    have h := (ex (g := id) tendsto_id).add hsum
    rw [zero_add] at h
    exact h
  have hp (m) : 0 < designLevel on m :=
    add_pos_of_pos_of_nonneg (Real.exp_pos _) (sum_nonneg fun _ _ => (Real.exp_pos _).le)
  refine ⟨hp,vanish,?_⟩
  intro q hq
  let n := fun m => (coverCount (on m) q : ℝ)
  have hn : Tendsto n atTop atTop := tendsto_natCast_atTop_atTop.comp (hon q hq)
  have hl : Tendsto (fun m => -Real.sqrt (n m) / n m) atTop (𝓝 0) := by
    simpa [neg_div,Real.sqrt_div_self,Function.comp_def] using
      (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hn)).neg
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds ?_ ?_
  · refine Eventually.of_forall fun m => div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    have he : Real.exp (-Real.sqrt (n m)) ≤ designLevel on m := by
      unfold designLevel
      apply le_add_of_nonneg_of_le (Real.exp_pos _).le
      let G := fun t : Q => Real.exp (-Real.sqrt (coverCount (on m) t.1))
      have h : G ⟨q,hq⟩ ≤ ∑ t : Q, G t :=
        single_le_sum (f := G) (s := univ) (fun _ _ => (Real.exp_pos _).le) (mem_univ (⟨q,hq⟩ : Q))
      exact h
    exact (Real.log_exp _).symm.le.trans (Real.log_le_log (Real.exp_pos _) he)
  filter_upwards [vanish.eventually (gt_mem_nhds zero_lt_one)] with m hm
  exact div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos (hp m).le hm.le) (Nat.cast_nonneg _)

/-- `lem:tests` Every noncut quartet rejects the cut test with probability tending to one. -/
theorem reject_blob (hd : IsDist dist) (hdet : CFDetectable N (displayCF dist sides))
    (hon : Covers on) (hα : Levels on α)
    {q : Finset X} (hq : q.card = 4) (hb : ¬ IsTreelike N q) :
    Tendsto (fun m => iidProb dist m fun ω =>
      ∀ s ∈ treesOn q, cutPValue (quartetCountOn sides (on m) ω) s < α m) atTop (𝓝 1) := by
  obtain ⟨d,hd0,h⟩ := QuartetTests.cutTest_alternative hd hq (hdet.blob q hq hb)
  have ev : ∀ n : ℕ, DependsOnTaxa q fun c =>
      ∀ s ∈ treesOn q, cutPValue c s < chiSqOneTail (n * d) :=
    fun _ _ _ hc => forall₂_congr fun s hs => by rw [cutPValue_congr hs hc]
  refine tendsto_iidProb_of_imp hd ?_ (tendsto_iidProb_on hd sides (hon q hq) (on := on) ev h)
  have h1 : ∀ᶠ m in atTop, -(d / 2) < Real.log (α m) / (coverCount (on m) q : ℝ) :=
    (hα.rate q hq).eventually (lt_mem_nhds (by linarith))
  filter_upwards [h1,(hon q hq).eventually (eventually_gt_atTop 0)] with m hm hm0 ω hω s hs
  have hk : (0 : ℝ) < coverCount (on m) q := by exact_mod_cast hm0
  refine (hω s hs).trans_le ((QuartetTests.chiSqOneTail_le_chiSqTwoTail (mul_pos hk hd0).le).trans ?_)
  rw [chiSqTwoTail,← Real.le_log_iff_exp_le (hα.positive m)]
  linarith [(lt_div_iff₀ hk).mp hm]

/-- `lem:tests` The tests and likelihood selection give the required events on each quartet. -/
theorem quartet_limit (hN : N.IsPhylogenetic) (hd : IsDist dist)
    (hs : QuartetTests.DisplaysOne dist sides)
    (hdet : CFDetectable N (displayCF dist sides)) (hpos : Supported N (displayCF dist sides))
    (hon : Covers on) (hα : Levels on α) {β : ℝ} (hβ : 0 < β)
    {ml : (QuartetTree X → ℝ) → Finset X → QuartetTree X}
    (hml : IsMLSelection ml) {q : Finset X} (hq : q.card = 4) :
    Tendsto (fun m => iidProb dist m fun ω =>
      GoodOn N ml cutPValue β (α m) (quartetCountOn sides (on m) ω) q) atTop (𝓝 1) := by
  have hk := hon q hq
  have hstar := tendsto_iidProb_on hd sides hk (on := on)
    (Ev := fun _ c => starPValue .lrt c q < β)
    (fun _ c c' hc => by simp only [starPValue_lrt_congr hc])
    (tendsto_star hd hs hq (noCentroidCF_of_cfDetectable hdet q hq) hβ)
  by_cases ht : IsTreelike N q
  · obtain ⟨s,hsq,hcut⟩ := ht
    have he := mem_treesOn.mp hsq
    obtain ⟨hne,heq⟩ := hdet.cut s hcut
    have hnull := tendsto_iidProb_on_level hd sides hk (on := on)
      (G := fun c => ∀ r ∈ s.alternatives, lineStat c s < lineStat c r)
      (f := fun c => cutPValue c s)
      (fun c c' hc => by
        refine forall₂_congr fun r hr => ?_
        have hrq := mem_treesOn.mpr ((QuartetTree.mem_alternatives.mp hr).1.trans he)
        rw [lineStat_congr hsq hc,lineStat_congr hrq hc])
      (fun _ _ hc => cutPValue_congr hsq hc)
      (supported_cut hd hs s hne heq (hpos s hcut)) hα.vanishes
    refine tendsto_iidProb_of_imp hd (Eventually.of_forall fun m ω hω => ?_)
      (tendsto_iidProb_and hd hstar hnull)
    obtain ⟨h1,h2,h3⟩ := hω
    refine ⟨h1,?_,fun hn => absurd ⟨s,hsq,hcut⟩ hn⟩
    intro t htq ht
    have hh : t = s := External.Allman2023.inducedCutSplit_unique hN ht hcut
      ((mem_treesOn.mp htq).trans he.symm)
    subst t
    refine ⟨?_,h3⟩
    obtain ⟨hm,hmin⟩ := hml (quartetCountOn sides (on m) ω) q hq
    by_contra h
    exact absurd (hmin s hsq) (h2 _
      (QuartetTree.mem_alternatives.mpr ⟨(mem_treesOn.mp hm).trans he.symm,h⟩)).not_ge
  refine tendsto_iidProb_of_imp hd (Eventually.of_forall fun m ω hω => ?_)
    (tendsto_iidProb_and hd hstar (reject_blob hd hdet hon hα hq ht))
  exact ⟨hω.1,fun s hs' hc => absurd ⟨s,hs',hc⟩ ht,fun _ => hω.2 _ (hml _ q hq).1⟩

/-- `thm:iid` A supported detectable finite law yields consistency with predetermined missing taxa. -/
theorem iid_consistency (hN : N.IsPhylogenetic) (hX : 4 ≤ Fintype.card X)
    (hd : IsDist dist) (hs : QuartetTests.DisplaysOne dist sides)
    (hdet : CFDetectable N (displayCF dist sides)) (hpos : Supported N (displayCF dist sides)) :
    Consistent N dist sides := by
  intro on hon α hα β δ hβ hδ M hM ml hml
  have tests := tendsto_iidProb_forall hd (ι := {q : Finset X // q.card = 4})
    (fun q m ω => GoodOn N ml cutPValue β (α m) (quartetCountOn sides (on m) ω) q.1)
    fun q => quartet_limit hN hd hs hdet hpos hon hα hβ hml q.2
  refine tendsto_iidProb_of_imp hd (Eventually.of_forall fun m ω hω => ?_) tests
  exact tinnikOf_eq_of_goodOn hN hX hδ hM (fun q hq => hω ⟨q,hq⟩)

end CorrelatedToB
