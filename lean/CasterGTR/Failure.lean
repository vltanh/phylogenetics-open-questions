module

public import CasterGTR.Detection

/-!
# Failure on binary species quartets arbitrarily close to a clock

The contrast is the score of split 0 minus the score of split 1. In the
experiment indexed by n, a fixed species quartet displays split 0 for
true and split 1 for false. The sample size k tends to infinity for
each such experiment.
-/

@[expose] public noncomputable section

open Filter Topology Finset MeasureTheory Phylogenetics
open scoped ENNReal
open CasterGTR.History

namespace CasterGTR

variable {α : Type*} [Fintype α] [DecidableEq α] {π : α → ℝ} {Q : Matrix α α ℝ}

def Informative (π : α → ℝ) (Q : Matrix α α ℝ) (W : Pattern α → ℝ) : Prop :=
  ∃ q s x, (∀ i, 0 ≤ s i) ∧ 0 < x ∧ patternMean π Q W q s x ≠ 0

theorem adverse_of_detection (hπ : ∀ i, 0 < π i) (hn : ∑ i, π i = 1)
    (hQ : IsRateMatrix Q) {v : Leaves → ℝ} {r : ℝ} (hv : ∀ i, 0 < v i)
    (hr : 0 < r) (W : Pattern α → ℝ)
    (hd : (∀ o τ T, 0 < τ → 0 < T → average (patternMean π Q W) o v r τ T = 0) →
      ∀ q s x, 0 < x → patternMean π Q W q s x = 0) :
    ∃ b o τ T, 0 < τ ∧ 0 < T ∧ ∀ᶠ n in atTop,
        let margin := oriented b ((sample b o v r τ T).mean law (patternMean π Q W) n)
        margin ≤ 0 ∧ (Informative π Q W → margin < 0) := by
  by_cases hz : ∀ o τ T, 0 < τ → 0 < T → average (patternMean π Q W) o v r τ T = 0
  · have htie := hd hz
    refine ⟨true, 0, 1, 1, one_pos, one_pos, ?_⟩
    have h (G : Sample Draw) (n) : G.mean law (patternMean π Q W) n = 0 :=
      integral_eq_zero_of_ae (ae_of_all _ fun a => htie _ _ _ (G.gene n a).edge_pos)
    refine Eventually.of_forall fun n => ⟨by simp [oriented, h], ?_⟩
    rintro ⟨q,s,x,_,hx,hne⟩
    exact False.elim (hne (htie q s x hx))
  push Not at hz
  obtain ⟨o,τ,T,hτ,hT,hval⟩ := hz
  obtain ⟨b,hb⟩ : ∃ b, oriented b (average (patternMean π Q W) o v r τ T) < 0 := by
    rcases lt_or_gt_of_ne hval with hneg | hpos
    · exact ⟨true,hneg⟩
    · exact ⟨false,neg_lt_zero.mpr hpos⟩
  refine ⟨b,o,τ,T,hτ,hT,?_⟩
  have ht := mean_limit b o v r τ T hπ hn hQ W hv hr hτ hT
  have hc : Continuous (oriented b) := by
    cases b
    · exact continuous_neg
    · exact continuous_id
  filter_upwards [((hc.tendsto _).comp ht).eventually (gt_mem_nhds hb)] with n he
  exact ⟨he.le, fun _ => he⟩

theorem adverse_means (hπ : ∀ i, 0 < π i) (hn : ∑ i, π i = 1)
    (hQ : IsRateMatrix Q) (hrev : IsReversible π Q) (hs : ¬ RepeatedRate Q)
    {l u : ℝ} (hl : 0 < l) (hu : l < u) :
    ∃ (v : Leaves → ℝ) (r : ℝ), (∀ i, v i ∈ Set.Ioo l u) ∧ r ∈ Set.Ioo l u ∧
      ∀ W : Pattern α → ℝ, ∃ b o τ T, 0 < τ ∧ 0 < T ∧ ∀ᶠ n in atTop,
        let margin := oriented b ((sample b o v r τ T).mean law (patternMean π Q W) n)
        margin ≤ 0 ∧ (Informative π Q W → margin < 0) := by
  obtain ⟨v,hv,hgood⟩ := common_rates hπ hQ hrev hs hl hu
  obtain ⟨r,hr,hd⟩ := (Set.Ioo_infinite hu).exists_notMem_finite
    (eventually_cofinite.mp hgood)
  refine ⟨v,r,hv,hr,?_⟩
  intro W
  exact adverse_of_detection hπ hn hQ (fun i => hl.trans (hv i).1) (hl.trans hr.1)
    W (not_not.mp hd (hl.trans hr.1) W)

variable [MeasurableSpace α] [MeasurableSingletonClass α]

/-- Independent observed columns on one fixed binary species quartet. -/
def columns (π : α → ℝ) (Q : Matrix α α ℝ) (b : Bool) (o : Leaves)
    (v : Leaves → ℝ) (r τ T : ℝ) (n : ℕ) : Measure (ℕ → Pattern α) :=
  Measure.infinitePi (fun _ : ℕ => (sample b o v r τ T).law law π Q n)

/-- A single set of rates in the prescribed interval works against all
tables. Any contrast with nonzero mean on some resolved gene tree loses
strictly almost surely for all sufficiently large sample sizes. Paper `ext:single`. -/
theorem simple_failure (hπ : ∀ i, 0 < π i) (hn : ∑ i, π i = 1)
    (hQ : IsRateMatrix Q) (hrev : IsReversible π Q) (hs : ¬ RepeatedRate Q)
    {l u : ℝ} (hl : 0 < l) (hu : l < u) :
    ∃ (v : Leaves → ℝ) (r : ℝ), (∀ i, v i ∈ Set.Ioo l u) ∧ r ∈ Set.Ioo l u ∧
      ∀ W : Pattern α → ℝ, ∃ b o τ T, 0 < τ ∧ 0 < T ∧ ∀ᶠ n in atTop,
        let P := columns π Q b o v r τ T n
        limsup (fun k => P {g | 0 < ∑ i ∈ range k, oriented b (W (g i))})
          atTop ≤ 1 / 2 ∧
        (Informative π Q W → ∀ᵐ g ∂P, ∀ᶠ k in atTop,
          ∑ i ∈ range k, oriented b (W (g i)) < 0) := by
  obtain ⟨v,r,hv,hr,h⟩ := adverse_means hπ hn hQ hrev hs hl hu
  refine ⟨v,r,hv,hr,fun W => ?_⟩
  obtain ⟨b,o,τ,T,hτ,hT,hbad⟩ := h W
  refine ⟨b,o,τ,T,hτ,hT,?_⟩
  filter_upwards [hbad] with n he
  exact ⟨Sample.limsup_wins_le_half _ law hπ hn hQ W b n he.1,
    fun hsig => Sample.eventually_loses _ law hπ hn hQ W b n (he.2 hsig)⟩

end CasterGTR
