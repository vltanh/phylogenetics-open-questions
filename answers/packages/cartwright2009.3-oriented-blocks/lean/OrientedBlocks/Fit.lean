module

public import OrientedBlocks.FitDefs

set_option autoImplicit false

@[expose] public section

noncomputable section
namespace OrientedBlocks
open Finset
open scoped Classical
open Filter Topology

variable {Θ X : Type} [TopologicalSpace Θ] [CompactSpace Θ] {L : Θ → X → ℝ}
  {S : ℕ → Finset X} {E : ℕ → X → ℝ} {θ : Θ} {a : ℕ → Θ}

theorem finite_minimizer (hL : Continuous L) (t : Θ) (E : ℕ → X → ℝ) (S : ℕ → Finset X)
    (hS : ∀ n, (S n).Nonempty) : ∃ a, minimizes L E S hS a := by
  have h (n : ℕ) : Continuous (maxLoss L (E n) (S n) (hS n)) := by
    have hh := Continuous.finset_sup' (hS n)
      (f := fun x t => dist (L t x) (E n x))
      (fun x _ => (continuous_pi_iff.mp hL x).dist continuous_const)
    unfold maxLoss
    simpa only [show (S n).sup' (hS n) (fun x t => dist (L t x) (E n x)) =
        (fun t => (S n).sup' (hS n) (fun x => dist (L t x) (E n x))) from
        funext (fun t => Finset.sup'_apply _ _ t)] using hh
  choose a ha using fun n =>
    isCompact_univ.exists_isMinOn ⟨t,Set.mem_univ t⟩ (h n).continuousOn
  exact ⟨a,fun n x => (ha n).2 (Set.mem_univ x)⟩

private theorem tail_atom {μ : X → ℝ} {T : Finset X} {ε : ℝ} (hn : ∀ x, 0 ≤ μ x)
    (hs : HasSum μ 1) (ht : 1 - ε < ∑ i ∈ T, μ i) {x : X} (hx : x ∉ T) :
    μ x < ε := by
  have hb := (hs.summable.sum_le_tsum (insert x T) fun i _ => hn i).trans hs.tsum_eq.le
  rw [sum_insert hx] at hb
  linarith

theorem uniform_mass {μ : X → ℝ} (hn : ∀ x, 0 ≤ μ x) (hs : HasSum μ 1)
    (he : ∀ n x, 0 ≤ E n x) (hm : ∀ n, HasSum (E n) 1)
    (h : ∀ x, Tendsto (fun n => E n x) atTop (𝓝 (μ x))) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ x, dist (E n x) (μ x) < ε := by
  have hl : 1-ε < 1 := sub_lt_self _ hε
  have hh : Tendsto (fun T : Finset X => ∑ x ∈ T, μ x) atTop (𝓝 1) := hs
  obtain ⟨T,hT⟩ := (hh.eventually (lt_mem_nhds hl)).exists
  have he' := tendsto_finsetSum T (f := fun x n => E n x) fun x _ => h x
  have hF : ∀ᶠ n in atTop, ∀ x ∈ T, dist (E n x) (μ x) < ε :=
    (eventually_all_finset T).mpr (fun x _ => (Metric.tendsto_nhds.mp (h x) ε hε))
  filter_upwards [he'.eventually (lt_mem_nhds hT),hF] with n hw hf
  intro x
  by_cases hx : x ∈ T
  · exact hf _ hx
  have ht := tail_atom hn hs hT hx
  have hq := tail_atom (he n) (hm n) hw hx
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith [he n x,hn x]

theorem consistent_minimizer (hL : Continuous L) (hi : Function.Injective L)
    (hn : ∀ x, 0 ≤ L θ x) (hs : HasSum (L θ) 1)
    (he : ∀ n x, 0 ≤ E n x) (hm : ∀ n, HasSum (E n) 1)
    (h : ∀ x, Tendsto (fun n => E n x) atTop (𝓝 (L θ x)))
    (hS : ∀ n, (S n).Nonempty) (hT : ∀ x, ∀ᶠ n in atTop, x ∈ S n)
    (ha : minimizes L E S hS a) : Tendsto a atTop (𝓝 θ) := by
  rw [(hL.isClosedEmbedding hi).isEmbedding.tendsto_nhds_iff,tendsto_pi_nhds]
  intro x
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hT x,uniform_mass hn hs he hm h (half_pos hε)] with n hx hδ
  have h₀ : maxLoss L (E n) (S n) (hS n) θ ≤ ε / 2 :=
    sup'_le _ _ (fun y _ => by rw [dist_comm]; exact (hδ y).le)
  have h₁ : dist (L (a n) x) (E n x) ≤ maxLoss L (E n) (S n) (hS n) (a n) :=
    le_sup' (fun y => dist (L (a n) y) (E n y)) hx
  exact (dist_triangle _ (E n x) _).trans_lt (by
    dsimp
    linarith [h₁.trans ((ha n θ).trans h₀),hδ x])
end OrientedBlocks
