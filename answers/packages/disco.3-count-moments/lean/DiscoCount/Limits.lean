module
public import DiscoCount.Moments

@[expose] public noncomputable section
open MeasureTheory Set Filter ProbabilityTheory
open scoped Topology ENNReal

namespace DiscoCount
variable {Ω V L : Type*} [MeasurableSpace Ω]

theorem iid_ratio_limit {ι : Type*} [Fintype ι] (μ : Measure Ω)
    (X Y : ι → ℕ → Ω → ℝ)
    (hint : ∀ i, Integrable (X i 0) μ ∧ Integrable (Y i 0) μ)
    (hind : ∀ i, Pairwise (fun j k => IndepFun (X i j) (X i k) μ) ∧
      Pairwise (fun j k => IndepFun (Y i j) (Y i k) μ))
    (hid : ∀ i j, IdentDistrib (X i j) (X i 0) μ μ ∧ IdentDistrib (Y i j) (Y i 0) μ μ)
    (hy : ∀ i, 0 < ∫ ω, Y i 0 ω ∂μ) :
    ∀ᵐ ω ∂μ, ∀ i, Tendsto (fun m : ℕ =>
        (∑ j ∈ Finset.range m, X i j ω) / (∑ j ∈ Finset.range m, Y i j ω)) atTop
      (𝓝 ((∫ z, X i 0 z ∂μ) / (∫ z, Y i 0 z ∂μ))) := by
  rw [ae_all_iff]
  intro i
  filter_upwards [strong_law_ae_real (X i) (hint i).1 (hind i).1 (fun j => (hid i j).1),
    strong_law_ae_real (Y i) (hint i).2 (hind i).2 (fun j => (hid i j).2)] with ω hx hy'
  refine (hx.div hy' (hy i).ne').congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with m hm
  exact div_div_div_cancel_right₀ (show (m:ℝ) ≠ 0 by positivity) _ _

theorem count_limit [Nonempty L] (P : CountProcess Ω V L) (h : BranchingLaws P)
    (i j : L) (hne : i ≠ j) (X Y Z : ℕ → ℝ)
    (hx : Tendsto X atTop (𝓝 (observedMean P (observedReal P i))))
    (hy : Tendsto Y atTop (𝓝 (observedMean P (observedReal P j))))
    (hz : Tendsto Z atTop (𝓝 (observedMean P (fun ω => observedReal P i ω * observedReal P j ω)))) :
    Tendsto (fun m => Z m / (X m * Y m)) atTop (𝓝 (nodeSimilarity P (P.tree.lca i j))) := by
  have pos (a : L) : 0 < observedMean P (observedReal P a) := by
    unfold observedMean
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun ω hw => by
      have hd : ¬ 0 < P.observed a ω := fun hp => hw ⟨a,hp⟩
      simp [observedReal, Nat.eq_zero_of_not_pos hd]), observed_first P h a]
    exact div_pos (mul_pos (mul_pos (h.positiveObservationScale a) (h.positiveTipScale a))
      h.positiveMean) (survival_positive P h)
  rw [← (copy_count_similarity P h).2 i j hne]
  exact hz.div (hx.mul hy) (mul_pos (pos i) (pos j)).ne'

theorem height_distance [DecidableEq L] (P : CountProcess Ω V L)
    (i j : L) (hne : i ≠ j) (K : ℝ) (hk : similarity P i j < K)
    (hs : similarity P i j = nodeSimilarity P (P.tree.lca i j)) :
    0 < leafDistance P K i j ∧ leafDistance P K i j =
      2*((K - nodeSimilarity P (P.tree.lca i j))/2) := by
  rw [leafDistance, ite_eq_right hne]
  exact ⟨sub_pos.mpr hk, by rw [hs]; ring⟩

theorem mean_comparison {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (x : ι → ℝ) (b : ℝ) (h : ∀ i ∈ s, x i < b) :
    (∑ i ∈ s, x i) / s.card < b := by
  rw [div_lt_iff₀ (by exact_mod_cast Finset.card_pos.mpr hs)]
  simpa [mul_comm] using Finset.sum_lt_sum_of_nonempty hs h

theorem sibling_separation (a b x y g : ℝ) (hg : a + g ≤ b)
    (hx : |x-a| < g/2) (hy : |y-b| < g/2) :
    x < a + g/2 ∧ a + g/2 < y := by
  constructor <;> linarith [abs_lt.mp hx, abs_lt.mp hy]

theorem count_error (a b z r u : ℝ) (hu : 0 ≤ u) (hv : u < 1) (hr : 0 ≤ r)
    (ha : |a-1| ≤ u) (hb : |b-1| ≤ u) (hz : |z-r| ≤ u) :
    |z/(a*b)-r| ≤ (u+r*(2*u+u^2))/(1-u)^2 := by
  have hlo : (1-u)^2 ≤ a*b := by
    simpa [sq] using mul_le_mul (show 1-u ≤ a by linarith [abs_le.mp ha])
      (show 1-u ≤ b by linarith [abs_le.mp hb]) (by linarith) (by linarith [abs_le.mp ha])
  have hhi : a*b ≤ (1+u)^2 := by
    simpa [sq] using mul_le_mul (show a ≤ 1+u by linarith [abs_le.mp ha])
      (show b ≤ 1+u by linarith [abs_le.mp hb]) (by linarith [abs_le.mp hb]) (by linarith)
  have hp : 0 < (1-u)^2 := sq_pos_of_pos (by linarith)
  have hp' := hp.trans_le hlo
  rw [div_sub' hp'.ne', abs_div, abs_of_pos hp']
  refine div_le_div₀ (by positivity) ?_ hp hlo
  have hh : |1-a*b| ≤ 2*u+u^2 := by rw [abs_le]; constructor <;> nlinarith
  rw [show z-a*b*r = (z-r) + r*(1-a*b) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_of_nonneg hr]
  exact add_le_add hz (mul_le_mul_of_nonneg_left hh hr)

end DiscoCount
