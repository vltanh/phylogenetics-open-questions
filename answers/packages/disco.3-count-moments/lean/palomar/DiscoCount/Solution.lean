module
public import DiscoCount.Defs
public import DiscoCount.Moments
public import DiscoCount.Limits
public import DiscoCount.Wings
public import DiscoCount.Filtered
public import DiscoCount.BlockDefs
public import DiscoCount.Blocks
public import DiscoCount.RareDefs
public import DiscoCount.Rare
public import DiscoCount.Expansion
public import DiscoCount.Robustness
public section

namespace DiscoCountChallenge
open MeasureTheory Set Filter ProbabilityTheory DiscoCount
open scoped Topology ENNReal
variable {Ω V L : Type*} [MeasurableSpace Ω]

section
open DiscoCount
theorem observed_first (P : CountProcess Ω V L) (h : BranchingLaws P) (i : L) :
    (∫ ω, observedReal P i ω ∂P.law) =
      (P.observationScale i * P.tipScale i) * ∫ ω, scaled P P.tree.root ω ∂P.law :=
  DiscoCount.observed_first P h i
end

section
open DiscoCount
theorem observed_cross (P : CountProcess Ω V L) (h : BranchingLaws P) (i j : L) (hne : i ≠ j) :
    (∫ ω, observedReal P i ω * observedReal P j ω ∂P.law) =
      (P.observationScale i * P.tipScale i) * (P.observationScale j * P.tipScale j) *
        ∫ ω, (scaled P (P.tree.lca i j) ω)^2 ∂P.law :=
  DiscoCount.observed_cross P h i j hne
end

section
open DiscoCount
theorem survival_positive [Nonempty L] (P : CountProcess Ω V L) (h : BranchingLaws P) :
    0 < survival P :=
  DiscoCount.survival_positive P h
end

section
open DiscoCount
theorem copy_count_similarity [Nonempty L] (P : CountProcess Ω V L) (h : BranchingLaws P) :
    0 < survival P ∧ ∀ i j, i ≠ j → similarity P i j = nodeSimilarity P (P.tree.lca i j) :=
  DiscoCount.copy_count_similarity P h
end

section
open DiscoCount
theorem second_moment_step (P : CountProcess Ω V L) (h : BranchingLaws P)
    (v w : V) (edge : P.tree.edge v w) :
    (∫ ω, (scaled P w ω - scaled P v ω)^2 ∂P.law) =
      (∫ ω, scaled P w ω ^ 2 ∂P.law) - ∫ ω, scaled P v ω ^ 2 ∂P.law :=
  DiscoCount.second_moment_step P h v w edge
end

section
open DiscoCount
theorem positive_internal_increment [Nonempty L] (P : CountProcess Ω V L) (h : BranchingLaws P)
    (v w : V) (edge : P.tree.internalEdge v w) :
    nodeSimilarity P v < nodeSimilarity P w :=
  DiscoCount.positive_internal_increment P h v w edge
end

section
open DiscoCount
theorem iid_ratio_limit {ι : Type*} [Fintype ι] (μ : Measure Ω)
    (X Y : ι → ℕ → Ω → ℝ)
    (hint : ∀ i, Integrable (X i 0) μ ∧ Integrable (Y i 0) μ)
    (hind : ∀ i, Pairwise (fun j k => IndepFun (X i j) (X i k) μ) ∧
      Pairwise (fun j k => IndepFun (Y i j) (Y i k) μ))
    (hid : ∀ i j, IdentDistrib (X i j) (X i 0) μ μ ∧ IdentDistrib (Y i j) (Y i 0) μ μ)
    (hy : ∀ i, 0 < ∫ ω, Y i 0 ω ∂μ) :
    ∀ᵐ ω ∂μ, ∀ i, Tendsto (fun m : ℕ =>
        (∑ j ∈ Finset.range m, X i j ω) / (∑ j ∈ Finset.range m, Y i j ω)) atTop
      (𝓝 ((∫ z, X i 0 z ∂μ) / (∫ z, Y i 0 z ∂μ))) :=
  DiscoCount.iid_ratio_limit μ X Y hint hind hid hy
end

section
open DiscoCount
theorem count_limit [Nonempty L] (P : CountProcess Ω V L) (h : BranchingLaws P)
    (i j : L) (hne : i ≠ j) (X Y Z : ℕ → ℝ)
    (hx : Tendsto X atTop (𝓝 (observedMean P (observedReal P i))))
    (hy : Tendsto Y atTop (𝓝 (observedMean P (observedReal P j))))
    (hz : Tendsto Z atTop (𝓝 (observedMean P (fun ω => observedReal P i ω * observedReal P j ω)))) :
    Tendsto (fun m => Z m / (X m * Y m)) atTop (𝓝 (nodeSimilarity P (P.tree.lca i j))) :=
  DiscoCount.count_limit P h i j hne X Y Z hx hy hz
end

section
open DiscoCount
theorem height_distance [DecidableEq L] (P : CountProcess Ω V L)
    (i j : L) (hne : i ≠ j) (K : ℝ) (hk : similarity P i j < K)
    (hs : similarity P i j = nodeSimilarity P (P.tree.lca i j)) :
    0 < leafDistance P K i j ∧ leafDistance P K i j =
      2*((K - nodeSimilarity P (P.tree.lca i j))/2) :=
  DiscoCount.height_distance P i j hne K hk hs
end

section
open DiscoCount
theorem mean_comparison {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (x : ι → ℝ) (b : ℝ) (h : ∀ i ∈ s, x i < b) :
    (∑ i ∈ s, x i) / s.card < b :=
  DiscoCount.mean_comparison s hs x b h
end

section
open DiscoCount
theorem sibling_separation (a b x y g : ℝ) (hg : a + g ≤ b)
    (hx : |x-a| < g/2) (hy : |y-b| < g/2) :
    x < a + g/2 ∧ a + g/2 < y :=
  DiscoCount.sibling_separation a b x y g hg hx hy
end

section
open DiscoCount
theorem count_error (a b z r u : ℝ) (hu : 0 ≤ u) (hv : u < 1) (hr : 0 ≤ r)
    (ha : |a-1| ≤ u) (hb : |b-1| ≤ u) (hz : |z-r| ≤ u) :
    |z/(a*b)-r| ≤ (u+r*(2*u+u^2))/(1-u)^2 :=
  DiscoCount.count_error a b z r u hu hv hr ha hb hz
end

section
open DiscoCount
theorem path_wing (a b c : ℝ) :
    (a+b-c)/2 + (a+c-b)/2 = a :=
  DiscoCount.path_wing a b c
end

section
open DiscoCount
theorem positive_pendant (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : c ≤ 1) :
    0 < 1/2 + (a+b-c)/2 :=
  DiscoCount.positive_pendant a b c ha hb hc
end

section
open DiscoCount
theorem positive_unfiltered_internal_length (x : InternalWingData)
    (ha : 0 < x.a) (hb : 0 < x.b) (hc : 0 < x.c) (hd : 0 < x.d)
    (hqv : 0 < x.qv) (hqv' : x.qv ≤ 1) (hqw : 0 < x.qw) (hqw' : x.qw ≤ 1) :
    0 < wingEdgeLength x :=
  DiscoCount.positive_unfiltered_internal_length x ha hb hc hd hqv hqv' hqw hqw'
end

section
open DiscoCount
theorem exchangeable_length (a b c d u v : ℝ) (hu : u < a+b) (hv : v < c+d) :
    0 < (a+b-u+c+d-v)/2 :=
  DiscoCount.exchangeable_length a b c d u v hu hv
end

section
open DiscoCount
theorem twin_reattachment (dij dai daj dab : ℝ)
    (hi : 3 ≤ dai) (hj : 3 ≤ daj) (hab : dab = 2) (hij : dij ≤ 7/2) :
    (dij - dai - daj + dab)/2 ≤ -1/4 :=
  DiscoCount.twin_reattachment dij dai daj dab hi hj hab hij
end

section
open DiscoCount
theorem stable_optimum {ι : Type*} [Fintype ι] (w v D E : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hv : ∀ i, 0 ≤ v i)
    (hs : ∑ i, (w i + v i) ≤ 6)
    {ε : ℝ} (he : 0 ≤ ε) (hr : ε < 5/336)
    (h : ∀ i, |E i - D i| ≤ ε)
    (gap : 5/56 ≤ (∑ i, v i * D i) - ∑ i, w i * D i) :
    (∑ i, w i * E i) < ∑ i, v i * E i :=
  DiscoCount.stable_optimum w v D E hw hv hs he hr h gap
end

section
open DiscoCount
theorem filtered_quartet_violation :
    let d := filteredDistance attach5 survive5
    d 0 1 + d 3 4 = 4 ∧ d 0 3 + d 1 4 = 77/12 ∧
      d 0 4 + d 1 3 = 32/5 :=
  DiscoCount.filtered_quartet_violation
end

section
open DiscoCount
theorem filtered_bme_improving_nni :
    let d := filteredDistance attach6 survive6
    bmeScore swapped6 d - bmeScore attach6 d =
      (-4080222881697 : ℚ) / 164961142040000 ∧
      bmeScore swapped6 d - bmeScore attach6 d < -1/50 :=
  DiscoCount.filtered_bme_improving_nni
end

section
open DiscoCount
theorem block_quartet_violation :
    let d := blockDistance
    d 0 2 = 3 ∧ d 3 4 = 3 ∧ d 2 3 = 15/7 ∧
      d 0 4 = 7/2 ∧ d 0 3 = 22/7 ∧ d 2 4 = 22/7 ∧
      d 0 4 + d 2 3 < d 0 2 + d 3 4 ∧ d 0 2 + d 3 4 < d 0 3 + d 2 4 :=
  DiscoCount.block_quartet_violation
end

section
open DiscoCount
theorem block_bme_improving_nni :
    let d := blockDistance
    bmeScore attach6 d = 447/56 ∧ threeCherryBme d = 221/28 ∧
      threeCherryBme d - bmeScore attach6 d = -5/56 ∧
      threeCherryBme d < bmeScore attach6 d :=
  DiscoCount.block_bme_improving_nni
end

section
open DiscoCount
theorem rare_den_pos (clamp : Bool) (i j : ℕ) (hij : i < j) (hj : j < 4) :
    0 < rareDen clamp false i j :=
  DiscoCount.rare_den_pos clamp i j hij hj
end

section
open DiscoCount
theorem rare_coefficients (clamp mean : Bool) :
    rareG (rareBase clamp mean) = 0 ∧ rareH (rareBase clamp mean) = 0 ∧
    rareG (rareSlope clamp mean) = (if clamp then (if mean then 233/512 else 105/256)
      else if mean then 1/64 else 13/256) ∧
    rareH (rareSlope clamp mean) = (if clamp then (if mean then -5/512 else -35/512)
      else if mean then -3/32 else -5/256) :=
  DiscoCount.rare_coefficients clamp mean
end

section
open DiscoCount
theorem rare_ranges (clamp mean : Bool) (i j : ℕ) (hij : i < j) (hj : j < 4) :
    1/32 ≤ rareDen clamp false i j ∧ 0 ≤ rareDen clamp true i j ∧ rareDen clamp true i j ≤ 2 ∧
    |rareBase clamp mean i j| ≤ 2 ∧ |rareSlope clamp mean i j| ≤ 256 :=
  DiscoCount.rare_ranges clamp mean i j hij hj
end

section
open DiscoCount
theorem rare_tail (f : ℝ) (hf : 0 ≤ f) (hu : f ≤ 1/10)
    (z : ℕ → ℝ) (hz : ∀ j, 0 ≤ z j)
    (hb : ∀ j, z j ≤ 3*((j:ℝ)+3)^3 * f^(j+2)) :
    Summable z ∧ ∑' j, z j ≤ 108 * f^2 :=
  DiscoCount.rare_tail f hf hu z hz hb
end

section
open DiscoCount
theorem rare_ratio (f r s x y h N T : ℝ)
    (hf : 0 ≤ f) (hu : f ≤ 1/1000000000)
    (hr : 1/32 ≤ r) (hs : 0 ≤ s) (hs' : s ≤ 2)
    (hx : |x| ≤ 2) (hh : |h| ≤ 256) (he : y - s*x = r*h)
    (hn : |N - (r*x + f*y)| ≤ 400*f^2) (ht : |T - (r + f*s)| ≤ 400*f^2) :
    0 < T ∧ |N/T - (x + f*h)| ≤ 200000*f^2 :=
  DiscoCount.rare_ratio f r s x y h N T hf hu hr hs hs' hx hh he hn ht
end

section
open DiscoCount
theorem rare_sign (f G H g h : ℝ) (hf : 0 < f) (hu : f ≤ 1/1000000000)
    (hg : 1/128 ≤ g) (hh : h ≤ -1/128)
    (hG : |G - f*g| ≤ 800000*f^2) (hH : |H - f*h| ≤ 800000*f^2) :
    H < 0 ∧ 0 < G :=
  DiscoCount.rare_sign f G H g h hf hu hg hh hG hH
end

section
open DiscoCount
theorem rare_failure (clamp mean : Bool) (f : ℝ) (D : ℕ → ℕ → ℝ)
    (hf : 0 < f) (hu : f ≤ 1/1000000000)
    (herr : ∀ i j, i < j → j < 4 →
      |D i j - ((rareBase clamp mean i j : ℝ) + f * rareSlope clamp mean i j)| ≤ 200000*f^2) :
    D 0 3 + D 1 2 < D 0 1 + D 2 3 ∧ D 0 1 + D 2 3 < D 0 2 + D 1 3 :=
  DiscoCount.rare_failure clamp mean f D hf hu herr
end

section
open DiscoCount
theorem rare_estimator (clamp mean : Bool) (f : ℝ) (N T : ℕ → ℕ → ℝ)
    (hf : 0 < f) (hu : f ≤ 1/1000000000)
    (hn : ∀ i j, i < j → j < 4 →
      |N i j - ((rareNum clamp false mean i j : ℝ) + f * rareNum clamp true mean i j)| ≤ 400*f^2)
    (ht : ∀ i j, i < j → j < 4 →
      |T i j - ((rareDen clamp false i j : ℝ) + f * rareDen clamp true i j)| ≤ 400*f^2) :
    let D := fun i j => N i j / T i j
    D 0 3 + D 1 2 < D 0 1 + D 2 3 ∧ D 0 1 + D 2 3 < D 0 2 + D 1 3 :=
  DiscoCount.rare_estimator clamp mean f N T hf hu hn ht
end

section
open DiscoCount
theorem clock_error (rate H L ε : ℝ)
    (hl : 0 ≤ rate) (hu : rate ≤ 1/10000000) (hh : 0 ≤ H)
    (hh' : H ≤ 2) (hL : L ≤ 8) (he : ε ≤ 1/10000000) :
    6 * (Real.exp (rate*H) - Real.exp (-rate*L) + 8*ε) ≤ 12/1000000 :=
  DiscoCount.clock_error rate H L ε hl hu hh hh' hL he
end

section
open DiscoCount
theorem clock_ratio (a b x y : ℝ) (hb : 7/256 ≤ b) (ha : 0 ≤ a) (hu : a ≤ 5*b)
    (hx : |x-a| ≤ 5*(12/1000000)) (hy : |y-b| ≤ 12/1000000) :
    0 < y ∧ |x/y - a/b| < 1/200 :=
  DiscoCount.clock_ratio a b x y hb ha hu hx hy
end

section
open DiscoCount
theorem mask_error (f : ℝ) (hf : 0 ≤ f) (hu : f ≤ 1) (m : ℕ) (hm : m ≤ 3) :
    |(1-f^2)^m - 1| ≤ 3*f^2 :=
  DiscoCount.mask_error f hf hu m hm
end

section
open DiscoCount
theorem expansion_error (f x y a b t : ℝ) (hf : 0 ≤ f) (hu : f ≤ 1/10)
    (hx : |x-a| ≤ 144*f^2) (hy : |y-b| ≤ 144*f^2)
    (ht : 0 ≤ t) (ht' : t ≤ 108*f^2) :
    |x + f*y + t - (a + f*b)| ≤ 400*f^2 :=
  DiscoCount.expansion_error f x y a b t hf hu hx hy ht ht'
end

end DiscoCountChallenge
