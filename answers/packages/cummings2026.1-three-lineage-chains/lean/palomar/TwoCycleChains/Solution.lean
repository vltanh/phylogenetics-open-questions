module

public import TwoCycleChains.Main
public import TwoCycleChains.Boundary
public import TwoCycleChains.Image
public import TwoCycleChains.ArbitraryCount

@[expose] public section

namespace TwoCycleChainsChallenge
open TwoCycleChains
open scoped BigOperators

/-- Lemma 1: exact independent-parent routing. Source-reviewed; uncompiled. -/
theorem cycle_reduction (g x y : ℝ) :
    cycle3 g x y = kernel3 (survive2 g x y) (survive3 g x y) := by
  apply TwoCycleChains.cycle_reduction <;> assumption

/-- Lemma 1: stochastic nonnegativity. Source-reviewed; uncompiled. -/
theorem cycle_nonnegative {g x y : ℝ} (hg : 0 ≤ g) (hg1 : g ≤ 1)
    (hx : 0 ≤ x) (hx1 : x ≤ 1) (hy : 0 ≤ y) (hy1 : y ≤ 1)
    (i j : Fin 7) : 0 ≤ cycle3 g x y i j := by
  apply TwoCycleChains.cycle_nonnegative <;> assumption

/-- Lemma 1: normalized routing. Source-reviewed; uncompiled. -/
theorem cycle_row_sum (g x y : ℝ) (i : Fin 7) :
    (∑ j, cycle3 g x y i j) = 1 := by
  apply TwoCycleChains.cycle_row_sum <;> assumption

/-- Lemma 1 and Theorem 4: strict survival interval. Source-reviewed; uncompiled. -/
theorem survive2_strict {g x y : ℝ} (hg : 0 < g) (hg1 : g < 1)
    (hx : 0 < x) (hx1 : x < 1) (hy : 0 < y) (hy1 : y < 1) :
    0 < survive2 g x y ∧ survive2 g x y < 1 := by
  apply TwoCycleChains.survive2_strict <;> assumption

/-- Theorem 2: exact rooted-history composition. Source-reviewed; uncompiled. -/
theorem kernel_multiplication (a b c d : ℝ) :
    mulK (kernel3 a b) (kernel3 c d) = kernel3 (a*c) (b*d) := by
  apply TwoCycleChains.kernel_multiplication <;> assumption

/-- Theorem 2: arbitrary finite chains. Source-reviewed; uncompiled. -/
theorem chain_formula (ps : List (ℝ × ℝ)) :
    chain3 ps = kernel3 (totalA ps) (totalB ps) := by
  apply TwoCycleChains.chain_formula <;> assumption

/-- Theorem 2: order independence. Source-reviewed; uncompiled. -/
theorem chain_permutation {ps qs : List (ℝ × ℝ)} (h : ps.Perm qs) :
    chain3 ps = chain3 qs := by
  apply TwoCycleChains.chain_permutation <;> assumption

/-- Theorem 2: complete kernel coordinates. Source-reviewed; uncompiled. -/
theorem kernel_coordinates (a b c d : ℝ) :
    kernel3 a b = kernel3 c d ↔ a=c ∧ b=d := by
  apply TwoCycleChains.kernel_coordinates <;> assumption

/-- Corollary 3: arbitrary finite surrounding context. Source-reviewed; uncompiled. -/
theorem contextual_equivalence {m : ℕ} {ps qs : List (ℝ × ℝ)}
    (ha : totalA ps = totalA qs) (hb : totalB ps = totalB qs)
    (u : Fin 7 → ℝ) (v : Fin 7 → Fin m → ℝ) (o : Fin m) :
    contextual u (chain3 ps) v o = contextual u (chain3 qs) v o := by
  apply TwoCycleChains.contextual_equivalence <;> assumption

/-- Theorem 4: exact ordinary-edge criterion. Source-reviewed; uncompiled. -/
theorem edge_equivalence (ps : List (ℝ × ℝ)) :
    chain3 ps = edge3 (totalA ps) ↔ totalB ps = (totalA ps)^3 := by
  apply TwoCycleChains.edge_equivalence <;> assumption

/-- Theorem 5: strictly positive finite parameters. Source-reviewed; uncompiled. -/
theorem mimic_bounds {r : ℝ} (hr : 0 < r) (hr1 : r < 1/2) :
    0 < mimicX r ∧ mimicX r < 1 ∧ 0 < mimicY r ∧ mimicY r < 1 ∧
      0 < mimicA r ∧ mimicA r < 1 := by
  apply TwoCycleChains.mimic_bounds <;> assumption

/-- Theorem 5: explicit tree-mimicking family. Source-reviewed; uncompiled. -/
theorem mimic_coordinates (r : ℝ) :
    survive2 (1/2) (mimicX r) (mimicY r) = mimicA r ∧
    survive3 (1/2) (mimicX r) (mimicY r) = (mimicA r)^3 := by
  apply TwoCycleChains.mimic_coordinates <;> assumption

/-- Theorem 5: equality of complete rooted-history kernels. Source-reviewed; uncompiled. -/
theorem mimic_cycle (r : ℝ) :
    cycle3 (1/2) (mimicX r) (mimicY r) = edge3 (mimicA r) := by
  apply TwoCycleChains.mimic_cycle <;> assumption

/-- Theorem 5: all lengths and positive spacers. Source-reviewed; uncompiled. -/
theorem edge_like_chain (as : List ℝ) :
    chain3 (as.map (fun a => (a, a^3))) = edge3 as.prod := by
  apply TwoCycleChains.edge_like_chain <;> assumption

/-- Proposition 6: positivity of cancellation witness. Source-reviewed; uncompiled. -/
theorem cancellation_bounds :
    0 < cancellationX ∧ cancellationX < 1 ∧
      0 < cancellationY ∧ cancellationY < 1 := by
  apply TwoCycleChains.cancellation_bounds <;> assumption

/-- Proposition 6: exact cancellation coordinates. Source-reviewed; uncompiled. -/
theorem cancellation_coordinates :
    survive2 (1/2) (1/2) (1/2) = 3/4 ∧
    survive3 (1/2) (1/2) (1/2) = 13/32 ∧
    survive2 (1/2) cancellationX cancellationY = 3/4 ∧
    survive3 (1/2) cancellationX cancellationY = 729/1664 := by
  apply TwoCycleChains.cancellation_coordinates <;> assumption

/-- Proposition 6: individually non-tree-like kernels. Source-reviewed; uncompiled. -/
theorem cancellation_identity :
    mulK (cycle3 (1/2) (1/2) (1/2))
      (cycle3 (1/2) cancellationX cancellationY) = edge3 (9/16) ∧
    cycle3 (1/2) (1/2) (1/2) ≠ edge3 (3/4) ∧
    cycle3 (1/2) cancellationX cancellationY ≠ edge3 (3/4) := by
  apply TwoCycleChains.cancellation_identity <;> assumption

/-- Proposition 6: positive-spacer cancellation. Source-reviewed; uncompiled. -/
theorem cancellation_with_spacer (z : ℝ) :
    mulK (mulK (cycle3 (1/2) (1/2) (1/2)) (edge3 z))
      (cycle3 (1/2) cancellationX cancellationY) = edge3 (9*z/16) := by
  apply TwoCycleChains.cancellation_with_spacer <;> assumption

/-- Lemma 7: four-lineage edge normalization. Source-reviewed; uncompiled. -/
theorem edge4_row_sum (x : ℝ) (i : Fin 6) : (∑ j, edge4 x i j) = 1 := by
  apply TwoCycleChains.edge4_row_sum <;> assumption

/-- Lemma 7: grouped parental-assignment normalization. Source-reviewed; uncompiled. -/
theorem cycle4_row_sum (g x y : ℝ) (i : Fin 6) :
    (∑ j, cycle4 g x y i j) = 1 := by
  apply TwoCycleChains.cycle4_row_sum <;> assumption

/-- Lemma 7: actual finite rooted-gene completion. Source-reviewed; uncompiled. -/
theorem root_middle_values (i : Fin 6) : rootMiddleRat i = middleWeightRat i := by
  apply TwoCycleChains.root_middle_values <;> assumption

/-- Lemma 7: unrooted quintet observation bridge. Source-reviewed; uncompiled. -/
theorem root_middle_real (i : Fin 6) : (rootMiddleRat i : ℝ) = middleWeight i := by
  apply TwoCycleChains.root_middle_real <;> assumption

/-- Theorem 8: exact four-lineage probabilities. Source-reviewed; uncompiled. -/
theorem sharp_conditional_values :
    quintetScore orderCD = 59050101889/171798691840 ∧
    quintetScore orderDC = 165103306627/515396075520 := by
  apply TwoCycleChains.sharp_conditional_values <;> assumption

/-- Theorem 8: noncommutation gap. Source-reviewed; uncompiled. -/
theorem sharp_conditional_gap :
    quintetScore orderCD - quintetScore orderDC = 4705859/201326592 := by
  apply TwoCycleChains.sharp_conditional_gap <;> assumption

/-- Corollary 9: positive binary graft probability. Source-reviewed; uncompiled. -/
theorem no_merge_below_value : noMergeBelow = 1/1024 := by
  apply TwoCycleChains.no_merge_below_value <;> assumption

/-- Corollary 9: actual positive quintet difference. Source-reviewed; uncompiled. -/
theorem sharp_quintet_gap (common : ℝ) :
    fullScore common orderCD - fullScore common orderDC = 4705859/206158430208 := by
  apply TwoCycleChains.sharp_quintet_gap <;> assumption

/-- Corollary 9: distinct unrooted quintet distributions. Source-reviewed; uncompiled. -/
theorem sharp_quintet_distinction (common : ℝ) :
    fullScore common orderCD ≠ fullScore common orderDC := by
  apply TwoCycleChains.sharp_quintet_distinction <;> assumption

/-- Theorem 10: necessary stochastic image conditions. Source-reviewed; uncompiled. -/
theorem half_image_forward {x y : ℝ} (hx : 0<x) (hx1 : x<1)
    (hy : 0<y) (hy1 : y<1) :
    HalfFeasible (survive2 (1/2) x y) (survive3 (1/2) x y) := by
  apply TwoCycleChains.half_image_forward <;> assumption

/-- Theorem 10: constructive positive inverse. Source-reviewed; uncompiled. -/
theorem half_image_inverse {a b : ℝ} (h : HalfFeasible a b) :
    0 < halfX a b ∧ halfX a b < 1 ∧ 0 < halfY a b ∧ halfY a b < 1 ∧
    survive2 (1/2) (halfX a b) (halfY a b) = a ∧
    survive3 (1/2) (halfX a b) (halfY a b) = b := by
  apply TwoCycleChains.half_image_inverse <;> assumption

/-- Theorem 10: complete half-inheritance image. Source-reviewed; uncompiled. -/
theorem half_image_iff (a b : ℝ) :
    HalfFeasible a b ↔ ∃ x y : ℝ, 0<x ∧ x<1 ∧ 0<y ∧ y<1 ∧
      survive2 (1/2) x y=a ∧ survive3 (1/2) x y=b := by
  apply TwoCycleChains.half_image_iff <;> assumption

/-- Theorem 10: uniqueness up to parent exchange. Source-reviewed; uncompiled. -/
theorem half_image_unique {x y u v : ℝ} (hxy : x+y ≠ 0)
    (ha : survive2 (1/2) x y = survive2 (1/2) u v)
    (hb : survive3 (1/2) x y = survive3 (1/2) u v) :
    (x=u ∧ y=v) ∨ (x=v ∧ y=u) := by
  apply TwoCycleChains.half_image_unique <;> assumption

/-- Corollary 11: certified one-cycle compression. Source-reviewed; uncompiled. -/
theorem single_cycle_compression (ps : List (ℝ × ℝ))
    (h : HalfFeasible (totalA ps) (totalB ps)) :
    chain3 ps = cycle3 (1/2) (halfX (totalA ps) (totalB ps))
      (halfY (totalA ps) (totalB ps)) := by
  apply TwoCycleChains.single_cycle_compression <;> assumption

/-- Theorem 12: the actual two-cycle and spacer kernel. Source-reviewed; uncompiled. -/
theorem two_kernel_coordinates (p : TwoCycleInput) :
    twoKernel p = kernel3 (twoA p) (twoB p) := by
  apply TwoCycleChains.two_kernel_coordinates <;> assumption

/-- Theorem 12: open set in all seven input parameters. Source-reviewed; uncompiled. -/
theorem collision_region_open : IsOpen collisionRegion := by
  apply TwoCycleChains.collision_region_open <;> assumption

/-- Theorem 12: exact positive witness. Source-reviewed; uncompiled. -/
theorem count_witness_coordinates :
    twoA countWitness = 8019/10000 ∧
    twoB countWitness = 130688602011/250000000000 := by
  apply TwoCycleChains.count_witness_coordinates <;> assumption

/-- Theorem 12: nonempty interior. Source-reviewed; uncompiled. -/
theorem count_witness_interior : countWitness ∈ collisionRegion := by
  apply TwoCycleChains.count_witness_interior <;> assumption

/-- Theorem 12: one-cycle representative throughout the open set. Source-reviewed; uncompiled. -/
theorem open_count_equivalence (p : TwoCycleInput) (h : p ∈ collisionRegion) :
    ∃ x y : ℝ, 0<x ∧ x<1 ∧ 0<y ∧ y<1 ∧
      twoKernel p = cycle3 (1/2) x y := by
  apply TwoCycleChains.open_count_equivalence <;> assumption

/-- Theorem 13: arbitrary positive cycle count coordinates. Source-reviewed; uncompiled. -/
theorem many_kernel_coordinates {k : ℕ} (p : ManyInput k) :
    manyKernel p = kernel3 (manyA p) (manyB p) := by
  apply TwoCycleChains.many_kernel_coordinates <;> assumption

/-- Theorem 13: open region in all 4n-1 parameters. Source-reviewed; uncompiled. -/
theorem many_region_open (k : ℕ) : IsOpen (manyRegion k) := by
  apply TwoCycleChains.many_region_open <;> assumption

/-- Theorem 13: exact interior limiting kernel. Source-reviewed; uncompiled. -/
theorem padded_many_zero (k : ℕ) :
    manyA (paddedMany k 0) = 28/31 ∧
    manyB (paddedMany k 0) = (28/31)^3 := by
  apply TwoCycleChains.padded_many_zero <;> assumption

/-- Theorem 13: strict stochastic image interior. Source-reviewed; uncompiled. -/
theorem padded_zero_interior (k : ℕ) :
    HalfInterior (manyA (paddedMany k 0)) (manyB (paddedMany k 0)) := by
  apply TwoCycleChains.padded_zero_interior <;> assumption

/-- Theorem 13: positive representative for every finite cycle count. Source-reviewed; uncompiled. -/
theorem many_region_nonempty (k : ℕ) : (manyRegion k).Nonempty := by
  apply TwoCycleChains.many_region_nonempty <;> assumption

/-- Theorem 13: one-cycle representative throughout every open region. Source-reviewed; uncompiled. -/
theorem arbitrary_count_equivalence {k : ℕ} (p : ManyInput k)
    (h : p ∈ manyRegion k) :
    ∃ x y : ℝ, 0 < x ∧ x < 1 ∧ 0 < y ∧ y < 1 ∧
      manyKernel p = cycle3 (1/2) x y := by
  apply TwoCycleChains.arbitrary_count_equivalence <;> assumption

end TwoCycleChainsChallenge
