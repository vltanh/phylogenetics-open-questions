module

public import TwoCycleChains.MimicDefs
public import TwoCycleChains.ContextDefs

@[expose] public section

namespace TwoCycleChainsChallenge
open TwoCycleChains
open scoped BigOperators Topology

theorem cycle_reduction (g x y : ℝ) :
    cycle3 g x y = kernel3 (survive2 g x y) (survive3 g x y) := by
  sorry

theorem cycle_nonnegative {g x y : ℝ} (hg : 0 ≤ g) (hg1 : g ≤ 1)
    (hx : 0 ≤ x) (hx1 : x ≤ 1) (hy : 0 ≤ y) (hy1 : y ≤ 1)
    (i j : Fin 7) : 0 ≤ cycle3 g x y i j := by
  sorry

theorem cycle_row_sum (g x y : ℝ) (i : Fin 7) :
    (∑ j, cycle3 g x y i j) = 1 := by
  sorry

theorem survive2_strict {g x y : ℝ} (hg : 0 < g) (hg1 : g < 1)
    (hx : 0 < x) (hx1 : x < 1) (hy : 0 < y) (hy1 : y < 1) :
    0 < survive2 g x y ∧ survive2 g x y < 1 := by
  sorry

theorem kernel_multiplication (a b c d : ℝ) :
    mulK (kernel3 a b) (kernel3 c d) = kernel3 (a*c) (b*d) := by
  sorry

theorem chain_formula (ps : List (ℝ × ℝ)) :
    chain3 ps = kernel3 (totalA ps) (totalB ps) := by
  sorry

theorem chain_permutation {ps qs : List (ℝ × ℝ)} (h : ps.Perm qs) :
    chain3 ps = chain3 qs := by
  sorry

theorem kernel_coordinates (a b c d : ℝ) :
    kernel3 a b = kernel3 c d ↔ a=c ∧ b=d := by
  sorry

theorem contextual_equivalence {m : ℕ} {ps qs : List (ℝ × ℝ)}
    (ha : totalA ps = totalA qs) (hb : totalB ps = totalB qs)
    (u : Fin 7 → ℝ) (v : Fin 7 → Fin m → ℝ) (o : Fin m) :
    contextual u (chain3 ps) v o = contextual u (chain3 qs) v o := by
  sorry

theorem edge_equivalence (ps : List (ℝ × ℝ)) :
    chain3 ps = edge3 (totalA ps) ↔ totalB ps = (totalA ps)^3 := by
  sorry

theorem mimic_bounds {r : ℝ} (hr : 0 < r) (hr1 : r < 1/2) :
    0 < mimicX r ∧ mimicX r < 1 ∧ 0 < mimicY r ∧ mimicY r < 1 ∧
      0 < mimicA r ∧ mimicA r < 1 := by
  sorry

theorem mimic_coordinates (r : ℝ) :
    survive2 (1/2) (mimicX r) (mimicY r) = mimicA r ∧
    survive3 (1/2) (mimicX r) (mimicY r) = (mimicA r)^3 := by
  sorry

theorem mimic_cycle (r : ℝ) :
    cycle3 (1/2) (mimicX r) (mimicY r) = edge3 (mimicA r) := by
  sorry

theorem edge_like_chain (as : List ℝ) :
    chain3 (as.map (fun a => (a, a^3))) = edge3 as.prod := by
  sorry

theorem cancellation_bounds :
    0 < cancellationX ∧ cancellationX < 1 ∧
      0 < cancellationY ∧ cancellationY < 1 := by
  sorry

theorem cancellation_coordinates :
    survive2 (1/2) (1/2) (1/2) = 3/4 ∧
    survive3 (1/2) (1/2) (1/2) = 13/32 ∧
    survive2 (1/2) cancellationX cancellationY = 3/4 ∧
    survive3 (1/2) cancellationX cancellationY = 729/1664 := by
  sorry

theorem cancellation_identity :
    mulK (cycle3 (1/2) (1/2) (1/2))
      (cycle3 (1/2) cancellationX cancellationY) = edge3 (9/16) ∧
    cycle3 (1/2) (1/2) (1/2) ≠ edge3 (3/4) ∧
    cycle3 (1/2) cancellationX cancellationY ≠ edge3 (3/4) := by
  sorry

theorem cancellation_with_spacer (z : ℝ) :
    mulK (mulK (cycle3 (1/2) (1/2) (1/2)) (edge3 z))
      (cycle3 (1/2) cancellationX cancellationY) = edge3 (9*z/16) := by
  sorry

theorem edge4_row_sum (x : ℝ) (i : Fin 6) : (∑ j, edge4 x i j) = 1 := by
  sorry

theorem cycle4_row_sum (g x y : ℝ) (i : Fin 6) :
    (∑ j, cycle4 g x y i j) = 1 := by
  sorry

theorem root_middle_values (i : Fin 6) : rootMiddleRat i = middleWeightRat i := by
  sorry

theorem root_middle_real (i : Fin 6) : (rootMiddleRat i : ℝ) = middleWeight i := by
  sorry

theorem sharp_conditional_values :
    quintetScore orderCD = 59050101889/171798691840 ∧
    quintetScore orderDC = 165103306627/515396075520 := by
  sorry

theorem sharp_conditional_gap :
    quintetScore orderCD - quintetScore orderDC = 4705859/201326592 := by
  sorry

theorem no_merge_below_value : noMergeBelow = 1/1024 := by
  sorry

theorem sharp_quintet_gap (common : ℝ) :
    fullScore common orderCD - fullScore common orderDC = 4705859/206158430208 := by
  sorry

theorem sharp_quintet_distinction (common : ℝ) :
    fullScore common orderCD ≠ fullScore common orderDC := by
  sorry

theorem half_image_forward {x y : ℝ} (hx : 0<x) (hx1 : x<1)
    (hy : 0<y) (hy1 : y<1) :
    HalfFeasible (survive2 (1/2) x y) (survive3 (1/2) x y) := by
  sorry

theorem half_image_inverse {a b : ℝ} (h : HalfFeasible a b) :
    0 < halfX a b ∧ halfX a b < 1 ∧ 0 < halfY a b ∧ halfY a b < 1 ∧
    survive2 (1/2) (halfX a b) (halfY a b) = a ∧
    survive3 (1/2) (halfX a b) (halfY a b) = b := by
  sorry

theorem half_image_iff (a b : ℝ) :
    HalfFeasible a b ↔ ∃ x y : ℝ, 0<x ∧ x<1 ∧ 0<y ∧ y<1 ∧
      survive2 (1/2) x y=a ∧ survive3 (1/2) x y=b := by
  sorry

theorem half_image_unique {x y u v : ℝ} (hxy : x+y ≠ 0)
    (ha : survive2 (1/2) x y = survive2 (1/2) u v)
    (hb : survive3 (1/2) x y = survive3 (1/2) u v) :
    (x=u ∧ y=v) ∨ (x=v ∧ y=u) := by
  sorry

theorem single_cycle_compression (ps : List (ℝ × ℝ))
    (h : HalfFeasible (totalA ps) (totalB ps)) :
    chain3 ps = cycle3 (1/2) (halfX (totalA ps) (totalB ps))
      (halfY (totalA ps) (totalB ps)) := by
  sorry

theorem two_kernel_coordinates (p : TwoCycleInput) :
    twoKernel p = kernel3 (twoA p) (twoB p) := by
  sorry

theorem collision_region_open : IsOpen collisionRegion := by
  sorry

theorem count_witness_coordinates :
    twoA countWitness = 8019/10000 ∧
    twoB countWitness = 130688602011/250000000000 := by
  sorry

theorem count_witness_interior : countWitness ∈ collisionRegion := by
  sorry

theorem open_count_equivalence (p : TwoCycleInput) (h : p ∈ collisionRegion) :
    ∃ x y : ℝ, 0<x ∧ x<1 ∧ 0<y ∧ y<1 ∧
      twoKernel p = cycle3 (1/2) x y := by
  sorry

theorem many_kernel_coordinates {k : ℕ} (p : ManyInput k) :
    manyKernel p = kernel3 (manyA p) (manyB p) := by
  sorry

theorem many_region_open (k : ℕ) : IsOpen (manyRegion k) := by
  sorry

theorem padded_many_zero (k : ℕ) :
    manyA (paddedMany k 0) = 28/31 ∧
    manyB (paddedMany k 0) = (28/31)^3 := by
  sorry

theorem padded_zero_interior (k : ℕ) :
    HalfInterior (manyA (paddedMany k 0)) (manyB (paddedMany k 0)) := by
  sorry

theorem many_region_nonempty (k : ℕ) : (manyRegion k).Nonempty := by
  sorry

theorem arbitrary_count_equivalence {k : ℕ} (p : ManyInput k)
    (h : p ∈ manyRegion k) :
    ∃ x y : ℝ, 0 < x ∧ x < 1 ∧ 0 < y ∧ y < 1 ∧
      manyKernel p = cycle3 (1/2) x y := by
  sorry

theorem edge_response (x q : ℝ) :
    act (edge4 x) (profile q) = profile (x^6*q) := by
  sorry

theorem cycle_response (g x y q : ℝ) :
    act (cycle4 g x y) (profile q) = profile (offset4 g x y + survive4 g x y*q) := by
  sorry

theorem chain_response (ps : List Segment) (q : ℝ) :
    act (product4 ps) (profile q) = profile (read4 (summary ps) q) := by
  sorry

theorem chain_triple (ps : List Segment) :
    product3 ps = kernel3 (summary ps 0) (summary ps 1) := by
  sorry

theorem summary_append (ps qs : List Segment) :
    summary (ps ++ qs) = combine (summary ps) (summary qs) := by
  sorry

theorem summary_iff (ps qs : List Segment) :
    Equivalent ps qs ↔ summary ps = summary qs := by
  sorry

theorem graft3_eq (ps : List Segment) :
    graft3 ps = (summary ps 0/48,107 * summary ps 1/327680) := by
  sorry

theorem graft4_eq (ps : List Segment) (z : ℝ) :
    graft4 ps z = 19/96 + (summary ps 3 - (2/15)*summary ps 2*z^6)/1024 := by
  sorry

theorem tests_iff (ps qs : List Segment) :
    tests ps = tests qs ↔ Equivalent ps qs := by
  sorry

theorem separated_swap (before after : List Segment) (p q : Segment) (z u : ℝ) :
    read4 (summary (before ++ [p,.edge z,q] ++ after)) u -
    read4 (summary (before ++ [q,.edge z,p] ++ after)) u =
      summary before 2 *
        ((1-signature q 2*z^6)*signature p 3 - (1-signature p 2*z^6)*signature q 3) := by
  sorry

theorem replace_by_edge (ps : List Segment) (z : ℝ) :
    Equivalent ps [.edge z] ↔
      summary ps 0 = z ∧ summary ps 1 = z^3 ∧ summary ps 2 = z^6 ∧ summary ps 3 = 0 := by
  sorry

theorem cycle_identity (g x y : ℝ) :
    let r := g*(1-x)
    let s := (1-g)*(1-y)
    survive3 g x y - (survive2 g x y)^3 + 3/2*offset4 g x y =
      -g*(1-g)*(r-s)^2*((1+g)*r+(2-g)*s) := by
  sorry

theorem single_obstruction (g x y : ℝ) (hg : interior g) (hx : interior x)
    (hy : interior y) (hB : survive3 g x y = (survive2 g x y)^3) :
    offset4 g x y < 0 := by
  sorry

theorem single_not_edge (g x y z : ℝ) (hg : interior g) (hx : interior x)
    (hy : interior y) : ¬ Equivalent [.cycle g x y] [.edge z] := by
  sorry

theorem window_root : ∃ s ∈ window, mismatch s = 0 := by
  sorry

theorem window_image (s : ℝ) (hs : s ∈ window) :
    HalfFeasible (secondA s) (secondB s) := by
  sorry

theorem window_shift (s : ℝ) (hs : s ∈ window) :
    1/12000 < -(5877441/8000000)*secondShift s := by
  sorry

theorem fixed_coordinates :
    signature fixedCycle = ![19/20,3429/4000,5877441/8000000,1/12000] := by
  sorry

theorem second_coordinates (s : ℝ) (hs : s ∈ window) :
    ∃ x y, interior x ∧ interior y ∧ signature (.cycle (1/2) x y) =
      ![secondA s,secondB s,secondD s,secondShift s] := by
  sorry

theorem universal_mimic :
    ∃ x y z w, interior x ∧ interior y ∧ interior z ∧ interior w ∧
      Equivalent [fixedCycle,.edge z,.cycle (1/2) x y] [.edge w] := by
  sorry

theorem reference_det :
    (jacobian referencePoint).det = -240141/2199023255552 := by
  sorry

theorem regular_open : IsOpen regularSet := by
  sorry

theorem regular_dense : Dense regularSet := by
  sorry

theorem regular_image (p : Fin 4 → ℝ) (hp : p ∈ regularSet)
    (U : Set (Fin 4 → ℝ)) (hu : U ∈ 𝓝 p) : blockMap '' U ∈ 𝓝 (blockMap p) := by
  sorry

theorem local_absorption (p : Summary) (hp : active p) (hr : p ∈ regularSet)
    (U : Set Summary) (hu : U ∈ 𝓝 p) :
    ∀ᶠ r in 𝓝 (summary []), ∃ q, q ∈ U ∧ active q ∧ q ∈ regularSet ∧
      combine r (blockMap q) = blockMap p := by
  sorry

theorem regular_padding (p : Summary) (hp : active p) (hr : p ∈ regularSet)
    (U : Set Summary) (hu : U ∈ 𝓝 p) (n : ℕ) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), interior ε ∧ ∃ q, q ∈ U ∧ active q ∧ q ∈ regularSet ∧
      Equivalent (paddedBlocks n ε ++ block q) (block p) := by
  sorry

theorem generic_extra_cycles (p : Summary) (hp : active p) (hr : p ∈ regularSet)
    (before after : List Segment) (n : ℕ) :
    ∃ ps, admissible ps ∧ cycleCount ps = n+1 ∧
      Equivalent (before ++ ps ++ after) (before ++ block p ++ after) := by
  sorry

theorem calibrated_probes {k : ℕ} (m : ℕ) (q : Fin k → ℝ) (a b w : ℝ)
    (u : Fin k → ℝ) (ps qs : List Segment) (ha : 0 < a) (hb : 0 < b) (hw : 0 < w) :
    matchesProbes m q a b w u ps qs ↔ visible m q (summary ps) (summary qs) := by
  sorry

theorem distinct_outsiders {k : ℕ} (m : ℕ) (q : Fin k → ℝ)
    (a b w : ℝ) (u : Fin k → ℝ)
    (ha : 0 < a) (hb : 0 < b) (hw : 0 < w)
    (h : 4 ≤ m ∧ ∃ i j, q i ≠ q j) (ps qs : List Segment) :
    matchesProbes m q a b w u ps qs ↔ Equivalent ps qs := by
  sorry

theorem indistinguishable_blocks {k : ℕ} (m : ℕ) (q : Fin k → ℝ)
    (a b w : ℝ) (u : Fin k → ℝ)
    (ha : 0 < a) (hb : 0 < b) (hw : 0 < w)
    (h : ¬ (4 ≤ m ∧ ∃ i j, q i ≠ q j)) (p : Summary) (hp : active p)
    (hr : p ∈ regularSet) (U : Set Summary) (hu : U ∈ 𝓝 p) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ v ∈ U, active v ∧ v ∈ regularSet ∧
      matchesProbes m q a b w u (block p) (block v) ∧
      summary (block v) 2 = summary (block p) 2 + ε ∧
      ¬ Equivalent (block p) (block v) := by
  sorry

end TwoCycleChainsChallenge
