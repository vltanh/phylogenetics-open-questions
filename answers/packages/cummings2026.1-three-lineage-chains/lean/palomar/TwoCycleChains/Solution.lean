module

public import TwoCycleChains

@[expose] public section

namespace TwoCycleChainsChallenge
open TwoCycleChains
open scoped BigOperators Topology

theorem cycle_reduction (g x y : ℝ) :
    cycle3 g x y = kernel3 (survive2 g x y) (survive3 g x y) := by
  exact TwoCycleChains.cycle_reduction g x y

theorem cycle_nonnegative {g x y : ℝ} (hg : 0 ≤ g) (hg1 : g ≤ 1)
    (hx : 0 ≤ x) (hx1 : x ≤ 1) (hy : 0 ≤ y) (hy1 : y ≤ 1)
    (i j : Fin 7) : 0 ≤ cycle3 g x y i j := by
  exact TwoCycleChains.cycle_nonnegative hg hg1 hx hx1 hy hy1 i j

theorem cycle_row_sum (g x y : ℝ) (i : Fin 7) :
    (∑ j, cycle3 g x y i j) = 1 := by
  exact TwoCycleChains.cycle_row_sum g x y i

theorem survive2_strict {g x y : ℝ} (hg : 0 < g) (hg1 : g < 1)
    (hx : 0 < x) (hx1 : x < 1) (hy : 0 < y) (hy1 : y < 1) :
    0 < survive2 g x y ∧ survive2 g x y < 1 := by
  exact TwoCycleChains.survive2_strict hg hg1 hx hx1 hy hy1

theorem kernel_multiplication (a b c d : ℝ) :
    mulK (kernel3 a b) (kernel3 c d) = kernel3 (a*c) (b*d) := by
  exact TwoCycleChains.kernel_multiplication a b c d

theorem chain_formula (ps : List (ℝ × ℝ)) :
    chain3 ps = kernel3 (totalA ps) (totalB ps) := by
  exact TwoCycleChains.chain_formula ps

theorem chain_permutation {ps qs : List (ℝ × ℝ)} (h : ps.Perm qs) :
    chain3 ps = chain3 qs := by
  exact TwoCycleChains.chain_permutation h

theorem kernel_coordinates (a b c d : ℝ) :
    kernel3 a b = kernel3 c d ↔ a=c ∧ b=d := by
  exact TwoCycleChains.kernel_coordinates a b c d

theorem contextual_equivalence {m : ℕ} {ps qs : List (ℝ × ℝ)}
    (ha : totalA ps = totalA qs) (hb : totalB ps = totalB qs)
    (u : Fin 7 → ℝ) (v : Fin 7 → Fin m → ℝ) (o : Fin m) :
    contextual u (chain3 ps) v o = contextual u (chain3 qs) v o := by
  exact TwoCycleChains.contextual_equivalence ha hb u v o

theorem edge_equivalence (ps : List (ℝ × ℝ)) :
    chain3 ps = edge3 (totalA ps) ↔ totalB ps = (totalA ps)^3 := by
  exact TwoCycleChains.edge_equivalence ps

theorem mimic_bounds {r : ℝ} (hr : 0 < r) (hr1 : r < 1/2) :
    0 < mimicX r ∧ mimicX r < 1 ∧ 0 < mimicY r ∧ mimicY r < 1 ∧
      0 < mimicA r ∧ mimicA r < 1 := by
  exact TwoCycleChains.mimic_bounds hr hr1

theorem mimic_coordinates (r : ℝ) :
    survive2 (1/2) (mimicX r) (mimicY r) = mimicA r ∧
    survive3 (1/2) (mimicX r) (mimicY r) = (mimicA r)^3 := by
  exact TwoCycleChains.mimic_coordinates r

theorem mimic_cycle (r : ℝ) :
    cycle3 (1/2) (mimicX r) (mimicY r) = edge3 (mimicA r) := by
  exact TwoCycleChains.mimic_cycle r

theorem edge_like_chain (as : List ℝ) :
    chain3 (as.map (fun a => (a, a^3))) = edge3 as.prod := by
  exact TwoCycleChains.edge_like_chain as

theorem cancellation_bounds :
    0 < cancellationX ∧ cancellationX < 1 ∧
      0 < cancellationY ∧ cancellationY < 1 := by
  exact TwoCycleChains.cancellation_bounds

theorem cancellation_coordinates :
    survive2 (1/2) (1/2) (1/2) = 3/4 ∧
    survive3 (1/2) (1/2) (1/2) = 13/32 ∧
    survive2 (1/2) cancellationX cancellationY = 3/4 ∧
    survive3 (1/2) cancellationX cancellationY = 729/1664 := by
  exact TwoCycleChains.cancellation_coordinates

theorem cancellation_identity :
    mulK (cycle3 (1/2) (1/2) (1/2))
      (cycle3 (1/2) cancellationX cancellationY) = edge3 (9/16) ∧
    cycle3 (1/2) (1/2) (1/2) ≠ edge3 (3/4) ∧
    cycle3 (1/2) cancellationX cancellationY ≠ edge3 (3/4) := by
  exact TwoCycleChains.cancellation_identity

theorem cancellation_with_spacer (z : ℝ) :
    mulK (mulK (cycle3 (1/2) (1/2) (1/2)) (edge3 z))
      (cycle3 (1/2) cancellationX cancellationY) = edge3 (9*z/16) := by
  exact TwoCycleChains.cancellation_with_spacer z

theorem edge4_row_sum (x : ℝ) (i : Fin 6) : (∑ j, edge4 x i j) = 1 := by
  exact TwoCycleChains.edge4_row_sum x i

theorem cycle4_row_sum (g x y : ℝ) (i : Fin 6) :
    (∑ j, cycle4 g x y i j) = 1 := by
  exact TwoCycleChains.cycle4_row_sum g x y i

theorem root_middle_values (i : Fin 6) : rootMiddleRat i = middleWeightRat i := by
  exact TwoCycleChains.root_middle_values i

theorem root_middle_real (i : Fin 6) : (rootMiddleRat i : ℝ) = middleWeight i := by
  exact TwoCycleChains.root_middle_real i

theorem sharp_conditional_values :
    quintetScore orderCD = 59050101889/171798691840 ∧
    quintetScore orderDC = 165103306627/515396075520 := by
  exact TwoCycleChains.sharp_conditional_values

theorem sharp_conditional_gap :
    quintetScore orderCD - quintetScore orderDC = 4705859/201326592 := by
  exact TwoCycleChains.sharp_conditional_gap

theorem no_merge_below_value : noMergeBelow = 1/1024 := by
  exact TwoCycleChains.no_merge_below_value

theorem sharp_quintet_gap (common : ℝ) :
    fullScore common orderCD - fullScore common orderDC = 4705859/206158430208 := by
  exact TwoCycleChains.sharp_quintet_gap common

theorem sharp_quintet_distinction (common : ℝ) :
    fullScore common orderCD ≠ fullScore common orderDC := by
  exact TwoCycleChains.sharp_quintet_distinction common

theorem half_image_forward {x y : ℝ} (hx : 0<x) (hx1 : x<1)
    (hy : 0<y) (hy1 : y<1) :
    HalfFeasible (survive2 (1/2) x y) (survive3 (1/2) x y) := by
  exact TwoCycleChains.half_image_forward hx hx1 hy hy1

theorem half_image_inverse {a b : ℝ} (h : HalfFeasible a b) :
    0 < halfX a b ∧ halfX a b < 1 ∧ 0 < halfY a b ∧ halfY a b < 1 ∧
    survive2 (1/2) (halfX a b) (halfY a b) = a ∧
    survive3 (1/2) (halfX a b) (halfY a b) = b := by
  exact TwoCycleChains.half_image_inverse h

theorem half_image_iff (a b : ℝ) :
    HalfFeasible a b ↔ ∃ x y : ℝ, 0<x ∧ x<1 ∧ 0<y ∧ y<1 ∧
      survive2 (1/2) x y=a ∧ survive3 (1/2) x y=b := by
  exact TwoCycleChains.half_image_iff a b

theorem half_image_unique {x y u v : ℝ} (hxy : x+y ≠ 0)
    (ha : survive2 (1/2) x y = survive2 (1/2) u v)
    (hb : survive3 (1/2) x y = survive3 (1/2) u v) :
    (x=u ∧ y=v) ∨ (x=v ∧ y=u) := by
  exact TwoCycleChains.half_image_unique hxy ha hb

theorem single_cycle_compression (ps : List (ℝ × ℝ))
    (h : HalfFeasible (totalA ps) (totalB ps)) :
    chain3 ps = cycle3 (1/2) (halfX (totalA ps) (totalB ps))
      (halfY (totalA ps) (totalB ps)) := by
  exact TwoCycleChains.single_cycle_compression ps h

theorem two_kernel_coordinates (p : TwoCycleInput) :
    twoKernel p = kernel3 (twoA p) (twoB p) := by
  exact TwoCycleChains.two_kernel_coordinates p

theorem collision_region_open : IsOpen collisionRegion := by
  exact TwoCycleChains.collision_region_open

theorem count_witness_coordinates :
    twoA countWitness = 8019/10000 ∧
    twoB countWitness = 130688602011/250000000000 := by
  exact TwoCycleChains.count_witness_coordinates

theorem count_witness_interior : countWitness ∈ collisionRegion := by
  exact TwoCycleChains.count_witness_interior

theorem open_count_equivalence (p : TwoCycleInput) (h : p ∈ collisionRegion) :
    ∃ x y : ℝ, 0<x ∧ x<1 ∧ 0<y ∧ y<1 ∧
      twoKernel p = cycle3 (1/2) x y := by
  exact TwoCycleChains.open_count_equivalence p h

theorem many_kernel_coordinates {k : ℕ} (p : ManyInput k) :
    manyKernel p = kernel3 (manyA p) (manyB p) := by
  exact TwoCycleChains.many_kernel_coordinates p

theorem many_region_open (k : ℕ) : IsOpen (manyRegion k) := by
  exact TwoCycleChains.many_region_open k

theorem padded_many_zero (k : ℕ) :
    manyA (paddedMany k 0) = 28/31 ∧
    manyB (paddedMany k 0) = (28/31)^3 := by
  exact TwoCycleChains.padded_many_zero k

theorem padded_zero_interior (k : ℕ) :
    HalfInterior (manyA (paddedMany k 0)) (manyB (paddedMany k 0)) := by
  exact TwoCycleChains.padded_zero_interior k

theorem many_region_nonempty (k : ℕ) : (manyRegion k).Nonempty := by
  exact TwoCycleChains.many_region_nonempty k

theorem arbitrary_count_equivalence {k : ℕ} (p : ManyInput k)
    (h : p ∈ manyRegion k) :
    ∃ x y : ℝ, 0 < x ∧ x < 1 ∧ 0 < y ∧ y < 1 ∧
      manyKernel p = cycle3 (1/2) x y := by
  exact TwoCycleChains.arbitrary_count_equivalence p h

theorem edge_response (x q : ℝ) :
    act (edge4 x) (profile q) = profile (x^6*q) := by
  exact TwoCycleChains.edge_response x q

theorem cycle_response (g x y q : ℝ) :
    act (cycle4 g x y) (profile q) = profile (offset4 g x y + survive4 g x y*q) := by
  exact TwoCycleChains.cycle_response g x y q

theorem chain_response (ps : List Segment) (q : ℝ) :
    act (product4 ps) (profile q) = profile (read4 (summary ps) q) := by
  exact TwoCycleChains.chain_response ps q

theorem chain_triple (ps : List Segment) :
    product3 ps = kernel3 (summary ps 0) (summary ps 1) := by
  exact TwoCycleChains.chain_triple ps

theorem summary_append (ps qs : List Segment) :
    summary (ps ++ qs) = combine (summary ps) (summary qs) := by
  exact TwoCycleChains.summary_append ps qs

theorem summary_iff (ps qs : List Segment) :
    Equivalent ps qs ↔ summary ps = summary qs := by
  exact TwoCycleChains.summary_iff ps qs

theorem graft3_eq (ps : List Segment) :
    graft3 ps = (summary ps 0/48,107 * summary ps 1/327680) := by
  exact TwoCycleChains.graft3_eq ps

theorem graft4_eq (ps : List Segment) (z : ℝ) :
    graft4 ps z = 19/96 + (summary ps 3 - (2/15)*summary ps 2*z^6)/1024 := by
  exact TwoCycleChains.graft4_eq ps z

theorem tests_iff (ps qs : List Segment) :
    tests ps = tests qs ↔ Equivalent ps qs := by
  exact TwoCycleChains.tests_iff ps qs

theorem separated_swap (before after : List Segment) (p q : Segment) (z u : ℝ) :
    read4 (summary (before ++ [p,.edge z,q] ++ after)) u -
    read4 (summary (before ++ [q,.edge z,p] ++ after)) u =
      summary before 2 *
        ((1-signature q 2*z^6)*signature p 3 - (1-signature p 2*z^6)*signature q 3) := by
  exact TwoCycleChains.separated_swap before after p q z u

theorem replace_by_edge (ps : List Segment) (z : ℝ) :
    Equivalent ps [.edge z] ↔
      summary ps 0 = z ∧ summary ps 1 = z^3 ∧ summary ps 2 = z^6 ∧ summary ps 3 = 0 := by
  exact TwoCycleChains.replace_by_edge ps z

theorem cycle_identity (g x y : ℝ) :
    let r := g*(1-x)
    let s := (1-g)*(1-y)
    survive3 g x y - (survive2 g x y)^3 + 3/2*offset4 g x y =
      -g*(1-g)*(r-s)^2*((1+g)*r+(2-g)*s) := by
  exact TwoCycleChains.cycle_identity g x y

theorem single_obstruction (g x y : ℝ) (hg : interior g) (hx : interior x)
    (hy : interior y) (hB : survive3 g x y = (survive2 g x y)^3) :
    offset4 g x y < 0 := by
  exact TwoCycleChains.single_obstruction g x y hg hx hy hB

theorem single_not_edge (g x y z : ℝ) (hg : interior g) (hx : interior x)
    (hy : interior y) : ¬ Equivalent [.cycle g x y] [.edge z] := by
  exact TwoCycleChains.single_not_edge g x y z hg hx hy

theorem window_root : ∃ s ∈ window, mismatch s = 0 := by
  exact TwoCycleChains.window_root

theorem window_image (s : ℝ) (hs : s ∈ window) :
    HalfFeasible (secondA s) (secondB s) := by
  exact TwoCycleChains.window_image s hs

theorem window_shift (s : ℝ) (hs : s ∈ window) :
    1/12000 < -(5877441/8000000)*secondShift s := by
  exact TwoCycleChains.window_shift s hs

theorem fixed_coordinates :
    signature fixedCycle = ![19/20,3429/4000,5877441/8000000,1/12000] := by
  exact TwoCycleChains.fixed_coordinates

theorem second_coordinates (s : ℝ) (hs : s ∈ window) :
    ∃ x y, interior x ∧ interior y ∧ signature (.cycle (1/2) x y) =
      ![secondA s,secondB s,secondD s,secondShift s] := by
  exact TwoCycleChains.second_coordinates s hs

theorem universal_mimic :
    ∃ x y z w, interior x ∧ interior y ∧ interior z ∧ interior w ∧
      Equivalent [fixedCycle,.edge z,.cycle (1/2) x y] [.edge w] := by
  exact TwoCycleChains.universal_mimic

theorem reference_det :
    (jacobian referencePoint).det = -240141/2199023255552 := by
  exact TwoCycleChains.reference_det

theorem regular_open : IsOpen regularSet := by
  exact TwoCycleChains.regular_open

theorem regular_dense : Dense regularSet := by
  exact TwoCycleChains.regular_dense

theorem regular_image (p : Fin 4 → ℝ) (hp : p ∈ regularSet)
    (U : Set (Fin 4 → ℝ)) (hu : U ∈ 𝓝 p) : blockMap '' U ∈ 𝓝 (blockMap p) := by
  exact TwoCycleChains.regular_image p hp U hu

theorem local_absorption (p : Summary) (hp : active p) (hr : p ∈ regularSet)
    (U : Set Summary) (hu : U ∈ 𝓝 p) :
    ∀ᶠ r in 𝓝 (summary []), ∃ q, q ∈ U ∧ active q ∧ q ∈ regularSet ∧
      combine r (blockMap q) = blockMap p := by
  exact TwoCycleChains.local_absorption p hp hr U hu

theorem regular_padding (p : Summary) (hp : active p) (hr : p ∈ regularSet)
    (U : Set Summary) (hu : U ∈ 𝓝 p) (n : ℕ) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), interior ε ∧ ∃ q, q ∈ U ∧ active q ∧ q ∈ regularSet ∧
      Equivalent (paddedBlocks n ε ++ block q) (block p) := by
  exact TwoCycleChains.regular_padding p hp hr U hu n

theorem generic_extra_cycles (p : Summary) (hp : active p) (hr : p ∈ regularSet)
    (before after : List Segment) (n : ℕ) :
    ∃ ps, admissible ps ∧ cycleCount ps = n+1 ∧
      Equivalent (before ++ ps ++ after) (before ++ block p ++ after) := by
  exact TwoCycleChains.generic_extra_cycles p hp hr before after n

theorem calibrated_probes {k : ℕ} (m : ℕ) (q : Fin k → ℝ) (a b w : ℝ)
    (u : Fin k → ℝ) (ps qs : List Segment) (ha : 0 < a) (hb : 0 < b) (hw : 0 < w) :
    matchesProbes m q a b w u ps qs ↔ visible m q (summary ps) (summary qs) := by
  exact TwoCycleChains.calibrated_probes m q a b w u ps qs ha hb hw

theorem distinct_outsiders {k : ℕ} (m : ℕ) (q : Fin k → ℝ)
    (a b w : ℝ) (u : Fin k → ℝ)
    (ha : 0 < a) (hb : 0 < b) (hw : 0 < w)
    (h : 4 ≤ m ∧ ∃ i j, q i ≠ q j) (ps qs : List Segment) :
    matchesProbes m q a b w u ps qs ↔ Equivalent ps qs := by
  exact TwoCycleChains.distinct_outsiders m q a b w u ha hb hw h ps qs

theorem indistinguishable_blocks {k : ℕ} (m : ℕ) (q : Fin k → ℝ)
    (a b w : ℝ) (u : Fin k → ℝ)
    (ha : 0 < a) (hb : 0 < b) (hw : 0 < w)
    (h : ¬ (4 ≤ m ∧ ∃ i j, q i ≠ q j)) (p : Summary) (hp : active p)
    (hr : p ∈ regularSet) (U : Set Summary) (hu : U ∈ 𝓝 p) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ v ∈ U, active v ∧ v ∈ regularSet ∧
      matchesProbes m q a b w u (block p) (block v) ∧
      summary (block v) 2 = summary (block p) 2 + ε ∧
      ¬ Equivalent (block p) (block v) := by
  exact TwoCycleChains.indistinguishable_blocks m q a b w u ha hb hw h p hp hr U hu

end TwoCycleChainsChallenge
