module
public import FastFlank.Stationarity
import all FastFlank.LengthLaws

/-! Total variation bounds for the stationary finite-time flank kernels. -/
public noncomputable section
namespace FastFlank
open Filter
open scoped BigOperators Classical Topology

private def IsProbability {X : Type} (p : Law X) : Prop :=
  (∀ x, 0 ≤ p x) ∧ HasSum p 1

private theorem probability_le_one {X : Type} {p : Law X} (hp : IsProbability p) (x : X) :
    p x ≤ 1 := by
  rw [← hp.2.tsum_eq]
  exact hp.2.summable.le_tsum x (fun y _ => hp.1 y)

private theorem tv_hasSum {X : Type} (p q : Law X) (hp : IsProbability p) (hq : IsProbability q) :
    HasSum (fun x => |p x-q x| / 2) (tv p q) := by
  have absolute := (hp.2.summable.sub hq.2.summable).abs
  have h := absolute.hasSum.mul_right ((2:ℝ)⁻¹)
  simpa only [tv, div_eq_mul_inv] using h

private theorem tv_range {X : Type} (p q : Law X) (hp : IsProbability p) (hq : IsProbability q) :
    tv p q ∈ Set.Icc (0:ℝ) 1 := by
  have lower : 0 ≤ tv p q := div_nonneg (tsum_nonneg (fun x => abs_nonneg (p x-q x))) (by norm_num : (0:ℝ) ≤ 2)
  have compare := (((hp.2.summable.sub hq.2.summable).abs).tsum_mono
    (hp.2.summable.add hq.2.summable) (fun x => by
      simpa only [abs_of_nonneg (hp.1 x),abs_of_nonneg (hq.1 x)] using abs_sub (p x) (q x)))
  change (∑' x, |p x-q x|) ≤ ∑' x, (p x + q x) at compare
  rw [(hp.2.add hq.2).tsum_eq] at compare
  rw [show (1:ℝ)+1 = 2 by norm_num] at compare
  exact ⟨lower, (div_le_one (by norm_num : (0:ℝ) < 2)).mpr compare⟩

private theorem tv_triangle {X : Type} (p q r : Law X)
    (hp : IsProbability p) (hq : IsProbability q) (hr : IsProbability r) :
    tv p r ≤ tv p q + tv q r := by
  have lhs := tv_hasSum p r hp hr
  have rhs := (tv_hasSum p q hp hq).add (tv_hasSum q r hq hr)
  rw [← lhs.tsum_eq, ← rhs.tsum_eq]
  apply lhs.summable.tsum_mono rhs.summable
  intro x
  have t := abs_sub_le (p x) (q x) (r x)
  linarith

private def productLaw {X Y : Type} (p : Law X) (q : Law Y) : Law (X × Y) := fun a => p a.1*q a.2

private theorem product_isProbability {X Y : Type} (p : Law X) (q : Law Y)
    (hp : IsProbability p) (hq : IsProbability q) : IsProbability (productLaw p q) := by
  refine ⟨fun w => mul_nonneg (hp.1 w.1) (hq.1 w.2), ?_⟩
  have h := nonneg_product_hasSum p q hp.1 hq.1 1 1 hp.2 hq.2
  change HasSum (fun w : X × Y => p w.1*q w.2) 1
  simpa using h

private theorem tv_productLeft {X Y : Type} (p q : Law X) (r : Law Y)
    (hp : IsProbability p) (hq : IsProbability q) (hr : IsProbability r) :
    tv (productLaw p r) (productLaw q r) = tv p q := by
  have h := nonneg_product_hasSum (fun x => |p x-q x| / 2) r
    (fun x => div_nonneg (abs_nonneg _) (by norm_num)) hr.1 _ _ (tv_hasSum p q hp hq) hr.2
  have relation (z : X × Y) :
      |productLaw p r z - productLaw q r z| / 2 = (|p z.1-q z.1| / 2)*r z.2 := by
    unfold productLaw
    rw [← sub_mul,abs_mul,abs_of_nonneg (hr.1 z.2)]
    ring
  rw [← (tv_hasSum _ _ (product_isProbability p r hp hr) (product_isProbability q r hq hr)).tsum_eq]
  simp_rw [relation]
  rw [h.tsum_eq,mul_one]

private theorem tv_productRight {X Y : Type} (p : Law X) (q r : Law Y)
    (hp : IsProbability p) (hq : IsProbability q) (hr : IsProbability r) :
    tv (productLaw p q) (productLaw p r) = tv q r := by
  have h := nonneg_product_hasSum p (fun y => |q y-r y| / 2)
    hp.1 (fun _ => div_nonneg (abs_nonneg _) (by norm_num)) _ _ hp.2 (tv_hasSum q r hq hr)
  have relation (z : X × Y) :
      |productLaw p q z - productLaw p r z| / 2 = p z.1 * (|q z.2-r z.2| / 2) := by
    unfold productLaw
    rw [← mul_sub,abs_mul,abs_of_nonneg (hp.1 z.1)]
    ring
  rw [← (tv_hasSum _ _ (product_isProbability p q hp hq) (product_isProbability p r hp hr)).tsum_eq]
  simp_rw [relation]
  rw [h.tsum_eq,one_mul]

private theorem tv_product {X Y : Type} (p q : Law X) (r s : Law Y)
    (hp : IsProbability p) (hq : IsProbability q) (hr : IsProbability r) (hs : IsProbability s) :
    tv (productLaw p r) (productLaw q s) ≤ tv p q + tv r s := by
  have bound := tv_triangle (productLaw p r) (productLaw q r) (productLaw q s)
    (product_isProbability p r hp hr) (product_isProbability q r hq hr)
    (product_isProbability q s hq hs)
  rwa [tv_productLeft p q r hp hq hr, tv_productRight q r s hq hr hs] at bound

private def mixture {X Y : Type} (prior : Law X) (kernels : X → Law Y) : Law Y :=
  fun y => ∑' x, prior x*kernels x y

private theorem mixture_isProbability {X Y : Type} (prior : Law X) (kernels : X → Law Y)
    (hp : IsProbability prior) (hk : ∀ x, IsProbability (kernels x)) :
    IsProbability (mixture prior kernels) := by
  refine ⟨fun y => tsum_nonneg (fun x => mul_nonneg (hp.1 x) ((hk x).1 y)), ?_⟩
  have total := nonnegative_mix_hasSum prior kernels (fun _ => 1) hp.1 (fun x => (hk x).1)
    (fun _ => ⟨zero_le_one, le_rfl⟩) hp.2.summable (fun x => (hk x).2)
  change HasSum (fun y => mixture prior kernels y) 1
  simpa [mixture, hp.2.tsum_eq] using total

private theorem bounded_weight_summable {X : Type} (w : Law X) (f : X → ℝ)
    (hw : IsProbability w) (hf : ∀ x, f x ∈ Set.Icc (0:ℝ) 1) :
    Summable (fun x => w x * f x) :=
  Summable.of_nonneg_of_le (fun x => mul_nonneg (hw.1 x) (hf x).1)
    (fun x => mul_le_of_le_one_right (hw.1 x) (hf x).2) hw.2.summable

private theorem tv_mixture {X Y : Type} (prior : Law X) (kernels : X → Law Y) (q : Law Y)
    (hp : IsProbability prior) (hk : ∀ x, IsProbability (kernels x)) (hq : IsProbability q) :
    tv (mixture prior kernels) q ≤ ∑' x, prior x * tv (kernels x) q := by
  let D (x : X) (y : Y) := |kernels x y - q y| / 2
  have rows (x : X) : HasSum (D x) (tv (kernels x) q) := tv_hasSum (kernels x) q (hk x) hq
  have fiber := nonnegative_mix_hasSum prior D (fun x => tv (kernels x) q) hp.1
    (fun x y => div_nonneg (abs_nonneg _) (by norm_num))
    (fun x => tv_range (kernels x) q (hk x) hq) hp.2.summable rows
  have output := tv_hasSum (mixture prior kernels) q (mixture_isProbability prior kernels hp hk) hq
  rw [← output.tsum_eq, ← fiber.tsum_eq]
  apply output.summable.tsum_mono fiber.summable
  intro y
  let a (x : X) := prior x * kernels x y
  let b (x : X) := prior x * q y
  have sa : Summable a := bounded_weight_summable prior _ hp
    (fun x => ⟨(hk x).1 y,probability_le_one (hk x) y⟩)
  have sb : Summable b := hp.2.summable.mul_right _
  have bTotal : (∑' x, b x) = q y := by simp [b,tsum_mul_right,hp.2.tsum_eq]
  have repr : mixture prior kernels y - q y = ∑' x, (a x - b x) := by
    rw [sa.tsum_sub sb, bTotal]
    rfl
  have pointwise (x : X) : |a x-b x| / 2 = prior x * D x y := by
    unfold a b D
    rw [← mul_sub, abs_mul, abs_of_nonneg (hp.1 x)]
    ring
  have absSum := (sa.sub sb).abs
  have comparison : |∑' x, (a x-b x)| ≤ ∑' x, |a x-b x| := by
    rw [abs_le]
    constructor
    · rw [← tsum_neg]
      exact absSum.neg.tsum_mono (sa.sub sb) (fun _ => neg_abs_le _)
    · exact (sa.sub sb).tsum_mono absSum (fun _ => le_abs_self _)
  have weighted : (∑' x, |a x-b x|) / 2 = ∑' x, prior x * D x y := by
    rw [show (∑' x, |a x-b x|) / 2 = ∑' x, |a x-b x| / 2 by
      simp only [div_eq_mul_inv, tsum_mul_right]]
    exact tsum_congr pointwise
  change |mixture prior kernels y - q y| / 2 ≤ ∑' x, prior x * D x y
  rw [repr, ← weighted]
  exact div_le_div_of_nonneg_right comparison (by norm_num)

private theorem tv_common_component {X : Type} (p q h : Law X)
    (hp : IsProbability p) (hq : IsProbability q) (hh : IsProbability h)
    (v : ℝ) (a : ∀ x, v*h x ≤ p x) (b : ∀ x, v*h x ≤ q x) :
    tv p q ≤ 1-v := by
  have sum1 := tv_hasSum p q hp hq
  have sum2 := ((hp.2.add hq.2).sub (hh.2.mul_left (2*v))).mul_right ((2:ℝ)⁻¹)
  have normalized : (1 + 1 - (2*v)*1) * (2:ℝ)⁻¹ = 1-v := by ring
  rw [normalized] at sum2
  rw [← sum1.tsum_eq, ← sum2.tsum_eq]
  apply sum1.summable.tsum_mono sum2.summable
  intro x
  have pointwise : |p x-q x| ≤ p x+q x-2*v*h x := by
    apply abs_le.mpr
    constructor <;> linarith [a x,b x]
  change |p x-q x| / 2 ≤ (p x+q x-2*v*h x)*(2:ℝ)⁻¹
  linarith

private theorem edge_probability {A : Type} [Fintype A] [DecidableEq A]
    (p : Parameters A) (hp : p.Valid) (s : ℝ) (hs : 0 ≤ s) (x : Word A) :
    IsProbability (edge p s x) := ⟨edge_nonneg p hp s hs x, edge_hasSum p hp s hs x⟩

private theorem stationary_probability {A : Type} [Fintype A] (p : Parameters A) (hp : p.Valid) :
    IsProbability (stationary p) := ⟨stationary_nonneg p hp,stationary_word_hasSum p hp⟩

private theorem immortal_probability {A : Type} [Fintype A] (p : Parameters A)
    (hp : p.Valid) (s : ℝ) (hs : 0 ≤ s) : IsProbability (immortalBlock p s) := by
  refine ⟨immortalBlock_nonneg p hp s hs, ?_⟩
  have h : HasSum (fun w : Word A => immortalBlock p s w * (1:ℝ)^w.length) (immortalPGF p s 1) :=
    immortal_word_pgf p hp s 1 hs (by norm_num)
  simpa [(pgf_ones p hp s hs).1] using h

private theorem mortal_no_descendants {A : Type} [Fintype A] [DecidableEq A]
    (p : Parameters A) (s : ℝ) (x : Word A) :
    mortalConvolution p s x [] = (emptyBlock p s)^x.length := by
  induction x with
  | nil => simp [mortalConvolution]
  | cons a xs ih =>
    simp [mortalConvolution, mortalBlock, ih,pow_succ']

private theorem edge_dominates_immortal {A : Type} [Fintype A] [DecidableEq A]
    (p : Parameters A) (hp : p.Valid) (s : ℝ) (hs : 0 ≤ s) (x y : Word A) :
    (emptyBlock p s)^x.length * immortalBlock p s y ≤ edge p s x y := by
  unfold edge
  have h := Finset.single_le_sum
    (f := fun j => immortalBlock p s (y.take j) * mortalConvolution p s x (y.drop j))
    (fun j _ => mul_nonneg (immortalBlock_nonneg p hp s hs _)
      (mortalConvolution_nonneg p hp s hs _ _))
    (Finset.mem_range.mpr (Nat.lt_succ_self y.length))
  simpa [mortal_no_descendants, mul_comm] using h

private theorem stationary_dominates_immortal {A : Type} [Fintype A] [DecidableEq A]
    (p : Parameters A) (hp : p.Valid) (s : ℝ) (hs : 0 ≤ s) (y : Word A) :
    (1-rho p*decay p s) * immortalBlock p s y ≤ stationary p y := by
  let d := emptyBlock p s
  have dUnit : d ∈ Set.Icc (0:ℝ) 1 := emptyBlock_range p hp s hs
  have left := (stationary_word_pgf p hp d dUnit).mul_right (immortalBlock p s y)
  have right : Summable (fun x => stationary p x * edge p s x y) :=
    bounded_weight_summable (stationary p) _ (stationary_probability p hp)
      (fun x => ⟨edge_nonneg p hp s hs x y, probability_le_one (edge_probability p hp s hs x) y⟩)
  have comparison := left.summable.tsum_mono right (fun x => by
    have h := mul_le_mul_of_nonneg_left (edge_dominates_immortal p hp s hs x y) (stationary_nonneg p hp x)
    simpa only [mul_assoc] using h)
  rw [left.tsum_eq, edge_stationary_word p hp s hs y] at comparison
  change stationaryPGF p (emptyBlock p s)*immortalBlock p s y ≤ stationary p y at comparison
  rwa [stationary_empty_probability p hp s hs] at comparison

private theorem edge_tv_to_stationary {A : Type} [Fintype A] [DecidableEq A]
    (p : Parameters A) (hp : p.Valid) (s : ℝ) (hs : 0 ≤ s) (x : Word A) :
    tv (edge p s x) (stationary p) ≤ 1-(emptyBlock p s)^x.length*(1-rho p*decay p s) := by
  let d := (emptyBlock p s)^x.length
  let z := 1-rho p*decay p s
  have dU : d ∈ Set.Icc (0:ℝ) 1 := unit_pow (emptyBlock_range p hp s hs) _
  have zU : z ∈ Set.Icc (0:ℝ) 1 := by
    refine ⟨(mortality_denominator_pos p hp s hs).le, ?_⟩
    exact sub_le_self _ (mul_nonneg (rho_range p hp).1.le (decay_range p hp s hs).1.le)
  apply tv_common_component (edge p s x) (stationary p) (immortalBlock p s)
    (edge_probability p hp s hs x) (stationary_probability p hp) (immortal_probability p hp s hs) (d*z)
  · intro y
    exact (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right dU.1 zU.2)
      (immortalBlock_nonneg p hp s hs y)).trans (edge_dominates_immortal p hp s hs x y)
  · intro y
    exact (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left zU.1 dU.2)
      (immortalBlock_nonneg p hp s hs y)).trans (stationary_dominates_immortal p hp s hs y)

private theorem mean_edge_tv_bound {A : Type} [Fintype A] [DecidableEq A]
    (p : Parameters A) (hp : p.Valid) (s : ℝ) (hs : 0 ≤ s) :
    (∑' x, stationary p x * tv (edge p s x) (stationary p)) ≤
      1-(1-rho p*decay p s)^2 := by
  let S := stationary p
  let z := 1-rho p*decay p s
  let d := emptyBlock p s
  have dU : d ∈ Set.Icc (0:ℝ) 1 := emptyBlock_range p hp s hs
  have lhs := bounded_weight_summable S _ (stationary_probability p hp)
    (fun x => tv_range _ _ (edge_probability p hp s hs x) (stationary_probability p hp))
  have clean := (stationary_word_pgf p hp d dU).mul_right z
  have cleanSum : HasSum (fun x : Word A => S x*(d^x.length*z)) (z*z) := by
    change HasSum (fun x : Word A => stationary p x*d^x.length*z)
      (stationaryPGF p (emptyBlock p s) * z) at clean
    rw [stationary_empty_probability p hp s hs] at clean
    simpa only [mul_assoc] using clean
  have boundSum := (stationary_word_hasSum p hp).sub cleanSum
  have bound := lhs.tsum_mono boundSum.summable (fun x => by
    have edgeBound := mul_le_mul_of_nonneg_left (edge_tv_to_stationary p hp s hs x) (stationary_nonneg p hp x)
    change S x * tv (edge p s x) (stationary p) ≤ S x - S x*(d^x.length*z)
    rw [← mul_one_sub]
    exact edgeBound)
  rw [boundSum.tsum_eq, ← pow_two] at bound
  exact bound

private theorem stationary_edge_average {A : Type} [Fintype A] [DecidableEq A]
    (p : Parameters A) (hp : p.Valid) (s : ℝ) (hs : 0 ≤ s)
    (f : Word A → ℝ) (bounds : ∀ x, f x ∈ Set.Icc (0:ℝ) 1) :
    (∑' x, stationary p x * (∑' y, edge p s x y * f y)) =
      ∑' y, stationary p y * f y := by
  let g (x : Word A) := ∑' y, edge p s x y * f y
  have rows (x : Word A) : Summable (fun y => edge p s x y * f y) :=
    bounded_weight_summable _ _ (edge_probability p hp s hs x) bounds
  have rowUnit (x : Word A) : g x ∈ Set.Icc (0:ℝ) 1 := by
    refine ⟨tsum_nonneg (fun y => mul_nonneg (edge_nonneg p hp s hs x y) (bounds y).1), ?_⟩
    rw [← (edge_hasSum p hp s hs x).tsum_eq]
    exact (rows x).tsum_mono (edge_hasSum p hp s hs x).summable
      (fun y => mul_le_of_le_one_right (edge_nonneg p hp s hs x y) (bounds y).2)
  have change_order := nonnegative_mix_hasSum (stationary p) (fun x y => edge p s x y * f y)
    g (stationary_nonneg p hp) (fun x y => mul_nonneg (edge_nonneg p hp s hs x y) (bounds y).1)
    rowUnit (stationary_word_hasSum p hp).summable (fun x => (rows x).hasSum)
  rw [← change_order.tsum_eq]
  apply tsum_congr
  intro y
  simp_rw [← mul_assoc, tsum_mul_right, edge_stationary_word p hp s hs]

private def observationLaw {A : Type} [Fintype A] [DecidableEq A] {k : ℕ}
    (p : Parameters A) (clock : ℝ) (t : Tree k) (x : Word A) : Law (TreeObservations A t) :=
  fun o => observationWeight p clock false t o x

private def independentObservation {A : Type} {k : ℕ} (p : Parameters A) :
    (t : Tree k) → Law (TreeObservations A t)
  | .leaf _ => stationary p
  | .branch _ l _ r => productLaw (independentObservation p l) (independentObservation p r)

private def afterEdge {A : Type} [Fintype A] [DecidableEq A] {k : ℕ}
    (p : Parameters A) (clock entry : ℝ) (t : Tree k) (x : Word A) : Law (TreeObservations A t) :=
  mixture (edge p (clock*entry) x) (observationLaw p clock t)

private theorem observationPower_ones {A : Type} {k : ℕ} (t : Tree k) (x : TreeObservations A t) :
    observationPower (fun _ => 1) t x = 1 := by
  induction t with
  | leaf i => simp [observationPower]
  | branch sl l sr r ihl ihr => simp [observationPower, ihl, ihr]

private theorem observation_probability {A : Type} [Fintype A] [DecidableEq A] {k : ℕ}
    (p : Parameters A) (hp : p.Valid) (clock : ℝ) (hc : 0 ≤ clock)
    (t : Tree k) (ht : t.positiveTimes) (x : Word A) :
    IsProbability (observationLaw p clock t x) := by
  refine ⟨fun o => observationWeight_nonneg p hp clock hc false t ht o x, ?_⟩
  have h := treeObservation_pgf p hp clock hc false (fun _ => 1) (fun _ => by norm_num) t ht x
  have neutral := treeMoment_neutral p hp clock hc (fun _ => 1) t ht (fun _ _ => rfl)
  change HasSum (fun o : TreeObservations A t => observationLaw p clock t x o) 1
  simpa [observationPower_ones, neutral, observationLaw] using h

private theorem independentObservation_probability {A : Type} [Fintype A] {k : ℕ}
    (p : Parameters A) (hp : p.Valid) (t : Tree k) :
    IsProbability (independentObservation p t) := by
  induction t with
  | leaf i => exact stationary_probability p hp
  | branch sl l sr r ihl ihr => exact product_isProbability _ _ ihl ihr

private theorem afterEdge_probability {A : Type} [Fintype A] [DecidableEq A] {k : ℕ}
    (p : Parameters A) (hp : p.Valid) (clock entry : ℝ) (hc : 0 ≤ clock) (he : 0 ≤ entry)
    (t : Tree k) (ht : t.positiveTimes) (x : Word A) :
    IsProbability (afterEdge p clock entry t x) :=
  mixture_isProbability _ _ (edge_probability p hp _ (mul_nonneg hc he) x) (fun y =>
    observation_probability p hp clock hc t ht y)

private theorem afterEdge_leaf {A : Type} [Fintype A] [DecidableEq A] {k : ℕ}
    (p : Parameters A) (clock entry : ℝ) (i : Fin k) (x : Word A) :
    afterEdge p clock entry (.leaf i) x = edge p (clock*entry) x := by
  funext y
  change Word A at y
  unfold afterEdge mixture observationLaw
  simp only [observationWeight]
  rw [tsum_eq_single y]
  · simp
  · intro z hz
    simp [hz]

private theorem observationLaw_branch {A : Type} [Fintype A] [DecidableEq A] {k : ℕ}
    (p : Parameters A) (clock sl sr : ℝ) (l r : Tree k) (x : Word A) :
    (observationLaw p clock (.branch sl l sr r) x :
        Law (TreeObservations A l × TreeObservations A r)) =
      productLaw (afterEdge p clock sl l x) (afterEdge p clock sr r x) := by
  funext o
  have eq (sub : Tree k) (s : ℝ) (y : Word A) :
      branchWeight p false sub s x y = edge p s x y := by cases sub <;> rfl
  simp [observationLaw, observationWeight, afterEdge, mixture, productLaw, eq]

private theorem expected_unit {X : Type} (p : Law X) (hp : IsProbability p) (f : X → ℝ)
    (hf : ∀ x, f x ∈ Set.Icc (0:ℝ) 1) :
    (∑' x, p x*f x) ∈ Set.Icc (0:ℝ) 1 := by
  refine ⟨tsum_nonneg (fun x => mul_nonneg (hp.1 x) (hf x).1), ?_⟩
  rw [← hp.2.tsum_eq]
  exact (bounded_weight_summable p f hp hf).tsum_mono hp.2.summable
    (fun x => mul_le_of_le_one_right (hp.1 x) (hf x).2)

private theorem branchMean_tv_sum {A : Type} [Fintype A] [DecidableEq A] {k : ℕ}
    (p : Parameters A) (hp : p.Valid) (clock sl sr : ℝ) (hc : 0 ≤ clock)
    (slP : 0 ≤ sl) (srP : 0 ≤ sr) (l r : Tree k)
    (lh : l.positiveTimes) (rh : r.positiveTimes) :
    let t := Tree.branch sl l sr r
    (∑' x, stationary p x * tv (observationLaw p clock t x) (independentObservation p t)) ≤
      (∑' x, stationary p x * tv (afterEdge p clock sl l x) (independentObservation p l)) +
      (∑' x, stationary p x * tv (afterEdge p clock sr r x) (independentObservation p r)) := by
  let t := Tree.branch sl l sr r
  let Ql := independentObservation p l
  let Qr := independentObservation p r
  let fl (x : Word A) := tv (afterEdge p clock sl l x) Ql
  let fr (x : Word A) := tv (afterEdge p clock sr r x) Qr
  let f (x : Word A) := tv (observationLaw p clock t x) (independentObservation p t)
  change (∑' x, stationary p x * f x) ≤ (∑' x, stationary p x * fl x) + (∑' x, stationary p x * fr x)
  have slUnit (x : Word A) : fl x ∈ Set.Icc (0:ℝ) 1 := tv_range _ _
    (afterEdge_probability p hp clock sl hc slP l lh x) (independentObservation_probability p hp l)
  have srUnit (x : Word A) : fr x ∈ Set.Icc (0:ℝ) 1 := tv_range _ _
    (afterEdge_probability p hp clock sr hc srP r rh x) (independentObservation_probability p hp r)
  have fs (x : Word A) : f x ∈ Set.Icc (0:ℝ) 1 := by
    unfold f t
    rw [observationLaw_branch]
    exact tv_range _ _
      (product_isProbability _ _ (afterEdge_probability p hp clock sl hc slP l lh x)
        (afterEdge_probability p hp clock sr hc srP r rh x))
      (independentObservation_probability p hp (Tree.branch sl l sr r))
  have Pl := stationary_probability p hp
  have ls := bounded_weight_summable (stationary p) fl Pl slUnit
  have rs := bounded_weight_summable (stationary p) fr Pl srUnit
  rw [← ls.tsum_add rs]
  apply (bounded_weight_summable (stationary p) f Pl fs).tsum_mono (ls.add rs)
  intro x
  change stationary p x*f x ≤ stationary p x*fl x+stationary p x*fr x
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (stationary_nonneg p hp x)
  unfold f fl fr t
  rw [observationLaw_branch]
  exact tv_product _ _ _ _
    (afterEdge_probability p hp clock sl hc slP l lh x) (independentObservation_probability p hp l)
    (afterEdge_probability p hp clock sr hc srP r rh x) (independentObservation_probability p hp r)

private def terminalBudget {A : Type} {k : ℕ} (p : Parameters A)
    (clock entry : ℝ) (t : Tree k) (i : Fin k) :=
  1-(1-rho p*decay p (clock*seededPendant t entry i))^2

private theorem sum_terminal_join {A : Type} {k : ℕ} (p : Parameters A) (clock sl sr e : ℝ)
    (l r : Tree k) (unique : (l.labels++r.labels).Nodup) :
    (∑ i ∈ l.labels.toFinset, terminalBudget p clock sl l i) +
      (∑ i ∈ r.labels.toFinset, terminalBudget p clock sr r i) =
      ∑ i ∈ (Tree.branch sl l sr r).labels.toFinset, terminalBudget p clock e (.branch sl l sr r) i := by
  obtain ⟨_,_,different⟩ := List.nodup_append.mp unique
  have disj : Disjoint l.labels.toFinset r.labels.toFinset :=
    Finset.disjoint_left.mpr fun i il ir =>
      different i (List.mem_toFinset.mp il) i (List.mem_toFinset.mp ir) rfl
  rw [Tree.labels,List.toFinset_append,Finset.sum_union disj]
  congr 1
  · apply Finset.sum_congr rfl
    intro i il
    unfold terminalBudget
    simp only [seededPendant]
    rw [pendant_from_left sl sr l r i (List.mem_toFinset.mp il)]
    rfl
  · apply Finset.sum_congr rfl
    intro i ir
    have ri := List.mem_toFinset.mp ir
    have notL : i ∉ l.labels := fun h => different i h i ri rfl
    unfold terminalBudget
    simp only [seededPendant]
    rw [pendant_from_right sl sr l r i notL ri]
    rfl

set_option backward.isDefEq.respectTransparency false in
private theorem afterEdge_mean_tv {A : Type} [Fintype A] [DecidableEq A] {k : ℕ}
    (p : Parameters A) (hp : p.Valid) (clock entry : ℝ) (hc : 0 ≤ clock) (he : 0 ≤ entry)
    (t : Tree k) (ht : t.positiveTimes) (unique : t.labels.Nodup) :
    (∑' x, stationary p x * tv (afterEdge p clock entry t x) (independentObservation p t)) ≤
      ∑ i ∈ t.labels.toFinset, terminalBudget p clock entry t i := by
  induction t generalizing entry with
  | leaf i =>
    have h := mean_edge_tv_bound p hp (clock*entry) (mul_nonneg hc he)
    simpa [afterEdge_leaf, independentObservation,terminalBudget,Tree.labels,seededPendant] using h
  | branch sl l sr r ihl ihr =>
    obtain ⟨slP,srP,hl,hr⟩ := ht
    let t := Tree.branch sl l sr r
    let S := stationary p
    let s := clock*entry
    let q := independentObservation p t
    let f (x : Word A) := tv (afterEdge p clock entry t x) q
    let g (y : Word A) := tv (observationLaw p clock t y) q
    let target (x : Word A) := ∑' y, edge p s x y*g y
    have posT : t.positiveTimes := ⟨slP,srP,hl,hr⟩
    have fUnit (x : Word A) : f x ∈ Set.Icc (0:ℝ) 1 :=
      tv_range _ _ (afterEdge_probability p hp clock entry hc he t posT x)
        (independentObservation_probability p hp t)
    have gUnit (y : Word A) : g y ∈ Set.Icc (0:ℝ) 1 :=
      tv_range _ _ (observation_probability p hp clock hc t posT y)
        (independentObservation_probability p hp t)
    have tUnit (x : Word A) : target x ∈ Set.Icc (0:ℝ) 1 :=
      expected_unit _ (edge_probability p hp s (mul_nonneg hc he) x) _ gUnit
    have compare (x : Word A) : f x ≤ target x :=
      tv_mixture (edge p s x) (observationLaw p clock t) q
        (edge_probability p hp s (mul_nonneg hc he) x)
        (observation_probability p hp clock hc t posT) (independentObservation_probability p hp t)
    have Pl := stationary_probability p hp
    have move : (∑' x, S x*f x) ≤ ∑' x, S x*target x :=
      (bounded_weight_summable _ _ Pl fUnit).tsum_mono (bounded_weight_summable _ _ Pl tUnit)
        (fun x => mul_le_mul_of_nonneg_left (compare x) (stationary_nonneg p hp x))
    have moveEq : (∑' x, S x*target x) = ∑' y, S y*g y :=
      stationary_edge_average p hp s (mul_nonneg hc he) g gUnit
    rw [moveEq] at move
    have children := branchMean_tv_sum p hp clock sl sr hc slP.le srP.le l r hl hr
    obtain ⟨uL,uR,_⟩ := List.nodup_append.mp unique
    have left := ihl sl slP.le hl uL
    have right := ihr sr srP.le hr uR
    exact move.trans (children.trans ((add_le_add left right).trans_eq
      (sum_terminal_join p clock sl sr entry l r unique)))

private theorem independentObservation_read {A : Type} {k : ℕ} (t : Tree k)
    (p : Parameters A) (w : LeafWords A k) :
    independentObservation p t (observationsFromWords w t) =
      (t.labels.map (fun i => stationary p (w i))).prod := by
  induction t with
  | leaf i => simp [Tree.labels,independentObservation,observationsFromWords]
  | branch sl l sr r ihl ihr =>
    simp [Tree.labels,independentObservation,productLaw,observationsFromWords,List.prod_append,ihl,ihr]

private theorem tv_equiv {X Y : Type} (e : X ≃ Y) (p q : Law Y) :
    tv (p ∘ e) (q ∘ e) = tv p q := by
  change (∑' x, |p (e x)-q (e x)|)/2 = (∑' y, |p y-q y|)/2
  exact congrArg (· / 2) (e.tsum_eq (fun y => |p y-q y|))

theorem singleZone_independence_upper {A : Type} [Fintype A] [DecidableEq A] {k : ℕ}
    (t : Tree k) (p : Parameters A) (clock : ℝ) (ht : t.Valid) (hp : p.Valid) (hc : 0 < clock) :
    tv (zoneMass t p clock) (independentZone p) ≤ flankBound t p clock := by
  let mix := mixture (stationary p) (observationLaw p clock t)
  let q := independentObservation p t
  let E : LeafWords A k ≃ TreeObservations A t := treeObservationEquiv t ht.2.1 ht.2.2.1
  have cover : t.labels.toFinset = Finset.univ := by ext i; simp [ht.2.2.1 i]
  have actual : zoneMass t p clock = mix ∘ E := by
    funext w
    change _ = ∑' x, stationary p x * observationWeight p clock false t (observationsFromWords w t) x
    simp only [observationWeight_read, zoneMass]
  have independent : independentZone p = q ∘ E := by
    funext w
    change _ = independentObservation p t (observationsFromWords w t)
    rw [independentObservation_read, listProduct_to_finset _ _ ht.2.1, cover, independentZone]
  rw [actual,independent,tv_equiv]
  have stage := tv_mixture (stationary p) (observationLaw p clock t) q (stationary_probability p hp)
    (observation_probability p hp clock hc.le t ht.2.2.2) (independentObservation_probability p hp t)
  apply stage.trans
  cases t with
  | leaf i =>
    have e : k = 1 := by simpa [Tree.labels] using congrArg Finset.card cover.symm
    have atLeast := ht.1
    omega
  | branch sl l sr r =>
    obtain ⟨slP,srP,lh,rh⟩ := ht.2.2.2
    have unique : (l.labels++r.labels).Nodup := ht.2.1
    obtain ⟨uL,uR,_⟩ := List.nodup_append.mp unique
    have children := branchMean_tv_sum p hp clock sl sr hc.le slP.le srP.le l r lh rh
    have left := afterEdge_mean_tv p hp clock sl hc.le slP.le l lh uL
    have right := afterEdge_mean_tv p hp clock sr hc.le srP.le r rh uR
    have addition := (add_le_add left right).trans_eq (sum_terminal_join p clock sl sr 0 l r unique)
    rw [cover] at addition
    exact children.trans addition

private theorem tv_channel {X Y : Type} (p q : Law X) (K : X → Law Y)
    (hp : IsProbability p) (hq : IsProbability q) (hk : ∀ x, IsProbability (K x)) :
    tv (mixture p K) (mixture q K) ≤ tv p q := by
  let W (x : X) := |p x-q x|/2
  have w := tv_hasSum p q hp hq
  have raw := nonnegative_mix_hasSum W K (fun _ => 1)
    (fun _ => div_nonneg (abs_nonneg _) (by norm_num))
    (fun x => (hk x).1) (fun _ => ⟨zero_le_one, le_rfl⟩)
    w.summable (fun x => (hk x).2)
  have hMix : HasSum (fun y => ∑' x, W x*K x y) (tv p q) := by
    have wTotal : (∑' x, W x) = tv p q := w.tsum_eq
    simpa only [mul_one, wTotal] using raw
  have lhs := tv_hasSum (mixture p K) (mixture q K)
    (mixture_isProbability p K hp hk) (mixture_isProbability q K hq hk)
  rw [← lhs.tsum_eq, ← hMix.tsum_eq]
  apply lhs.summable.tsum_mono hMix.summable
  intro y
  let a (x : X) := p x*K x y
  let b (x : X) := q x*K x y
  have unit (x : X) : K x y ∈ Set.Icc (0:ℝ) 1 := ⟨(hk x).1 y, probability_le_one (hk x) y⟩
  have sa : Summable a := bounded_weight_summable p _ hp unit
  have sb : Summable b := bounded_weight_summable q _ hq unit
  have da := (sa.sub sb).abs
  have repr : mixture p K y - mixture q K y = ∑' x, (a x-b x) := (sa.tsum_sub sb).symm
  have comparison : |∑' x, (a x-b x)| ≤ ∑' x, |a x-b x| := by
    rw [abs_le]
    constructor
    · rw [← tsum_neg]
      exact da.neg.tsum_mono (sa.sub sb) (fun _ => neg_abs_le _)
    · exact (sa.sub sb).tsum_mono da (fun _ => le_abs_self _)
  have pointwise (x : X) : |a x-b x|/2 = W x*K x y := by
    unfold a b W
    rw [← sub_mul,abs_mul,abs_of_nonneg ((hk x).1 y)]
    ring
  have fiber : (∑' x, |a x-b x|)/2 = ∑' x, W x*K x y := by
    rw [show (∑' x, |a x-b x|)/2 = ∑' x, |a x-b x|/2 by
      simp only [div_eq_mul_inv,tsum_mul_right]]
    exact tsum_congr pointwise
  change |mixture p K y - mixture q K y| / 2 ≤ ∑' x, W x*K x y
  rw [repr, ← fiber]
  exact div_le_div_of_nonneg_right comparison (by norm_num)

private def pointLaw {Y : Type} [DecidableEq Y] (pt : Y) : Law Y :=
  fun y => if pt = y then 1 else 0

private theorem pointLaw_probability {Y : Type} [DecidableEq Y] (pt : Y) :
    IsProbability (pointLaw pt) := by
  refine ⟨fun y => by unfold pointLaw; split <;> norm_num, ?_⟩
  have zero : ∀ y ∉ ({pt} : Finset Y), pointLaw pt y = 0 := by
    intro y absent
    simp [pointLaw, Ne.symm (Finset.notMem_singleton.mp absent)]
  have h : HasSum (pointLaw pt) (∑ y ∈ ({pt} : Finset Y), pointLaw pt y) :=
    hasSum_sum_of_ne_finset_zero zero
  simpa [pointLaw] using h

private theorem pushforward_mixture_point {X Y : Type} [DecidableEq Y]
    (F : X → Y) (p : Law X) : pushforward F p = mixture p (fun x => pointLaw (F x)) := by
  funext y
  unfold pushforward mixture pointLaw
  apply tsum_congr
  intro x
  by_cases eq : F x = y <;> simp [eq]

private theorem tv_pushforward {X Y : Type} [DecidableEq Y]
    (F : X → Y) (p q : Law X) (hp : IsProbability p) (hq : IsProbability q) :
    tv (pushforward F p) (pushforward F q) ≤ tv p q := by
  rw [pushforward_mixture_point, pushforward_mixture_point]
  exact tv_channel p q _ hp hq (fun x => pointLaw_probability (F x))

private theorem probability_equiv {X Y : Type} (e : X ≃ Y) (p : Law Y)
    (hp : IsProbability p) : IsProbability (p ∘ e) :=
  ⟨fun x => hp.1 (e x), e.hasSum_iff.mpr hp.2⟩

private theorem independentZone_probability {A : Type} [Fintype A] {k : ℕ}
    (p : Parameters A) (hp : p.Valid) (t : Tree k) (ht : t.Valid) :
    IsProbability (independentZone (k := k) p) := by
  let E : LeafWords A k ≃ TreeObservations A t := treeObservationEquiv t ht.2.1 ht.2.2.1
  have spell : independentZone (k := k) p = independentObservation p t ∘ E := by
    funext w
    change _ = independentObservation p t (observationsFromWords w t)
    have cover : t.labels.toFinset = Finset.univ := by ext i; simp [ht.2.2.1 i]
    rw [independentObservation_read, listProduct_to_finset _ _ ht.2.1, cover, independentZone]
  rw [spell]
  exact probability_equiv E _ (independentObservation_probability p hp t)

private def zonesEquiv (X : Type) : (Fin 3 → X) ≃ X × (X × X) where
  toFun x := (x 0,x 1,x 2)
  invFun x := ![x.1,x.2.1,x.2.2]
  left_inv := by
    intro x
    funext j
    fin_cases j <;> rfl
  right_inv := by intro x; rfl

theorem independenceBound_fromNormalizedLaws
    {A : Type} [Fintype A] [DecidableEq A] {k : ℕ}
    (t : Tree k) (m : Zones A) (ht : t.Valid) (hm : m.Valid) :
    let bound := flankBound t (m.params 0) (m.clock 0) +
      flankBound t (m.params 2) (m.clock 2)
    tv (segmentedMass t m) (localSegmentedMass t m) ≤ bound ∧
      tv (rawMass t m) (rawLocalMass t m) ≤ bound ∧
      tv (pushforward withBoundary (segmentedMass t m))
        (pushforward withBoundary (localSegmentedMass t m)) ≤ bound ∧
      bound ≤ 2 * (flankFirstMomentBound t (m.params 0) (m.clock 0) +
        flankFirstMomentBound t (m.params 2) (m.clock 2)) := by
  classical
  let E := zonesEquiv (LeafWords A k)
  let P (j : Fin 3) := zoneMass t (m.params j) (m.clock j)
  let Q (j : Fin 3) := independentZone (k := k) (m.params j)
  have pP (j : Fin 3) : IsProbability (P j) :=
    ⟨zoneMass_nonnegative t _ _ ht (hm.1 j) (hm.2 j).le,
      zoneMass_hasSum t _ _ ht (hm.1 j) (hm.2 j).le⟩
  have pQ (j : Fin 3) : IsProbability (Q j) := independentZone_probability _ (hm.1 j) t ht
  let pairedP := productLaw (P 1) (P 2)
  let pairedQ := productLaw (P 1) (Q 2)
  let prodP := productLaw (P 0) pairedP
  let prodQ := productLaw (Q 0) pairedQ
  have splitP : segmentedMass t m = prodP ∘ E := by
    funext x
    change segmentedMass t m x = P 0 (x 0) * (P 1 (x 1) * P 2 (x 2))
    simp [segmentedMass, P, Fin.prod_univ_succ]
  have splitQ : localSegmentedMass t m = prodQ ∘ E := by
    funext x
    change localSegmentedMass t m x = Q 0 (x 0) * (P 1 (x 1) * Q 2 (x 2))
    simp [localSegmentedMass, P, Q, mul_assoc]
  have pp := product_isProbability _ _ (pP 1) (pP 2)
  have pq := product_isProbability _ _ (pP 1) (pQ 2)
  have tvSides := tv_product (P 0) (Q 0) pairedP pairedQ (pP 0) (pQ 0) pp pq
  have reduction : tv pairedP pairedQ = tv (P 2) (Q 2) :=
    tv_productRight (P 1) (P 2) (Q 2) (pP 1) (pP 2) (pQ 2)
  rw [reduction] at tvSides
  let bound := flankBound t (m.params 0) (m.clock 0) + flankBound t (m.params 2) (m.clock 2)
  have total : tv (segmentedMass t m) (localSegmentedMass t m) ≤ bound := by
    rw [splitP, splitQ, tv_equiv]
    exact tvSides.trans (add_le_add (singleZone_independence_upper t _ _ ht (hm.1 0) (hm.2 0))
      (singleZone_independence_upper t _ _ ht (hm.1 2) (hm.2 2)))
  have normP : IsProbability (segmentedMass t m) := by
    rw [splitP]
    exact probability_equiv E _ (product_isProbability _ _ (pP 0) pp)
  have normQ : IsProbability (localSegmentedMass t m) := by
    rw [splitQ]
    exact probability_equiv E _ (product_isProbability _ _ (pQ 0) pq)
  refine ⟨total, (tv_pushforward concatZones _ _ normP normQ).trans total,
    (tv_pushforward withBoundary _ _ normP normQ).trans total, ?_⟩
  have lower := flankBound_le_two_firstMoment t (m.params 0) (m.clock 0)
  have upper := flankBound_le_two_firstMoment t (m.params 2) (m.clock 2)
  linarith

theorem fastClockTolerance_fromFlankBound
    {A : Type} [Fintype A] [DecidableEq A] {k : ℕ}
    (t : Tree k) (p : Parameters A) (n d c e : ℝ)
    (ht : t.Valid) (hp : p.Valid) (hn : 0 < n)
    (hd : 0 < d) (hpendant : ∀ i, d ≤ t.pendant i)
    (he₀ : 0 < e) (he₁ : e < 1)
    (hc : (n+1) * Real.log (2 * (k : ℝ) / e) / d ≤ c) :
    tv (zoneMass t (setMean p n) c) (independentZone (setMean p n)) ≤ e := by
  have k2 : (2 : ℝ) ≤ k := by exact_mod_cast ht.1
  have strong : 1 < 2 * (k : ℝ) / e := (lt_div_iff₀ he₀).2 (by linarith)
  have pos : 0 < c := (div_pos (mul_pos (by linarith) (Real.log_pos strong)) hd).trans_le hc
  exact (singleZone_independence_upper t _ _ ht (setMean_valid p hp n hn) pos).trans
    (fastClock_bound_budget t p n d c e ht hn hd hpendant he₀ he₁ hc)

private theorem independentObservation_PGF {A : Type} [Fintype A] {k : ℕ}
    (p : Parameters A) (hp : p.Valid) (u : Fin k → ℝ) (hu : ∀ i, u i ∈ Set.Icc (0:ℝ) 1)
    (t : Tree k) :
    HasSum (fun o => independentObservation p t o * observationPower u t o)
      ((t.labels.map (fun i => stationaryPGF p (u i))).prod) := by
  induction t with
  | leaf i =>
    change HasSum (fun w : Word A => stationary p w * (u i)^w.length)
      (([i].map fun i => stationaryPGF p (u i)).prod)
    simpa [stationaryPGF] using stationary_word_pgf p hp (u i) (hu i)
  | branch sl l sr r hl hr =>
    have both := nonneg_product_hasSum _ _
      (fun o : TreeObservations A l => mul_nonneg ((independentObservation_probability p hp l).1 o)
        (observationPower_nonneg u hu l o))
      (fun o : TreeObservations A r => mul_nonneg ((independentObservation_probability p hp r).1 o)
        (observationPower_nonneg u hu r o)) _ _ hl hr
    change HasSum (fun o : TreeObservations A l × TreeObservations A r =>
        independentObservation p (.branch sl l sr r) o * observationPower u (.branch sl l sr r) o) _
    convert both using 1
    · funext o
      simp only [independentObservation,productLaw,observationPower]
      ring
    · simp [Tree.labels,List.prod_append]

private theorem independentZone_PGF {A : Type} [Fintype A] {k : ℕ}
    (p : Parameters A) (hp : p.Valid) (u : Fin k → ℝ) (hu : ∀ i, u i ∈ Set.Icc (0:ℝ) 1)
    (t : Tree k) (ht : t.Valid) :
    HasSum (fun w : LeafWords A k => independentZone p w * ∏ i, (u i)^(w i).length)
      (∏ i, stationaryPGF p (u i)) := by
  let E : LeafWords A k ≃ TreeObservations A t := treeObservationEquiv t ht.2.1 ht.2.2.1
  have root := E.hasSum_iff.mpr (independentObservation_PGF p hp u hu t)
  have coverage : t.labels.toFinset = Finset.univ := by ext i; simp [ht.2.2.1 i]
  have eq (w : LeafWords A k) :
      independentObservation p t (E w) * observationPower u t (E w) =
        independentZone p w * ∏ i, (u i)^(w i).length := by
    change independentObservation p t (observationsFromWords w t) *
      observationPower u t (observationsFromWords w t) = _
    rw [independentObservation_read, observationPower_read, listProduct_to_finset _ _ ht.2.1,
      listProduct_to_finset _ _ ht.2.1, coverage, independentZone]
  change HasSum (fun w => independentObservation p t (E w) * observationPower u t (E w))
    ((t.labels.map fun i => stationaryPGF p (u i)).prod) at root
  rw [listProduct_to_finset _ _ ht.2.1, coverage] at root
  simpa only [eq] using root

private theorem indep_pgf_two {A : Type} [Fintype A] {k : ℕ} (p : Parameters A) (hp : p.Valid)
    (i j : Fin k) (hij : i ≠ j) (u v : ℝ) :
    (∏ a, stationaryPGF p (pairArguments i j u v a)) = stationaryPGF p u * stationaryPGF p v := by
  have one : stationaryPGF p 1 = 1 := by
    unfold stationaryPGF
    simp [(sub_pos.mpr (rho_range p hp).2).ne']
  let f := fun a => stationaryPGF p (pairArguments i j u v a)
  have restrict : (∏ a ∈ ({i,j} : Finset (Fin k)), f a) = ∏ a, f a := by
    apply Finset.prod_subset (by simp)
    intro a _ absent
    have ai : a ≠ i := fun h => absent (by simp [h])
    have aj : a ≠ j := fun h => absent (by simp [h])
    simp [f,pairArguments,ai,aj,one]
  change (∏ a, f a) = _
  rw [← restrict, Finset.prod_insert (by simp [hij]), Finset.prod_singleton]
  simp [f,pairArguments,Ne.symm hij]

private theorem singleZone_dependence_lower {A : Type} [Fintype A] [DecidableEq A] {k : ℕ}
    (t : Tree k) (p : Parameters A) (c : ℝ) (i j : Fin k)
    (ht : t.Valid) (hp : p.Valid) (hc : 0 < c) (ij : i ≠ j) :
    dependenceBound (rho p) (decay p (c*t.distance i j)) ≤
      tv (zoneMass t p c) (independentZone p) := by
  let r := rho p
  let time := c*t.distance i j
  let z := decay p time
  let u := pairArguments i j r r
  have ru : r ∈ Set.Icc (0:ℝ) 1 := ⟨(rho_range p hp).1.le,(rho_range p hp).2.le⟩
  have uu : ∀ i, u i ∈ Set.Icc (0:ℝ) 1 := pairArguments_unit i j r r ru ru
  let f (w : LeafWords A k) := r^(w i).length * r^(w j).length
  let P := zoneMass t p c
  let Q := independentZone (k:=k) p
  have hP := zoneWord_moment t p c false ht hp hc.le u uu
  have hQ := independentZone_PGF p hp u uu t ht
  have fEq (w : LeafWords A k) : (∏ a, (u a)^(w a).length) = f w :=
    pairArguments_prod i j ij r r w
  simp_rw [fEq] at hP hQ
  have tPos : 0 < time := mul_pos hc (tree_distance_pos t ht.2.2.2 ht.2.1 i j
    (ht.2.2.1 i) (ht.2.2.1 j) ij)
  have expectationP : (∑' w, P w*f w) = 1/((1+r)^2-r*z) := by
    have pgf := hP.tsum_eq
    change (∑' w, P w*f w) = integratedMoment p c false u t at pgf
    rw [pairIntegrated_formula p hp c hc.le t ht.2.2.2 ht.2.1 i j
      (ht.2.2.1 i) (ht.2.2.1 j) ij r r ru ru, pair_at_rho p hp time tPos.le] at pgf
    exact pgf
  have expectationQ : (∑' w, Q w*f w) = 1/(1+r)^2 := by
    have pgf := hQ.tsum_eq
    rw [indep_pgf_two p hp i j ij r r, stationary_pgf_rho p hp, div_mul_div_comm, one_mul] at pgf
    simpa only [pow_two] using pgf
  have ln := zoneMass_hasSum t p c ht hp hc.le
  have rn := (independentZone_probability p hp t ht).2
  have diff := testFunction_le_tv P Q f ln.summable rn.summable
    (ln.tsum_eq.trans rn.tsum_eq.symm) (fun w => unit_mul (unit_pow ru _) (unit_pow ru _))
  rw [expectationP, expectationQ, ← dependenceBound_eq_difference r z ru.1
    (decay_range p hp time tPos.le).2] at diff
  exact diff

private theorem seededPendant_positive {k : ℕ} (t : Tree k) (positive : t.positiveTimes)
    (unique : t.labels.Nodup) (i : Fin k) (present : i ∈ t.labels)
    (entry : ℝ) (edgePositive : 0 < entry) :
    0 < seededPendant t entry i := by
  induction t generalizing entry with
  | leaf j => exact edgePositive
  | branch sl l sr r ihl ihr =>
    obtain ⟨lpos,rpos,lp,rp⟩ := positive
    change (l.labels ++ r.labels).Nodup at unique
    obtain ⟨ln,rn,disjoint⟩ := List.nodup_append.mp unique
    rw [Tree.labels, List.mem_append] at present
    change 0 < (Tree.branch sl l sr r).pendant i
    rcases present with left|right
    · rw [pendant_from_left sl sr l r i left]
      exact ihl lp ln left sl lpos
    · have absent : i ∉ l.labels := fun h => disjoint i h i right rfl
      rw [pendant_from_right sl sr l r i absent right]
      exact ihr rp rn right sr rpos

private theorem pendant_positive {k : ℕ} (t : Tree k) (ht : t.Valid) (i : Fin k) :
    0 < t.pendant i := by
  cases t with
  | leaf j =>
    have cover : (Tree.leaf j : Tree k).labels.toFinset = Finset.univ := by
      ext i
      simp [ht.2.2.1 i]
    have e : k = 1 := by simpa [Tree.labels] using congrArg Finset.card cover.symm
    have atLeast := ht.1
    omega
  | branch sl l sr r =>
    exact seededPendant_positive _ ht.2.2.2 ht.2.1 i (ht.2.2.1 i) 1 zero_lt_one

private theorem relativeDecay {A : Type} (p : Parameters A) (n c d : ℝ) (h : 0 < n+1) :
    decay (setMean p n) (c*d) = Real.exp (-(c/(n+1)*d)) := by
  rw [setMean_decay p n _ h.ne']
  congr 1
  ring

private theorem quantitative_lower (r z : ℝ) (r₀ : 1/2 ≤ r) (r₁ : r ≤ 1) (z₀ : 0 ≤ z) (z₁ : z ≤ 1) :
    z/32 ≤ dependenceBound r z := by
  have rNN : 0 ≤ r := by linarith
  have qPos : 0 < (1+r)^2 := by positivity
  have Dpos : 0 < (1+r)^2-r*z := by
    have compare := mul_le_of_le_one_right rNN z₁
    nlinarith [sq_nonneg r]
  have DposAll := mul_pos qPos Dpos
  have upper1 : (1+r)^2 ≤ 4 := by
    have := pow_le_pow_left₀ (show (0:ℝ) ≤ 1+r by positivity) (show (1+r:ℝ) ≤ 2 by linarith) 2
    norm_num at this
    exact this
  have upper2 : (1+r)^2-r*z ≤ 4 := (sub_le_self _ (mul_nonneg rNN z₀)).trans upper1
  have upper : (1+r)^2*((1+r)^2-r*z) ≤ 16 := by
    have := mul_le_mul upper1 upper2 Dpos.le (by norm_num : (0:ℝ) ≤ 4)
    norm_num at this
    exact this
  unfold dependenceBound
  apply (le_div_iff₀ DposAll).2
  have n1 := mul_le_mul_of_nonneg_left upper (show 0 ≤ z/32 by positivity)
  have n2 := mul_le_mul_of_nonneg_right r₀ z₀
  linarith

private theorem atTop_scale (f : ℕ → ℝ) (h : Tendsto f atTop atTop) (d : ℝ) (dpos : 0 < d) :
    Tendsto (fun n => f n*d) atTop atTop := by
  apply tendsto_atTop.2
  intro M
  filter_upwards [tendsto_atTop.1 h (M/d)] with n hn
  exact (div_le_iff₀ dpos).1 hn

theorem longFlankCriterion_fromWordBounds
    {A : Type} [Fintype A] [DecidableEq A] {k : ℕ}
    (t : Tree k) (p : Parameters A) (c : ℕ → ℝ)
    (ht : t.Valid) (hp : p.Valid) (hc : ∀ n, 0 < c n) :
    Filter.Tendsto (fun n : ℕ =>
      let pₙ := setMean p (n : ℝ)
      tv (zoneMass t pₙ (c n)) (independentZone pₙ)) Filter.atTop (nhds 0) ↔
      Filter.Tendsto (fun n : ℕ => c n / ((n : ℝ) + 1)) Filter.atTop Filter.atTop := by
  let q (n : ℕ) := setMean p (n:ℝ)
  let f (n : ℕ) := c n/((n:ℝ)+1)
  let TV (n : ℕ) := tv (zoneMass t (q n) (c n)) (independentZone (q n))
  change Tendsto TV atTop (𝓝 0) ↔ Tendsto f atTop atTop
  have good (n : ℕ) (hn : 1 ≤ n) : (q n).Valid := by
    apply setMean_valid p hp
    exact_mod_cast (show 0 < n by omega)
  have np (n : ℕ) : 0 < (n:ℝ)+1 := by positivity
  have eq (n : ℕ) (d : ℝ) : decay (q n) (c n*d) = Real.exp (-(f n*d)) :=
    relativeDecay p n (c n) d (np n)
  have eventual : ∀ᶠ n : ℕ in atTop, 1 ≤ n := eventually_ge_atTop 1
  constructor
  · intro small
    let i : Fin k := ⟨0, by have := ht.1; omega⟩
    let j : Fin k := ⟨1, by have := ht.1; omega⟩
    have ij : i ≠ j := by
      intro same
      have impossible := congrArg Fin.val same
      simp [i,j] at impossible
    let d := t.distance i j
    have dpos : 0 < d := tree_distance_pos t ht.2.2.2 ht.2.1 i j
      (ht.2.2.1 i) (ht.2.2.1 j) ij
    let z (n : ℕ) := Real.exp (-(f n*d))
    have zSmall : Tendsto z atTop (𝓝 0) := by
      apply squeeze_zero' (f := z) (g := fun n => 32*TV n)
      · exact Eventually.of_forall (fun _ => Real.exp_nonneg _)
      · filter_upwards [eventual] with n hn
        have r₁ : 1/2 ≤ rho (q n) := by
          change 1/2 ≤ (n:ℝ)/((n:ℝ)+1)/1
          rw [div_one]
          apply (le_div_iff₀ (np n)).2
          have cast : (1:ℝ) ≤ n := by exact_mod_cast hn
          linarith
        have valid := good n hn
        have zRange := decay_range (q n) valid (c n*d) (mul_pos (hc n) dpos).le
        have θ := quantitative_lower (rho (q n)) (decay (q n) (c n*d)) r₁
          (rho_range (q n) valid).2.le zRange.1.le zRange.2
        have low := singleZone_dependence_lower t (q n) (c n) i j ht valid (hc n) ij
        change _ ≤ TV n at low
        rw [eq n d] at θ low
        change z n/32 ≤ _ at θ
        linarith
      · simpa using (tendsto_const_nhds (x := (32:ℝ))).mul small
    apply tendsto_atTop.2
    intro M
    have past := zSmall.eventually_lt (tendsto_const_nhds (x := Real.exp (-(M*d)))) (Real.exp_pos _)
    filter_upwards [past] with n hn
    change Real.exp (-(f n*d)) < Real.exp (-(M*d)) at hn
    have order := Real.exp_lt_exp.mp hn
    by_contra! contrary
    have reverse := mul_le_mul_of_nonneg_right contrary.le dpos.le
    linarith
  · intro large
    let D (n : ℕ) := 2 * ∑ i : Fin k, Real.exp (-(f n*t.pendant i))
    have Dsmall : Tendsto D atTop (𝓝 0) := by
      have one (i : Fin k) : Tendsto (fun n => Real.exp (-(f n*t.pendant i))) atTop (𝓝 0) :=
        Real.tendsto_exp_neg_atTop_nhds_zero.comp (atTop_scale f large _ (pendant_positive t ht i))
      have total := tendsto_finsetSum (Finset.univ : Finset (Fin k)) (fun i _ => one i)
      simpa [D] using (tendsto_const_nhds (x := (2:ℝ))).mul total
    refine squeeze_zero' (f := TV) (g := D) (Eventually.of_forall ?_) ?_ Dsmall
    · intro n
      exact div_nonneg (tsum_nonneg (fun _ => abs_nonneg _)) (by norm_num)
    · filter_upwards [eventual] with n hn
      have valid := good n hn
      refine (singleZone_independence_upper t _ _ ht valid (hc n)).trans
        ((flankBound_le_two_firstMoment t (q n) (c n)).trans ?_)
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      unfold flankFirstMomentBound
      apply Finset.sum_le_sum
      intro i _
      rw [eq n (t.pendant i)]
      exact mul_le_of_le_one_left (Real.exp_nonneg _) (rho_range (q n) valid).2.le

end FastFlank
