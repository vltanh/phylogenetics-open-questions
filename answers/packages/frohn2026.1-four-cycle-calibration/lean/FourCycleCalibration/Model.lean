module

public import FourCycleCalibration.ParityDefs

@[expose] public noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 3000000

namespace FourCycleCalibration

abbrev JointLaw := Bit → Bit → Bit → Bit → ℝ

def character (b : Bool) (s : Bit) : ℝ := if b then bitSign s else 1

def observe (a b c d : Bool) : JointLaw →ₗ[ℝ] ℝ where
  toFun L := ∑ i, ∑ j, ∑ k, ∑ l,
    character a i * character b j * character c k * character d l * L i j k l
  map_add' L M := by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' r L := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro l _
    ring

def emit (p : Leaf → ℝ) (x y z w : Bit) (v : ℝ) : JointLaw :=
  fun i j k l => v * cfnKernel (p 0) x i * cfnKernel (p 1) y j *
    cfnKernel (p 2) z k * cfnKernel (p 3) w l

def response (b : Bool) (p : ℝ) (x : Bit) : ℝ :=
  if b then p * bitSign x else 1

theorem response_sum (b : Bool) (p : ℝ) (x : Bit) :
    response b p x = ∑ i, character b i * cfnKernel p x i := by
  cases b <;> fin_cases x <;>
    norm_num [response, character, bitSign, cfnKernel, Fin.sum_univ_two] <;> ring

theorem observe_emit (a b c d : Bool) (p : Leaf → ℝ) (x y z w : Bit) (v : ℝ) :
    observe a b c d (emit p x y z w v) =
      v * response a (p 0) x * response b (p 1) y * response c (p 2) z * response d (p 3) w := by
  simp only [observe, LinearMap.coe_mk, AddHom.coe_mk, emit, response_sum]
  simp only [Fin.sum_univ_two]
  ring

def observePair (i : Pair) : JointLaw →ₗ[ℝ] ℝ :=
  ![observe true true false false, observe true false true false, observe true false false true,
    observe false true true false, observe false true false true, observe false false true true] i

theorem observe_pair_eq (i : Pair) (L : JointLaw) :
    (∑ s₀ : Bit, ∑ s₁ : Bit, ∑ s₂ : Bit, ∑ s₃ : Bit,
      if ![s₀,s₁,s₂,s₃] (pairs i).1 = ![s₀,s₁,s₂,s₃] (pairs i).2 then
        L s₀ s₁ s₂ s₃ else -L s₀ s₁ s₂ s₃) = observePair i L := by
  fin_cases i <;>
    norm_num [observePair, observe, character, bitSign, pairs, Fin.sum_univ_two] <;> ring

theorem observe_total_eq (L : JointLaw) :
    (∑ i, ∑ j, ∑ k, ∑ l, L i j k l) = observe false false false false L := by
  simp [observe, character]

theorem observe_four_eq (L : JointLaw) : fourMoment L = observe true true true true L := by
  simp [fourMoment, observe, character, siteSign]

theorem observe_mixture (r s t v : Bool) (a b c d g : ℝ) (p : Leaf → ℝ) :
    observe r s t v (mixtureLaw a b c d g p) =
    g * (∑ x, ∑ y, ∑ z, ∑ w,
      (1/2 : ℝ)*cfnKernel a y x*cfnKernel b y z*cfnKernel c z w *
        response r (p 0) x * response s (p 1) y * response t (p 2) z * response v (p 3) w) +
    (1-g) * (∑ x, ∑ y, ∑ z, ∑ w,
      (1/2 : ℝ)*cfnKernel a y x*cfnKernel b y z*cfnKernel d x w *
        response r (p 0) x * response s (p 1) y * response t (p 2) z * response v (p 3) w) := by
  have he : mixtureLaw a b c d g p =
      g • (∑ x, ∑ y, ∑ z, ∑ w,
        emit p x y z w ((1/2 : ℝ)*cfnKernel a y x*cfnKernel b y z*cfnKernel c z w)) +
      (1-g) • (∑ x, ∑ y, ∑ z, ∑ w,
        emit p x y z w ((1/2 : ℝ)*cfnKernel a y x*cfnKernel b y z*cfnKernel d x w)) := by
    funext i j k l
    simp only [mixtureLaw, tree1Law, tree2Law, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, Finset.sum_apply, emit]
  rw [he]
  simp only [map_add, map_smul, map_sum, smul_eq_mul, observe_emit]

/-- `lem:model` -/
theorem kernel_nonnegative {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (x y : Bit) :
    0 ≤ cfnKernel t x y := by
  have hs : 0 ≤ 1-t := sub_nonneg.mpr ht'
  unfold cfnKernel
  split_ifs <;> positivity

/-- `lem:model` Summing the uniform root inserted on AB gives the displayed-tree edge
with fidelity `s*t`. This is the exact finite-state root-placement identity. -/
theorem root_on_ab_identity (s t : ℝ) (x y : Bit) :
    (∑ r : Bit, (1/2 : ℝ)*cfnKernel s r x*cfnKernel t r y) =
      (1/2 : ℝ)*cfnKernel (s*t) y x := by
  fin_cases x <;> fin_cases y <;>
    norm_num [cfnKernel, Fin.sum_univ_succ] <;> ring

/-- `lem:model` -/
theorem literal_normalization (a b c d g : ℝ) (p : Leaf → ℝ) :
    (∑ s₀ : Bit, ∑ s₁ : Bit, ∑ s₂ : Bit, ∑ s₃ : Bit,
      mixtureLaw a b c d g p s₀ s₁ s₂ s₃) = 1 := by
  rw [observe_total_eq (mixtureLaw a b c d g p), observe_mixture]
  norm_num [response, cfnKernel, Fin.sum_univ_two]; ring

/-- `lem:model` -/
theorem literal_correlation_formulas (a b c d g : ℝ) (p : Leaf → ℝ) (i : Pair) :
    literalCorrelation a b c d g p i = correlations a b c d g p i := by
  unfold literalCorrelation
  rw [observe_pair_eq i (mixtureLaw a b c d g p)]
  fin_cases i <;> norm_num [observePair, correlations, observe_mixture, response, bitSign,
    cfnKernel, Fin.sum_univ_two] <;> ring

/-- `lem:model` -/
theorem literal_product_formulas (a b c d g : ℝ) (p : Leaf → ℝ) (i : Fin 3) :
    pairProducts (literalCorrelation a b c d g p) i =
      pendantFactor p * ![X a b c d g,Y a b c d g,Z a b c d g] i := by
  unfold pairProducts
  simp_rw [literal_correlation_formulas]
  fin_cases i <;> norm_num [pairProducts, correlations, pendantFactor, X, Y, Z] <;> ring

/-- `lem:model` At the ordinary displayed-tree endpoint, the two cross-split products
coincide. Suppressing A and D leaves internal fidelity `b`. -/
theorem ordinary_tree_product_formula (a b c d : ℝ) (p : Leaf → ℝ) (i : Fin 3) :
    pairProducts (literalCorrelation a b c d 1 p) i =
      (pendantFactor p*a*c) * ![1,b^2,b^2] i := by
  rw [literal_product_formulas]
  fin_cases i <;> norm_num [X,Y,Z] <;> ring

/-- `lem:model` -/
theorem product_gap_identities (a b c d g : ℝ) :
    X a b c d g-Z a b c d g = g*a*c*(1-b^2) ∧
    Y a b c d g-Z a b c d g = (1-g)*b*d*(1-a^2) := by
  constructor <;> simp only [X, Y, Z] <;> ring

/-- `lem:model` -/
theorem positive_cycle_products {a b c d g : ℝ}
    (ha : 0 < a) (ha' : a < 1) (hb : 0 < b) (hb' : b < 1)
    (hc : 0 < c) (hd : 0 < d) (hg : 0 < g) (hg' : g < 1) :
    0 < Z a b c d g ∧ Z a b c d g < X a b c d g ∧
      Z a b c d g < Y a b c d g := by
  have hg1 : 0 < 1-g := sub_pos.mpr hg'
  have ha2 : 0 < 1-a^2 := by nlinarith
  have hb2 : 0 < 1-b^2 := by nlinarith
  have hz : 0 < Z a b c d g := by unfold Z; positivity
  obtain ⟨hx,hy⟩ := product_gap_identities a b c d g
  have hx' : 0 < g*a*c*(1-b^2) := by positivity
  have hy' : 0 < (1-g)*b*d*(1-a^2) := by positivity
  exact ⟨hz,by linarith,by linarith⟩

/-- `lem:model` -/
theorem mixture_law_nonnegative {a b c d g : ℝ} (p : Leaf → ℝ)
    (ha : 0 ≤ a) (ha' : a ≤ 1) (hb : 0 ≤ b) (hb' : b ≤ 1)
    (hc : 0 ≤ c) (hc' : c ≤ 1) (hd : 0 ≤ d) (hd' : d ≤ 1)
    (hg : 0 ≤ g) (hg' : g ≤ 1) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1)
    (s₀ s₁ s₂ s₃ : Bit) : 0 ≤ mixtureLaw a b c d g p s₀ s₁ s₂ s₃ := by
  have hg1 : 0 ≤ 1-g := sub_nonneg.mpr hg'
  have ht1 : 0 ≤ tree1Law a b c p s₀ s₁ s₂ s₃ := by
    unfold tree1Law
    apply Finset.sum_nonneg
    intro u₀ _
    apply Finset.sum_nonneg
    intro u₁ _
    apply Finset.sum_nonneg
    intro u₂ _
    apply Finset.sum_nonneg
    intro u₃ _
    have hkA := kernel_nonnegative ha ha' u₁ u₀
    have hkB := kernel_nonnegative hb hb' u₁ u₂
    have hkC := kernel_nonnegative hc hc' u₂ u₃
    have hkP0 := kernel_nonnegative (hp 0).1 (hp 0).2 u₀ s₀
    have hkP1 := kernel_nonnegative (hp 1).1 (hp 1).2 u₁ s₁
    have hkP2 := kernel_nonnegative (hp 2).1 (hp 2).2 u₂ s₂
    have hkP3 := kernel_nonnegative (hp 3).1 (hp 3).2 u₃ s₃
    positivity
  have ht2 : 0 ≤ tree2Law a b d p s₀ s₁ s₂ s₃ := by
    unfold tree2Law
    apply Finset.sum_nonneg
    intro u₀ _
    apply Finset.sum_nonneg
    intro u₁ _
    apply Finset.sum_nonneg
    intro u₂ _
    apply Finset.sum_nonneg
    intro u₃ _
    have hkA := kernel_nonnegative ha ha' u₁ u₀
    have hkB := kernel_nonnegative hb hb' u₁ u₂
    have hkD := kernel_nonnegative hd hd' u₀ u₃
    have hkP0 := kernel_nonnegative (hp 0).1 (hp 0).2 u₀ s₀
    have hkP1 := kernel_nonnegative (hp 1).1 (hp 1).2 u₁ s₁
    have hkP2 := kernel_nonnegative (hp 2).1 (hp 2).2 u₂ s₂
    have hkP3 := kernel_nonnegative (hp 3).1 (hp 3).2 u₃ s₃
    positivity
  unfold mixtureLaw
  exact add_nonneg (mul_nonneg hg ht1) (mul_nonneg hg1 ht2)

end FourCycleCalibration
