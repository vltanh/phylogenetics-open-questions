module

public import SequenceQuartets.SampleDefs

@[expose] public section

open Filter Finset
open scoped BigOperators Classical Topology
noncomputable section

namespace SequenceQuartets

open Phylogenetics Phylogenetics.RootedNetwork Phylogenetics.NMSC
open PhyloNetwork PhyloNetwork.Level1 Nanuq

variable {V E X : Type*} [Fintype V] [Fintype E] [Fintype X] [DecidableEq X]
variable {N : RootedNetwork V E X}

variable {J : Type*}

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

variable {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]
variable {P : Measure Ω} [IsProbabilityMeasure P]
variable {Y : I → Ω → X → X → J → ℝ} {w : I → ℝ} {F : X → X → J → ℝ} {p : J}

omit [Fintype X] [DecidableEq X] [IsProbabilityMeasure P] in
theorem scale_positive (h : Sampling P w Y F) : 0 < scale w := by
  have hm : 0 < ∑ i, w i := h.mass.symm ▸ zero_lt_one
  obtain ⟨i, hi, hp⟩ := (sum_pos_iff_of_nonneg (fun i _ => h.nonneg i)).mp hm
  exact sum_pos' (fun _ _ => sq_nonneg _) ⟨i, hi, sq_pos_of_pos hp⟩

omit [Fintype X] [DecidableEq X] in
private theorem coordinate_tail (h : Sampling P w Y F) (r : ℝ) (hr : 0 ≤ r) (a b : X) (j : J) :
    P.real {z | r < |estimate w Y z a b j - F a b j|} ≤ 2 * Real.exp (-2*r^2 / scale w) := by
  let G (i : I) (z : Ω) := w i * Y i z a b j
  let f (i : I) z := G i z - ∫ z', G i z' ∂P
  let c (i : I) := (‖w i‖₊ / 2)^2
  have hi : iIndepFun f P :=
    (h.independent a b j).comp (fun i x => w i * x - ∫ z', G i z' ∂P) (fun _ => by fun_prop)
  have hs (i : I) : HasSubgaussianMGF (f i) (c i) P := by
    have hm : Measurable (G i) := (h.measured i a b j).const_mul _
    have hx : ∀ᵐ z ∂P, G i z ∈ Set.Icc 0 (w i) := by
      filter_upwards [h.range i a b j] with z hz
      exact ⟨mul_nonneg (h.nonneg i) hz.1, mul_le_of_le_one_right (h.nonneg i) hz.2⟩
    simpa only [sub_zero, c] using hasSubgaussianMGF_of_mem_Icc hm.aemeasurable hx
  have hh := HasSubgaussianMGF.sum_of_iIndepFun hi (s := univ) (c := c) fun i _ => hs i
  let Z (z : Ω) := ∑ i, f i z
  have he (z : Ω) : Z z = estimate w Y z a b j - F a b j := by
    simp only [Z, f, G, sum_sub_distrib, integral_const_mul, estimate, h.mean]
  have hcover : {z | r < |estimate w Y z a b j - F a b j|} ⊆
      {z | r ≤ Z z} ∪ {z | r ≤ (-Z) z} := by
    intro z hz
    change r < |estimate w Y z a b j - F a b j| at hz
    rw [← he z] at hz
    rcases lt_abs.mp hz with hpos | hneg
    · exact Or.inl hpos.le
    · exact Or.inr hneg.le
  refine (measureReal_mono hcover).trans ((measureReal_union_le _ _).trans
    ((add_le_add (hh.measure_ge_le hr) (hh.neg.measure_ge_le hr)).trans_eq ?_))
  rw [← two_mul]
  have hc : (↑(∑ i, c i) : ℝ) = scale w / 4 := by
    rw [NNReal.coe_sum, scale, sum_div]
    refine sum_congr rfl fun i _ => ?_
    simp only [c, NNReal.coe_pow, NNReal.coe_div, NNReal.coe_ofNat,
      coe_nnNorm, Real.norm_of_nonneg (h.nonneg i)]
    ring
  rw [hc]
  congr 2
  have hv := scale_positive h
  field_simp
  ring

omit [DecidableEq X] in
theorem uniform_error [Fintype J] (h : Sampling P w Y F) (r : ℝ) (hr : 0 ≤ r) :
    P.real {z | ¬ Accurate r (estimate w Y z) F} ≤ risk X J w r := by
  let A (e : X × X × J) := {z | r < |estimate w Y z e.1 e.2.1 e.2.2 - F e.1 e.2.1 e.2.2|}
  have hsub : {z | ¬ Accurate r (estimate w Y z) F} ⊆ ⋃ e, A e := by
    intro z hz
    simp only [Set.mem_ofPred_eq, Accurate, Near] at hz
    push Not at hz
    obtain ⟨a, b, j, e⟩ := hz
    exact Set.mem_iUnion.mpr ⟨(a,b,j), e⟩
  refine (measureReal_mono hsub).trans ((measureReal_iUnion_fintype_le A).trans
    ((sum_le_sum (fun i _ => coordinate_tail h r hr i.1 i.2.1 i.2.2)).trans_eq ?_))
  simp only [sum_const, card_univ, Fintype.card_prod, nsmul_eq_mul, Nat.cast_mul, risk]
  ring

end SequenceQuartets
