module

public import NetworkPrecision.Rectangle

set_option autoImplicit false

@[expose] public section

namespace NetworkPrecision
noncomputable section
open Finset

open MeasureTheory ProbabilityTheory
open scoped Classical ENNReal NNReal

variable {n : ℕ} {X : Type} {N : BinaryNetwork n X} {i v p q w : Vertex n}
variable [Fintype X] [DecidableEq X] {u : Noise n (Fintype.card X)}
  {x y : Lineage X} {xs : Forest X} {b : Reticulation N → Bool}
  {t : Vertex n → Vertex n → ℝ} {st : State n X}
variable {γ : Vertex n → ℝ}

lemma mass_one (N : BinaryNetwork n X) (t : Vertex n → Vertex n → ℝ)
    (γ : Vertex n → ℝ) : ∑ g, mass N t γ g = 1 := by
  let f (g : Clades X) := {u | gene N t γ u = g}
  have dis : Pairwise (Function.onFun Disjoint f) :=
    fun _ _ h => Set.disjoint_left.mpr fun _ a b => h (Eq.trans (Eq.symm a) b)
  have tot : (⋃ g, f g) = Set.univ := by ext; simp [f]
  change ∑ g, (noiseLaw n (Fintype.card X)).real (f g) = 1
  rw [← measureReal_iUnion_fintype dis (fun g => reads_gene N t γ (· = g)), tot,
    probReal_univ]

lemma switched_one (N : BinaryNetwork n X) (γ : Vertex n → ℝ) : ∑ g, switched N γ g = 1 := by
  unfold switched
  rw [sum_comm]
  simpa using weights_one N γ

lemma switched_nonneg (N : BinaryNetwork n X) (hg : legal γ) (g : Clades X) :
    0 ≤ switched N γ g := by
  apply sum_nonneg
  intro x _
  split
  · exact prod_nonneg fun i _ => by split; exact (hg i.val).1; exact sub_nonneg.mpr (hg i.val).2
  · exact le_rfl

/-- `thm:domination` The protected event supplies a weighted subdistribution of the MSNC law. -/
theorem Proof.weighted_minorization (N : BinaryNetwork n X) (t : Vertex n → Vertex n → ℝ)
    (ht : ∀ e : Edge N, 0 ≤ t e.1.1 e.1.2) (γ : Vertex n → ℝ) (hg : legal γ)
    (g : Clades X) : protectedMass N t * switched N γ g ≤ mass N t γ g := by
  let s := Finset.univ.filter fun b => switchTree N b = g
  unfold switched
  rw [← sum_filter, mul_sum]
  change ∑ b ∈ s, protectedMass N t * weight N γ b ≤ _
  simp_rw [← good_mass ht hg (X := X)]
  rw [← measureReal_biUnion_finset (s := s) (f := good N t γ)
    (μ := noiseLaw n (Fintype.card X)) (fun _ _ _ _ h =>
      disjoint_good (N := N) (t := t) (γ := γ) h) (fun _ _ => measurable_good)]
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [ae_proper n (Fintype.card X)] with y h
  rintro hy
  obtain ⟨d,hd,hy'⟩ := Set.mem_iUnion₂.mp hy
  obtain ⟨c,a⟩ := mem_good.mp hy'
  exact (coupling c a h).trans (mem_filter.mp hd).2

omit [Fintype X] [DecidableEq X] in
lemma protected_le (N : BinaryNetwork n X) (t : Vertex n → Vertex n → ℝ)
    (ht : ∀ e : Edge N, 0 ≤ t e.1.1 e.1.2) :
    (∏ e : Edge N, (1 - Real.exp (-t e.1.1 e.1.2))) ≤ protectedMass N t ∧
      protectedMass N t ≤ 1 := by
  have exp_le := fun e => Real.exp_le_one_iff.mpr (neg_nonpos.mpr (ht e))
  constructor
  · apply prod_le_prod₀ (fun e _ => sub_nonneg.mpr (exp_le e))
    intro e _
    split
    · exact le_rfl
    · exact sub_le_self _ (Real.exp_pos _).le
  · refine prod_le_one₀ (fun e _ => by
      split
      · exact sub_nonneg.mpr (exp_le e)
      · exact zero_le_one) fun e _ => ?_
    split
    · exact sub_le_self _ (Real.exp_pos _).le
    · exact le_rfl

/-- `thm:law` The weighted laws have a common part and bounded pointwise error. -/
theorem Proof.weighted_law (N : BinaryNetwork n X) (t : Vertex n → Vertex n → ℝ)
    (ht : ∀ e : Edge N, 0 ≤ t e.1.1 e.1.2) (γ : Vertex n → ℝ) (hg : legal γ) :
    (∑ g, mass N t γ g) = 1 ∧ (∑ g, switched N γ g) = 1 ∧
    1 - (∑ g, min (mass N t γ g) (switched N γ g)) ≤ 1 - protectedMass N t ∧
    ∀ g, |mass N t γ g - switched N γ g| ≤ 1 - protectedMass N t := by
  have a := (protected_le N t ht).2
  have k := Proof.weighted_minorization N t ht γ hg
  have sn := switched_nonneg N hg
  have t₁ := mass_one N t γ
  have t₂ := switched_one N γ
  have j (g : Clades X) := mul_le_of_le_one_left (sn g) a
  refine ⟨t₁,t₂,?_,?_⟩
  · apply sub_le_sub_left
    simpa only [← mul_sum, t₂, mul_one] using
      sum_le_sum (s := univ) (fun g _ => le_min (k g) (j g))
  · intro g
    have r := single_le_sum (f := fun y => mass N t γ y - protectedMass N t * switched N γ y)
      (fun y _ => sub_nonneg.mpr (k y)) (mem_univ g)
    rw [sum_sub_distrib, ← mul_sum, t₂, t₁, mul_one] at r
    have s : switched N γ g ≤ 1 := by
      rw [← t₂]
      exact single_le_sum (fun y _ => sn y) (mem_univ g)
    rw [abs_le]
    constructor
    · linarith [mul_nonneg (sub_nonneg.mpr a) (sub_nonneg.mpr s), k g]
    · linarith [j g]

lemma half_legal (n : ℕ) : legal (fun _ : Vertex n => 1/2) := by
  intro v
  norm_num [Set.mem_Icc]

lemma gene_half (N : BinaryNetwork n X) (t : Vertex n → Vertex n → ℝ) :
    gene N t (fun _ => 1/2) = fun u => emittedTree N t u false := by
  funext w
  have e : tilt (fun _ : Vertex n => 1/2) w = w := by ext; simp [tilt]
  rw [gene,e]

lemma mass_half (N : BinaryNetwork n X) (t : Vertex n → Vertex n → ℝ) :
    mass N t (fun _ => 1/2) = topologyMass N t := by
  funext g
  simp only [mass, gene_half, topologyMass]

lemma switched_half (N : BinaryNetwork n X) :
    switched N (fun _ => 1/2) = switchMass N := by
  funext g
  have p (b : Reticulation N → Bool) :
      weight N (fun _ => 1/2) b = ((2 : ℝ) ^ Fintype.card (Reticulation N))⁻¹ := by
    have e : (1:ℝ) - 1/2 = 1/2 := by norm_num
    simp only [weight, e, ite_self]
    simp
  simp_rw [switched, p]
  rw [← sum_filter, sum_const, nsmul_eq_mul, switchMass, switchCount, div_eq_mul_inv]

end
end NetworkPrecision
