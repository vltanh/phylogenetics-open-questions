module

public import GaussianBoundary.Consistency

@[expose] public section

noncomputable section
open scoped Topology BigOperators Matrix MatrixOrder
open Filter Matrix

namespace GaussianBoundary

variable {I E : Type*} [finiteI : Fintype I] [decI : DecidableEq I] [finiteE : Fintype E]

theorem clade_covariance_psd (clade : E → I → ℝ) {weight : E → ℝ}
    (hw : nonnegativeWeights weight) : (cladeCovariance clade weight).PosSemidef := by
  classical
  have hs (s : Finset E) : (∑ e ∈ s,
      weight e • Matrix.vecMulVec (clade e) (star (clade e))).PosSemidef := by
    induction s using Finset.induction_on with
    | empty => simpa using (Matrix.PosSemidef.zero : (0 : Matrix I I ℝ).PosSemidef)
    | @insert e s he ih =>
      rw [Finset.sum_insert he]
      exact ((Matrix.posSemidef_vecMulVec_self_star (clade e)).smul (hw e)).add ih
  convert hs Finset.univ using 1
  ext i j
  simp [cladeCovariance, Matrix.vecMulVec, mul_assoc]

theorem clade_trace (clade : E → I → ℝ) (weight : E → ℝ) :
    (cladeCovariance clade weight).trace =
      ∑ e, weight e * (∑ i, clade e i ^ 2) := by
  simp only [Matrix.trace, Matrix.diag, cladeCovariance]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- Every nonempty clade coefficient is bounded by the observed covariance trace. -/
theorem weight_le_trace (clade : E → I → ℝ)
    (hne : ∀ e, ∃ i, clade e i = 1) {weight : E → ℝ}
    (hw : nonnegativeWeights weight) (e : E) :
    weight e ≤ (cladeCovariance clade weight).trace := by
  classical
  obtain ⟨i, hi⟩ := hne e
  have hi_sum : (1 : ℝ) ≤ ∑ j, clade e j ^ 2 := by
    calc
      1 = clade e i ^ 2 := by rw [hi]; norm_num
      _ ≤ ∑ j, clade e j ^ 2 :=
        Finset.single_le_sum (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  rw [clade_trace]
  calc
    weight e ≤ weight e * (∑ i, clade e i ^ 2) := le_mul_of_one_le_right (hw e) hi_sum
    _ ≤ ∑ f, weight f * (∑ i, clade f i ^ 2) :=
      Finset.single_le_sum (fun f _ => mul_nonneg (hw f)
        (Finset.sum_nonneg (fun i _ => sq_nonneg _))) (Finset.mem_univ e)

theorem clade_covariance_continuous (clade : E → I → ℝ) :
    Continuous (cladeCovariance clade : (E → ℝ) → Matrix I I ℝ) := by
  apply continuous_matrix
  intro i j
  exact continuous_finsetSum _ (fun e _ =>
    ((continuous_apply e).mul continuous_const).mul continuous_const)

theorem clade_distance_identity (clade : E → I → ℝ) (weight : E → ℝ) (i j : I) :
    augmentedDistance (cladeCovariance clade weight) (some i) (some j) =
      ∑ e, weight e * (clade e i - clade e j) ^ 2 := by
  simp only [augmentedDistance, cladeCovariance, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro e _
  ring

theorem covariance_from_augmented_distance (C : Matrix I I ℝ) (i j : I) :
    (augmentedDistance C none (some i) + augmentedDistance C none (some j) -
      augmentedDistance C (some i) (some j)) / 2 = C i j := by
  simp only [augmentedDistance]
  ring

theorem augmented_distance_tendsto {C : ℕ → Matrix I I ℝ} {C₀ : Matrix I I ℝ}
    (hC : Tendsto C atTop (𝓝 C₀)) :
    Tendsto (fun n => augmentedDistance (C n)) atTop (𝓝 (augmentedDistance C₀)) := by
  have hcontinuous : Continuous (augmentedDistance : Matrix I I ℝ → Option I → Option I → ℝ) := by
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    cases i <;> cases j <;> simp only [augmentedDistance] <;> fun_prop
  exact (hcontinuous.tendsto C₀).comp hC

/-- The cone is closed even when zero internal edges and singular covariance limits occur. -/
theorem clade_cone_closed (clade : E → I → ℝ) (hne : ∀ e, ∃ i, clade e i = 1) :
    IsClosed {A : Matrix I I ℝ | ∃ weight, nonnegativeWeights weight ∧
      cladeCovariance clade weight = A} := by
  classical
  letI : FirstCountableTopology (Matrix I I ℝ) :=
    inferInstanceAs (FirstCountableTopology (I → I → ℝ))
  apply IsSeqClosed.isClosed
  intro A A₀ hA hlim
  choose weight hw heq using hA
  obtain ⟨b, hb⟩ := ((continuous_id.matrix_trace.tendsto A₀).comp hlim).bddAbove_range
  have hbox (n : ℕ) : weight n ∈ Set.Icc (0 : E → ℝ) (fun _ => b) := by
    refine ⟨hw n, fun e => ?_⟩
    have hh := weight_le_trace clade hne (hw n) e
    rw [heq n] at hh
    exact hh.trans (hb ⟨n, rfl⟩)
  obtain ⟨w, hwbox, φ, hφ, hwlim⟩ := isCompact_Icc.tendsto_subseq hbox
  refine ⟨w, hwbox.1, ?_⟩
  have hc := ((clade_covariance_continuous clade).tendsto w).comp hwlim
  have heq' : (fun n => cladeCovariance clade (weight (φ n))) = A ∘ φ := by
    funext n
    exact heq (φ n)
  change Tendsto (fun n => cladeCovariance clade (weight (φ n))) atTop
    (𝓝 (cladeCovariance clade w)) at hc
  rw [heq'] at hc
  exact tendsto_nhds_unique hc (hlim.comp hφ.tendsto_atTop)

theorem finite_clade_family_closed {T : Type*} [Finite T]
    (clade : T → E → I → ℝ) (hne : ∀ t e, ∃ i, clade t e i = 1) :
    IsClosed (⋃ t, {A : Matrix I I ℝ | ∃ weight, nonnegativeWeights weight ∧
      cladeCovariance (clade t) weight = A}) := by
  exact isClosed_iUnion_of_finite (fun t => clade_cone_closed (clade t) (hne t))

/-- Covariance convergence excludes every closed incompatible topology cone at once. -/
theorem eventual_topology {T : Type*} [Finite T] [DecidableEq T]
    (cone : T → Set (Matrix I I ℝ)) (hclosed : ∀ t, IsClosed (cone t))
    (t₀ : T) {C₀ : Matrix I I ℝ} (hidentify : ∀ t, t ≠ t₀ → C₀ ∉ cone t)
    (fit : ℕ → T) (C : ℕ → Matrix I I ℝ) (hfit : ∀ n, C n ∈ cone (fit n))
    (hlim : Tendsto C atTop (𝓝 C₀)) : ∀ᶠ n in atTop, fit n = t₀ := by
  let wrong := ⋃ t : {t : T // t ≠ t₀}, cone t.1
  have hc : IsClosed wrong := isClosed_iUnion_of_finite (fun t => hclosed t.1)
  have hnot : C₀ ∈ wrongᶜ := by
    intro h
    obtain ⟨t, ht⟩ := Set.mem_iUnion.mp h
    exact hidentify t.1 t.2 ht
  have hh := hlim.eventually (hc.isOpen_compl.mem_nhds hnot)
  filter_upwards [hh] with n hn
  by_contra hne
  exact hn (Set.mem_iUnion.mpr ⟨⟨fit n, hne⟩, hfit n⟩)

end GaussianBoundary
