module

public import ConfidenceNetworks.Maximum

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Filter
open scoped BigOperators ENNReal NNReal Topology
noncomputable section

namespace ConfidenceNetworks

variable {Ω : Type*} [MeasurableSpace Ω] {n p : ℕ}

variable {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem indep_condition {x y : Ω → ℝ} (mx : Measurable x) (my : Measurable y)
    (h : IndepFun x y μ) :
    μ.real {ω | x ω ≤ y ω} = ∫ ω, (μ.map x).real (Set.Iic (y ω)) ∂μ := by
  let E := {z : ℝ × ℝ | z.1 ≤ z.2}
  have me : MeasurableSet E := measurableSet_le measurable_fst measurable_snd
  have M : Measurable (fun t => (μ.map x) (Set.Iic t)) :=
    measurable_measure_prodMk_right me
  simp only [measureReal_def]
  rw [← integral_map my.aemeasurable M.ennreal_toReal.aestronglyMeasurable,
    integral_toReal M.aemeasurable (ae_of_all _ (fun _ => measure_lt_top _ _))]
  change (μ ((fun ω => (x ω, y ω)) ⁻¹' E)).toReal = _
  rw [← Measure.map_apply (mx.prodMk my) me, h.map_prod_eq_prod_map_map
    mx.aemeasurable my.aemeasurable, Measure.prod_apply_symm me]
  rfl

omit [IsProbabilityMeasure μ] in
theorem Sample.independent_cut {A : Type*} [MeasurableSpace A] {U : Ω → Fin n → A}
    (h : Sample μ U) (hn : 0 < n) {f g : A → ℝ} (mf : Measurable f) (mg : Measurable g)
    {k : ℕ} (hl : k < n) :
    IndepFun (fun ω => f (U ω (base hn))) (fun ω => cut (fun i => g (U ω i)) k) μ := by
  let b := base hn
  let J : Finset (Fin n) := {b}
  have hst : Disjoint J (peers n) := by simp [J, b, base, peers]
  let u (x : (i : J) → A) := f (x ⟨b, mem_singleton_self _⟩)
  let v (x : (i : peers n) → A) (i : Fin n) := if hi : i ∈ peers n then g (x ⟨i, hi⟩) else 0
  have mu : Measurable u := mf.comp (measurable_pi_apply _)
  have mv : Measurable v := by
    refine measurable_pi_iff.mpr fun i => ?_
    by_cases hi : i ∈ peers n
    · simp only [v, dite_eq_left hi]
      exact mg.comp (measurable_pi_apply _)
    · simp only [v, dite_eq_right hi]
      exact measurable_const
  have hv : Measurable (fun x => cut (v x) k) := (cut_measurable hl).comp mv
  have he : (fun ω => cut (fun i => g (U ω i)) k) =
      fun ω => cut (v fun i => U ω i.val) k := by
    funext ω
    exact cut_peers _ _ (fun i hi => by simp [v, hi]) k
  rw [he]
  exact (h.indep.indepFun_finset J _ hst h.row).comp mu hv

theorem Sample.accept_probability {U : Ω → Readings n p} (h : Sample μ U) (hn : 0 < n)
    {S : Finset (Fin p)} (hs : S.Nonempty) (j : Fin p) {k : Fin (n+1)} (hl : k.val < n) :
    μ.real {ω | accepts (fun b => peak S (U ω b)) (U ω (base hn) j) k} =
      ∫ ω, (μ.map fun v => U v (base hn) j).real
        (Set.Iic (cut (fun b => peak S (U ω b)) k.val)) ∂μ := by
  simp only [accepts, hl.not_ge, false_or]
  exact indep_condition ((measurable_pi_iff.mp (h.row (base hn)) j))
    ((cut_measurable hl).comp (h.apply (peak_measurable hs)).meas)
    (h.independent_cut hn (measurable_pi_apply j) (peak_measurable hs) hl)

theorem Sample.balance {U : Ω → Readings n p} (h : Sample μ U) (hn : 0 < n)
    {S : Finset (Fin p)} (hs : S.Nonempty) (i j : Fin p) (α : ℝ)
    (hsame : (μ.map fun ω => U ω (base hn) i) = (μ.map fun ω => U ω (base hn) j)) :
    probability μ α n (fun ω k => accepts (fun b => peak S (U ω b)) (U ω (base hn) i) k) =
    probability μ α n (fun ω k => accepts (fun b => peak S (U ω b)) (U ω (base hn) j) k) := by
  refine sum_congr rfl fun k _ => congrArg (rankMass α k * ·) ?_
  rcases lt_or_ge k.val n with hl | hl
  · change μ.real _ = μ.real _
    rw [h.accept_probability hn hs i hl, h.accept_probability hn hs j hl, hsame]
  · simp only [accepts, hl, true_or]

end ConfidenceNetworks
