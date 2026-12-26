module
public import AlignmentMargins.Concentration

@[expose] public section

open AlignmentMargins Finset Filter
namespace AlignmentMarginsProof

open ProbabilityTheory MeasureTheory

lemma model_corr_symm {n : ℕ} (M : Model n) (i j : Fin n) :
    corr M i j = corr M j i := by
  unfold corr
  apply prod_congr rfl
  intro v _
  simp only [ne_comm (a := (i ∈ splitSide M v))]

lemma empirical_masses {n q L : ℕ} (hq : 2 ≤ q) (M : Model n)
    (S : Set (Fin L → Fin n → Fin q)) [DecidablePred (· ∈ S)] :
    (Measure.pi (fun _ : Fin L => (sitePMF hq M).toMeasure)).real S =
      ∑ data : Fin L → Fin n → Fin q,
        if data ∈ S then ∏ k, siteMass M (data k) else 0 := by
  rw [← integral_indicator_one (Set.to_countable S).measurableSet,
    integral_fintype Integrable.of_finite]
  apply sum_congr rfl
  intro data _
  rw [Measure.real_def,dataset_mass,ENNReal.toReal_ofReal (prod_nonneg
    (fun i _ => model_nonneg hq M (data i))),Set.indicator_apply]
  simp

/-- `thm:predict` Simultaneous finite-sample coverage for a gapless reference. -/
lemma simultaneous_reference_hoeffding (n q L : ℕ) (hn : 4 ≤ n) (hq : 2 ≤ q)
    (hL : 0 < L) (M : Model n) (delta : ℝ) (hdelta : 0 < delta) (hdelta' : delta < 1) :
    1 - delta ≤
      ∑ data : Fin L → Fin n → Fin q,
        (if ∀ i j : Fin n, i ≠ j →
          |((Finset.univ.filter fun k : Fin L => data k i ≠ data k j).card : ℝ) / L -
            ((q - 1 : ℝ) / q) * (1 - corr M i j)|
            ≤ Real.sqrt (Real.log (((2 * (n.choose 2) : ℕ) : ℝ) / delta) / (2 * L))
        then ∏ k : Fin L, siteMass M (data k) else 0) := by
  let ν := (sitePMF hq M).toMeasure
  let μ := Measure.pi (fun _ : Fin L => ν)
  let P := univ.filter (fun v : Fin n × Fin n => v.1 < v.2)
  let c := n.choose 2
  have hc : 0 < c := Nat.choose_pos (by omega)
  have hcard : Fintype.card P = c := by
    rw [Fintype.card_coe]
    simp [P,Fintype.card_product_filter_lt,c]
  let radius := Real.sqrt (Real.log (((2*c:ℕ):ℝ)/delta)/(2*L))
  let p := fun (i j : Fin n) => ((q - 1 : ℝ) / q) * (1 - corr M i j)
  let event := fun (i j : Fin n) => {data : Fin L → Fin n → Fin q |
      radius < |((∑ k, mismatchBit i j (data k)) / L - p i j)|}
  have hs (i j : Fin n) : μ.real (event i j) ≤ delta / c := by
    let f := mismatchBit (q := q) i j
    have hf := measurable_of_countable f
    let X := fun (k : Fin L) (d : Fin L → Fin n → Fin q) => f (d k)
    have hi : iIndepFun X μ := iIndepFun_pi (X := fun _ => f) (fun _ => hf.aemeasurable)
    have hb (k : Fin L) : ∀ᵐ d ∂μ, X k d ∈ Set.Icc (0:ℝ) 1 := by
      filter_upwards with d
      unfold X f mismatchBit
      split <;> simp
    have hp (k : Fin L) : (∫ d, X k d ∂μ) = p i j := by
      have he := measurePreserving_eval (fun _ : Fin L => ν) k
      show (∫ d, f (Function.eval k d) ∂μ) = _
      rw [← integral_map he.measurable.aemeasurable hf.aestronglyMeasurable,
        he.map_eq,site_integral,mismatch_moment hq]
    exact bounded_pair_noise hL hc hdelta hdelta' _ X hi
      (fun k => (measurable_of_countable (X k)).aemeasurable) hb hp
  let S := {d : Fin L → Fin n → Fin q | ∀ i j : Fin n, i ≠ j →
    |(∑ k, mismatchBit i j (d k))/L - p i j| ≤ radius}
  have he : μ.real Sᶜ ≤ delta := by
    have h := union_estimate (μ := μ) (fun v : P => event v.val.1 v.val.2)
      (delta / c) (fun _ => hs _ _)
    rw [hcard,mul_div_cancel₀ delta (by positivity : (c:ℝ) ≠ 0)] at h
    apply le_trans _ h
    refine measureReal_mono ?_
    intro d hd
    simp only [S,Set.mem_compl_iff,Set.mem_ofPred_eq] at hd
    push Not at hd
    obtain ⟨i,j,hij,hij'⟩ := hd
    rcases lt_or_gt_of_ne hij with hlt|hlt
    · exact ⟨⟨(i,j),mem_filter.mpr ⟨mem_univ _,hlt⟩⟩,hij'⟩
    refine ⟨⟨(j,i),mem_filter.mpr ⟨mem_univ _,hlt⟩⟩,?_⟩
    change d ∈ event j i
    simpa only [event,Set.mem_ofPred_eq,p,model_corr_symm M j i,mismatchBit,
      ne_comm (a := d _ j)] using hij'
  rw [probReal_compl_eq_one_sub (Set.to_countable _).measurableSet] at he
  have h : 1 - delta ≤ μ.real S := by linarith
  classical
  rw [empirical_masses] at h
  simpa only [S,Set.mem_ofPred_eq,mismatchBit,sum_boole,p,radius,c] using h

end AlignmentMarginsProof
