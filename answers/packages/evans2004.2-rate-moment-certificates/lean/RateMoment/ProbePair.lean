module

public import RateMoment.Mixtures

@[expose] public section

noncomputable section
open scoped Classical BigOperators

namespace RateMoment

open MeasureTheory Set Filter Topology

/-- `lem:bridge` At a fixed edge, any positive argument outside the observed nodes can vary. -/
theorem separating_pair (d : ℕ) (cap : Option ℝ)
    (hc : ∀ M : ℝ, cap = some M → 1 < M) {u x : ℝ}
    (hu : 2 < u) (hx : 0 < x) (ho : x ∉ range (nodes u)) :
    ∃ ρ ∈ lawClass d true cap, ∃ η ∈ lawClass d true cap,
      (∀ k ≤ d, lawMoment ρ k = lawMoment η k) ∧
      (∀ j, lawLaplace ρ (nodes u j) = lawLaplace η (nodes u j)) ∧
      lawLaplace ρ x < lawLaplace η x := by
  obtain ⟨M,hM,hbound⟩ := cap_with_slack hc
  let J := range (nodes u)
  let : Fintype J := (finite_range (nodes u)).fintype
  let v := fun (y : ℝ) (i : Option J) => i.elim y Subtype.val
  have hp : ∀ j, 0 < v x j := by
    rintro (_ | ⟨_,j,rfl⟩)
    · exact hx
    · exact nodes_positive hu j
  have hi : Function.Injective (v x) := by
    rintro (_ | i) (_ | j) he
    · rfl
    · exact (ho ((show x = j.val from he).symm ▸ j.property)).elim
    · exact (ho ((show i.val = x from he) ▸ i.property)).elim
    · exact congrArg some (Subtype.ext he)
  have hv : Continuous v := by
    apply continuous_pi
    rintro (_ | i)
    · exact continuous_id
    · exact continuous_const
  obtain ⟨μ,hμ,hμM,_,hl⟩ := transform_neighborhood d hM _ hp hi
  have ht := (hv.continuousAt (x := x)).eventually hl
  obtain ⟨δ,hδ,hnear⟩ := Metric.eventually_nhds_iff.mp ht
  let y := x + δ/2
  have hy : x < y := by dsimp [y]; linarith
  have hed : dist y x < δ := by
    rw [Real.dist_eq,abs_of_pos (sub_pos.mpr hy)]
    dsimp [y]
    linarith
  obtain ⟨ν,hν,hνM,_,_,hm,hv'⟩ := hnear hed
  have h1 := positive_supported μ hμ
  have h2 := positive_supported ν hν
  have hρ := atomic_lawClass d true μ hμ (fun B hb => hμM.le.trans (hbound B hb))
  have hη := atomic_lawClass d true ν hν (fun B hb => hνM.le.trans (hbound B hb))
  have he (i : Option J) :
      lawLaplace (atomic μ.weight μ.rate) (v x i) =
      lawLaplace (atomic ν.weight ν.rate) (v y i) := by
    rw [lawLaplace,lawLaplace,atomic_average _ _ h1,atomic_average _ _ h2]
    exact hv' i
  refine ⟨_,hρ,_,hη,?_,?_,?_⟩
  · intro k hk
    rw [lawMoment,lawMoment,atomic_average _ _ h1,atomic_average _ _ h2]
    exact hm k hk
  · exact fun j => he (some ⟨nodes u j,j,rfl⟩)
  · have hh : lawLaplace (atomic μ.weight μ.rate) x =
        lawLaplace (atomic ν.weight ν.rate) y := he none
    rw [hh]
    exact (law_laplace_strict hη.1) hx.le (hx.trans hy).le hy

/-- `lem:bridge` Two finite laws agreeing at the nodes for six can differ at eight. -/
theorem bridge_pair (d : ℕ) (cap : Option ℝ)
    (hc : ∀ M : ℝ, cap = some M → 1 < M) :
    ∃ ρ ∈ lawClass d true cap, ∃ η ∈ lawClass d true cap,
      (∀ k ≤ d, lawMoment ρ k = lawMoment η k) ∧
      (∀ j, lawLaplace ρ (nodes 6 j) = lawLaplace η (nodes 6 j)) ∧
      lawLaplace ρ 8 ≠ lawLaplace η 8 := by
  have hout : 8 ∉ range (nodes 6) := by
    rintro ⟨i,hi⟩
    fin_cases i <;> norm_num [nodes] at hi
  obtain ⟨ρ,hρ,η,hη,hm,hn,h8⟩ := separating_pair d cap hc (by norm_num) (by norm_num) hout
  exact ⟨ρ,hρ,η,hη,hm,hn,h8.ne⟩

end RateMoment
