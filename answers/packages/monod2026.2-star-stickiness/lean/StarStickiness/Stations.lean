module

public import StarStickiness.Contacts

@[expose] public noncomputable section

namespace StarStickinessDraft

open Finset Filter MeasureTheory
open scoped BigOperators Topology Classical

variable {E I X Ω : Type*} [Fintype E] [Nonempty E] [Fintype I] [Fintype X] [DecidableEq X] [MeasurableSpace Ω]

omit [Nonempty E] in
theorem largest_binding (C : Finset (Facet E)) (a : E) (weight : I → ℝ) (data : I → E → ℝ)
    (hw : ∀ i, 0 ≤ weight i) :
    ∃ z r, Best C a weight data z r ∧
      ∀ u s, Best C a weight data u s → (binding C data u s).card ≤ (binding C data z r).card := by
  have : Nonempty E := ⟨a⟩
  let J := (univ : Finset (Finset (Contact I E))).filter
    (fun T => ∃ u r, Best C a weight data u r ∧ binding C data u r = T)
  obtain ⟨u,s,h⟩ := best_exists C a weight data hw
  have hj : J.Nonempty := ⟨_,mem_filter.mpr ⟨mem_univ _,u,s,h,rfl⟩⟩
  obtain ⟨T,hT,hm⟩ := exists_max_image J card hj
  obtain ⟨z,r,hz,he⟩ := (mem_filter.mp hT).2
  rw [← he] at hm
  exact ⟨z,r,hz,fun v p hv => hm _ (mem_filter.mpr ⟨mem_univ _,v,p,hv,rfl⟩)⟩

omit [Nonempty E] in
theorem Best.extend [Nonempty I] {C : Finset (Facet E)} {a : E} {weight : I → ℝ}
    {data : I → E → ℝ} {z : E → ℝ} {r : I → ℝ} (h : Best C a weight data z r)
    {d : E → ℝ} (h0 : d a = 0) (hd : d ≠ 0)
    (hp : ∀ q ∈ binding C data z r, motion q d 0 = 0) :
    ∃ u, Best C a weight data u r ∧ (binding C data z r).card < (binding C data u r).card := by
  let J := (restrictions (I := I) C).filter fun q => motion q d 0 < 0
  have hj : J.Nonempty := by
    obtain ⟨i⟩ := ‹Nonempty I›
    obtain ⟨e,he⟩ : ∃ e, d e ≠ 0 := by
      by_contra! hn
      exact hd (funext hn)
    rcases he.lt_or_gt with hn|hn
    · exact ⟨.inr (i,a,e),mem_filter.mpr ⟨inr_mem_disjSum.mpr (mem_univ _),
        by simp only [motion,Pi.zero_apply,h0];linarith⟩⟩
    exact ⟨.inr (i,e,a),mem_filter.mpr ⟨inr_mem_disjSum.mpr (mem_univ _),
      by simp only [motion,Pi.zero_apply,h0];linarith⟩⟩
  let scale (q : Contact I E) := slack data q z r / -motion q d 0
  obtain ⟨q,hq,hl⟩ := exists_min_image J scale hj
  obtain ⟨hmem,hneg⟩ := mem_filter.mp hq
  have hpos : 0 < slack data q z r :=
    lt_of_le_of_ne (h.admissible q hmem) (fun he =>
      hneg.ne (hp q (mem_filter.mpr ⟨hmem,he.symm⟩)))
  let t := scale q
  have ht : 0 < t := div_pos hpos (neg_pos.mpr hneg)
  let u := along z d t
  have hs (p : Contact I E) : slack data p u r = slack data p z r + t * motion p d 0 := by
    have he : along r 0 t = r := by ext; simp [along]
    simpa only [he] using slack_line data p z d r 0 t
  have hu : feasible C data u r := by
    intro p hpm
    rw [hs]
    rcases lt_or_ge (motion p d 0) 0 with hn|hn
    · have hl' := (le_div_iff₀ (neg_pos.mpr hn)).mp (hl p (mem_filter.mpr ⟨hpm,hn⟩))
      dsimp only [t,scale] at hl' ⊢
      linarith
    exact add_nonneg (h.admissible _ hpm) (mul_nonneg ht.le hn)
  have hm : binding C data z r ⊆ binding C data u r := by
    intro p hpm
    refine mem_filter.mpr ⟨(mem_filter.mp hpm).1,?_⟩
    rw [hs,hp p hpm,(mem_filter.mp hpm).2,mul_zero,zero_add]
  refine ⟨u,⟨by simp [u,along,h.gauge,h0],hu,h.optimum⟩,
    card_lt_card ((ssubset_iff_of_subset hm).mpr
      ⟨q,mem_filter.mpr ⟨hmem,?_⟩,fun hq' => hpos.ne' (mem_filter.mp hq').2⟩)⟩
  rw [hs]
  have he : t * -motion q d 0 = slack data q z r := div_mul_cancel₀ _ (neg_pos.mpr hneg).ne'
  linarith

omit [Nonempty E] [Fintype E] in
theorem same_slack_radii {a : E} {weight : I → ℝ} {data : I → E → ℝ}
    {z u : E → ℝ} {r s : I → ℝ} {J : Finset (Contact I E)}
    (hw : ∀ i, 0 < weight i) (h : faceSystem a weight data J z r)
    (h' : faceSystem a weight data J u s) : s = r := by
  have hp (q) (hq : q ∈ J) : motion q (u-z) (s-r) = 0 := by
    rw [← slack_difference data,h.2.1 q hq,h'.2.1 q hq,sub_self]
  have hd : (u-z) a = 0 := by rw [Pi.sub_apply,h.1,h'.1,sub_self]
  have he : ∑ i, weight i * (s i-r i) ^ 2 = 0 := by
    have hh := congrArg₂ (· - ·) (h'.2.2 _ _ hd hp) (h.2.2 _ _ hd hp)
    rw [sub_self,← sum_sub_distrib] at hh
    apply Eq.trans _ hh
    refine sum_congr rfl fun i _ => ?_
    rw [Pi.sub_apply]
    ring
  ext i
  have hi := (sum_eq_zero_iff_of_nonneg
    (fun j _ => mul_nonneg (hw j).le (sq_nonneg _))).mp he i (mem_univ _)
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hi).resolve_left (hw i).ne'))

theorem Proofs.candidate_exists [Nonempty I] (C : Finset (Facet E)) (a : E) (weight : I → ℝ)
    (data : I → E → ℝ) (hw : ∀ i, 0 < weight i) :
    ∃ z ∈ candidates C a weight data, fits C z ∧ coneOptimal C weight data z := by
  obtain ⟨z,r,h,hm⟩ := largest_binding C a weight data (fun i => (hw i).le)
  refine ⟨z,⟨binding C data z r,filter_subset _ _,r,h.admissible,h.stationary,?_⟩,
    (feasible_iff.mp h.admissible).1,h.cone (fun i => (hw i).le)⟩
  intro u s h'
  have he := same_slack_radii hw h.stationary h'
  subst s
  refine ⟨?_,rfl⟩
  by_contra hn
  have hd : (u-z) a = 0 := by rw [Pi.sub_apply,h.gauge,h'.1,sub_self]
  have hp (q) (hq : q ∈ binding C data z r) : motion q (u-z) 0 = 0 := by
    have he := slack_difference data q u z r r
    rw [sub_self,h'.2.1 q hq,(mem_filter.mp hq).2,sub_self] at he
    exact he.symm
  obtain ⟨v,hv,hl⟩ := h.extend hd (fun hzero => hn (sub_eq_zero.mp hzero)) hp
  exact hl.not_ge (hm _ _ hv)

omit [Nonempty E] in
theorem Proofs.candidates_finite (C : Finset (Facet E)) (a : E) (weight : I → ℝ)
    (data : I → E → ℝ) : (candidates C a weight data).Finite := by
  let B (J : Finset (Contact I E)) := {z | basicPoint C a weight data J z}
  have hf : (⋃ J, B J).Finite := Set.finite_iUnion fun J => by
    apply Set.Subsingleton.finite
    rintro z ⟨_,r,_,h,_⟩ u ⟨_,s,_,_,h'⟩
    exact (h' z r h).1
  exact hf.subset fun _ ⟨J,h⟩ => Set.mem_iUnion.mpr ⟨J,h⟩

theorem finite_optimization [Nonempty I] (C : Finset (Facet E)) (a : E) (weight : I → ℝ)
    (data : I → E → ℝ) (hw : ∀ i, 0 < weight i) (v : E → ℝ) :
    coneOptimal C weight data v ↔ ∀ u ∈ candidates C a weight data,
      SampleLoss weight data v ≤ SampleLoss weight data u := by
  constructor
  · rintro h u ⟨_,_,_,hf,_⟩
    exact h _ (feasible_iff.mp hf).1
  intro h
  obtain ⟨z,hz,-,ho⟩ := Proofs.candidate_exists C a weight data hw
  exact fun u hu => (h _ hz).trans (ho u hu)

theorem Proofs.finite_fan [Nonempty I] (G : Fan E) (a : E) (weight : I → ℝ)
    (data : I → E → ℝ) (hw : ∀ i, 0 < weight i) (v : E → ℝ) :
    (∀ u, onFan G u → SampleLoss weight data v ≤ SampleLoss weight data u) ↔
      ∀ C ∈ G, ∀ u ∈ candidates C a weight data,
        SampleLoss weight data v ≤ SampleLoss weight data u := by
  constructor
  · intro h C hC
    exact (finite_optimization C a weight data hw v).mp fun u hu => h _ ⟨C,hC,hu⟩
  rintro h u ⟨C,hC,hu⟩
  exact (finite_optimization C a weight data hw v).mpr (h _ hC) u hu

theorem cone_radii (C : Finset (Facet E)) (weight : I → ℝ) (data : I → E → ℝ)
    (hw : ∀ i, 0 < weight i) {z u : E → ℝ} (hz : fits C z) (hu : fits C u)
    (ho : coneOptimal C weight data z) :
    SampleLoss weight data u = SampleLoss weight data z ↔
      ∀ i e f, (u e - data i e) - (u f - data i f) ≤ Radius (z-data i) := by
  constructor
  · intro he
    rcases (radius_nn (u-z)).eq_or_lt with h|h
    · intro i e f
      exact (diff_le (u-data i) e f).trans_eq (radius_agree h.symm _)
    obtain ⟨d,hd,ht,hl⟩ := finite_ray_bound weight data hz hu h
    have hs := (mul_nonneg h.le (along_necessary weight data ho ht hd.1)).trans hl
    intro i e f
    exact (diff_le (u-data i) e f).trans_eq (displacement_zeros weight data hw hs he i).1
  intro hr
  exact le_antisymm (loss_upper weight (fun i => (hw i).le)
    (feasible_iff.mpr ⟨hu,hr⟩)) (ho u hu)

theorem Proofs.fan_polyhedra [Nonempty I] (G : Fan E) (a : E) (weight : I → ℝ)
    (data : I → E → ℝ) (hw : ∀ i, 0 < weight i) (u : E → ℝ) :
    (onFan G u ∧ ∀ v, onFan G v → SampleLoss weight data u ≤ SampleLoss weight data v) ↔
      ∃ C ∈ G, fits C u ∧ ∃ z ∈ candidates C a weight data,
        (∀ D ∈ G, ∀ v ∈ candidates D a weight data,
          SampleLoss weight data z ≤ SampleLoss weight data v) ∧
        ∀ i e f, (u e-data i e)-(u f-data i f) ≤ Radius (z-data i) := by
  constructor
  · rintro ⟨⟨C,hC,hu⟩,ho⟩
    obtain ⟨z,hz,hf,h⟩ := Proofs.candidate_exists C a weight data hw
    have he := (ho z ⟨C,hC,hf⟩).antisymm (h u hu)
    exact ⟨_,hC,hu,z,hz,(Proofs.finite_fan G a weight data hw z).mp
      (fun _ hv => he.ge.trans (ho _ hv)),(cone_radii C weight data hw hf hu h).mp he⟩
  rintro ⟨C,hC,hu,z,_,h,hr⟩
  have hc : SampleLoss weight data u ≤ SampleLoss weight data z :=
    loss_upper weight (fun i => (hw i).le) (feasible_iff.mpr ⟨hu,hr⟩)
  exact ⟨⟨C,hC,hu⟩,fun v hv => hc.trans ((Proofs.finite_fan G a weight data hw z).mpr h v hv)⟩

end StarStickinessDraft
