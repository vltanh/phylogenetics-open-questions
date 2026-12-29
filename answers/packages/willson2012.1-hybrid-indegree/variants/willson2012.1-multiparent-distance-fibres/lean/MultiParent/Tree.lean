module

public import MultiParent.Design
public import MultiParent.Cherry
public import MultiParent.Boundary

@[expose] public section
namespace MultiParent

noncomputable section

open scoped BigOperators

variable {I : Type*} [Fintype I] [DecidableEq I]

theorem design_graft (K : Core I) (a b p : I → ℝ) (c : ℝ) (i j : I) :
    design (attachmentData p (graft K a b c)) b i j =
      row K i (K.height i + a i) j := by
  by_cases hij : i = j
  · subst j
    simp [design, attachmentData, graft, row]
  · simp only [design, attachmentData, graft, row, overlap, ite_eq_right hij,
      ite_eq_right (Ne.symm hij)]
    ring

theorem signed_row (K : Core I) (hk : TreeCore K) (a b p : I → ℝ) (c : ℝ)
    (ha : ∀ i, 0 < a i) (z : I → ℝ) (hs : (∑ i, z i) = 0) (hz : ∃ i, 0 < z i) :
    ∃ i, 0 < z i ∧ 0 < ∑ j, design (attachmentData p (graft K a b c)) b i j * z j := by
  obtain ⟨k,hk'⟩ := hz
  obtain ⟨i,hi,hzi,h⟩ := supporting_leaf K hk Finset.univ z hs.ge
    ⟨k,Finset.mem_univ k,hk'⟩
  have h0 := h (K.height i) (hk.metric.depth i) (fun j _ _ => overlap_le K hk i j)
  refine ⟨i,hzi,?_⟩
  simp_rw [design_graft]
  rw [diagonal_shift K _ i hi z (K.height i) _,add_sub_cancel_left]
  exact add_pos_of_nonneg_of_pos h0 (mul_pos (ha i) hzi)

theorem tree_calibration (K : Core I) (hk : TreeCore K)
    (C : Finset I) (a b p : I → ℝ) (c : ℝ)
    (ha : ∀ i, 0 < a i) (hp : Calibration (attachmentData p (graft K a b c)) C b p)
    (hc : (Finset.univ \ C).card ≤ 1) (q : I → ℝ)
    (hq : Calibration (attachmentData p (graft K a b c)) C b q) : q = p := by
  by_contra hn
  have hs := hp.sum.trans hq.sum.symm
  obtain ⟨u,hu⟩ := increase_exists p q hs (Ne.symm hn)
  obtain ⟨v,hv⟩ := increase_exists q p hs.symm hn
  obtain ⟨i,hi,hpi⟩ := signed_row K hk a b p c ha (fun j => q j - p j)
    (by rw [Finset.sum_sub_distrib,hs,sub_self]) ⟨u,sub_pos.mpr hu⟩
  obtain ⟨j,hj,hpj⟩ := signed_row K hk a b p c ha (fun j => p j - q j)
    (by rw [Finset.sum_sub_distrib,hs,sub_self]) ⟨v,sub_pos.mpr hv⟩
  have hni : i ∉ C := fun h => hpi.ne' (((design_calibration _ _ _ _ _ hp).mp hq).2 i h)
  have hnj : j ∉ C := fun h => hpj.ne' (((design_calibration _ _ _ _ _ hq).mp hp).2 j h)
  have he := Finset.card_le_one.mp hc i (by simp [hni]) j (by simp [hnj])
  subst j
  linarith

theorem graft_sampling_required (K : Core I) (C : Finset I) (a b p : I → ℝ) (c : ℝ)
    (hp : PositiveGraft C b p a b c) (hu : UniqueGraft K C a b p c) :
    (Finset.univ \ C).card ≤ 1 := by
  have h := (graft_identifiable _ K C b a b p c rfl hp).mp hu
  apply Finset.card_le_one.mpr
  intro u hu v hv
  by_contra hne
  obtain ⟨q,hq,hn⟩ := incomplete_calibration _ _ _ _
    (graft_interior K a b p c C b hp).calibration u v
    (Finset.mem_sdiff.mp hu).2 (Finset.mem_sdiff.mp hv).2 hne
  exact hn (h q hq)

theorem tree_sampling (K : Core I) (hk : TreeCore K) (C : Finset I) (a b p : I → ℝ)
    (c : ℝ) (hp : PositiveGraft C b p a b c) :
    UniqueGraft K C a b p c ↔ (Finset.univ \ C).card ≤ 1 := by
  refine ⟨graft_sampling_required K C a b p c hp,?_⟩
  intro hc
  exact (graft_identifiable _ K C b a b p c rfl hp).mpr
    (tree_calibration K hk C a b p c hp.arm (graft_interior K a b p c C b hp).calibration hc)

/-- With a tree core and positive terminal lengths at the true point, the same
sampling rule holds even against arbitrary pseudometric competitors. -/
theorem tree_witness_sampling (K : Core I) (hk : TreeCore K) (C : Finset I)
    (a b p : I → ℝ) (c : ℝ) (hp : PositiveGraft C b p a b c)
    (d : {i // i ∈ C} → ℝ) :
    (∀ (q : I → ℝ) (N : AttachmentParameters I) (e : {i // i ∈ C} → ℝ),
      Law q → MetricScaffold N → witnessData p (graft K a b c) d = witnessData q N e →
        q = p ∧ N = graft K a b c ∧ e = d) ↔ (Finset.univ \ C).card ≤ 1 := by
  constructor
  · intro hu
    apply graft_sampling_required K C a b p c hp
    intro q x y f hv he
    have hm := graft_metric K hk.metric x y f (fun i => (hv.arm i).le)
      (fun i => (hv.pendant i).le) hv.child.le
    have hw := (witness_observations p q _ _ (graft_diagonal K a b c) hm.diag d d).mpr
      ⟨he.symm, fun i hi => (hv.marked i hi).symm, rfl⟩
    obtain ⟨hq,hN,_⟩ := hu _ _ _ hv.law hm hw
    refine ⟨hq,?_,congrArg AttachmentParameters.pendant hN,congrArg AttachmentParameters.child hN⟩
    funext i
    exact add_left_cancel (show K.height i + x i = K.height i + a i from
      congrFun (congrArg AttachmentParameters.depth hN) i)
  · intro hc q N e hq hn he
    have hd := graft_diagonal K a b c
    obtain ⟨hdata,hb,hw⟩ := (witness_observations _ _ _ _ hd hn.diag _ _).mp he
    have hf : Feasible (attachmentData p (graft K a b c)) C b q := by
      rw [hdata]
      exact feasible_of_metric N hn q hq C b (fun i hi => (hb i hi).symm)
    obtain rfl := tree_calibration K hk C a b p c hp.arm
      (graft_interior K a b p c C b hp).calibration hc q ⟨hf.law.sum,hf.marked⟩
    exact ⟨rfl, scaffold_identifiable _ hq.sum (fun i => (hq.pos i).ne') _ _ hn.diag hd
      hdata.symm, hw.symm⟩

end

end MultiParent
