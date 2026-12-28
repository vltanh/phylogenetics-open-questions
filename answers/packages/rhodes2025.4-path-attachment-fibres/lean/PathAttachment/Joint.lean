module

public import PathAttachment.Spectrum

@[expose] public section

noncomputable section

namespace PathAttachment

def gapLeft {ι : Type*} [Fintype ι] (A : ι → Atom) (j : ℕ) : ℝ :=
  ∑ i, if (A i).edge = j then (A i).left else 0

def gapRight {ι : Type*} [Fintype ι] (A : ι → Atom) (j : ℕ) : ℝ :=
  ∑ i, if (A i).edge = j then (A i).right else 0

def levelMass (t f : ℕ → ℝ) (j : ℕ) := (1 + rawSlope t f j) / 2

def occupied (n : ℕ) (q : ℕ → ℝ) :=
  (Finset.range n).filter (fun j => q j < q (j+1))

def JointValid (n : ℕ) (t f q : ℕ → ℝ) : Prop :=
  0 < decodedStem n t f ∧ q 0 = 0 ∧ q n = 1 ∧
    ∀ j < n, (q j < levelMass t f j ∧ levelMass t f j < q (j+1)) ∨
              (q j = levelMass t f j ∧ levelMass t f j = q (j+1))

def gapLaw (n : ℕ) (t f q : ℕ → ℝ) (j : occupied n q) : Atom :=
  ⟨j.val, levelMass t f j.val - q j.val, q (j.val+1) - levelMass t f j.val⟩

lemma gap_identities {ι : Type*} [Fintype ι] (A : ι → Atom) (j : ℕ) :
    «prefix» A j = quartet A j + gapLeft A j ∧
    quartet A (j+1) = «prefix» A j + gapRight A j := by
  unfold «prefix» quartet gapLeft gapRight
  constructor <;> rw [← Finset.sum_add_distrib] <;>
    refine Finset.sum_congr rfl (fun i _ => ?_) <;>
    unfold Atom.prefix Atom.weight <;> split_ifs <;> first | omega | ring

lemma quartet_end {ι : Type*} [Fintype ι] (n : ℕ) (A : ι → Atom) (h : Valid n A) :
    quartet A n = weight A := by
  unfold quartet weight
  exact Finset.sum_congr rfl (fun i _ => ite_eq_left (h i).2)

/-- Per-gap endpoint masses are determined by profiles and quartet probabilities. -/
theorem gap_inverse {ι : Type*} [Fintype ι] (t : ℕ → ℝ) (ht : StrictMono t)
    (c : ℝ) (A : ι → Atom) (hw : weight A = 1) (j : ℕ) :
    gapLeft A j = levelMass t (profile t c A) j - quartet A j ∧
    gapRight A j = quartet A (j+1) - levelMass t (profile t c A) j := by
  obtain ⟨a,b⟩ := gap_identities A j
  change gapLeft A j = (1+slope t c A j)/2 - quartet A j ∧
      gapRight A j = quartet A (j+1) - (1+slope t c A j)/2
  rw [slope_formula t ht, hw]
  constructor <;> linarith

lemma edge_test {ι : Type*} [Fintype ι] (n : ℕ) (A : ι → Atom)
    (h : Valid n A) (j : ℕ) :
    (0 < gapLeft A j ∧ 0 < gapRight A j) ∧ (∃ i, (A i).edge = j) ∨
    gapLeft A j = 0 ∧ gapRight A j = 0 := by
  by_cases he : ∃ i, (A i).edge = j
  · refine Or.inl ⟨⟨?_,?_⟩,he⟩
    · unfold gapLeft
      apply (Finset.sum_pos_iff_of_nonneg (fun i _ => ?_)).mpr
      · obtain ⟨i,hi⟩ := he
        exact ⟨i,Finset.mem_univ _,by simpa [hi] using (h i).1.1⟩
      · split <;> first | exact (h i).1.1.le | exact le_rfl
    · unfold gapRight
      apply (Finset.sum_pos_iff_of_nonneg (fun i _ => ?_)).mpr
      · obtain ⟨i,hi⟩ := he
        exact ⟨i,Finset.mem_univ _,by simpa [hi] using (h i).1.2⟩
      · split <;> first | exact (h i).1.2.le | exact le_rfl
  · have h0 : ∀ i, (A i).edge ≠ j := fun i hi => he ⟨i,hi⟩
    exact Or.inr (by simp [gapLeft,gapRight,h0])

lemma routed_quartet {n r : ℕ} {t f : ℕ → ℝ} (W : NetworkWitness n t f r)
    (j : ℕ) : quartet (routeAtom W.program W.sink t W.sourceEdge W.sourcePoint) j =
      W.leftOf j := by
  let R := dagRoute W.program W.sink
  have hv : R.Valid := dag_route_valid W.program W.valid W.sink
  have hw (s : R.sites) : (routeAtom W.program W.sink t W.sourceEdge W.sourcePoint s).weight =
      R.mass s.val := by
    have hs := dag_route_sites_source W.program W.sink s.val s.property
    exact (physicalAtom_spec t (W.sourceEdge s.val) _ (W.sourcePoint s.val)
      ((route_mass_pos_iff R hv s.val).mpr s.property)
      (W.source_left s.val hs) (W.source_right s.val hs)).2.1
  unfold NetworkWitness.leftOf quartet
  simp_rw [hw]
  simpa only [routeAtom,physicalAtom, mul_ite, mul_one, mul_zero] using! route_sum_sites R hv
    (fun s => if W.sourceEdge s < j then 1 else 0)

theorem joint_necessary {n r : ℕ} (hn : 0 < n) (t f q : ℕ → ℝ)
    (ht : StrictMono t) (h : JointRealizes n t f q r) :
    JointValid n t f q ∧ (occupied n q).card - 1 ≤ r := by
  obtain ⟨W,hq⟩ := h
  let R := dagRoute W.program W.sink
  let A := routeAtom W.program W.sink t W.sourceEdge W.sourcePoint
  obtain ⟨ha,hw,hp⟩ := dag_attachment_law W.program W.valid W.sink t ht n
    W.sourceEdge W.sourcePoint W.source_bound W.source_left W.source_right
  have hquart (j : ℕ) (hj : j ≤ n) : quartet A j = q j :=
    (routed_quartet W j).trans (hq j hj)
  have hm (j : ℕ) (hj : j < n) :
      gapLeft A j = levelMass t f j - q j ∧
      gapRight A j = q (j+1) - levelMass t f j := by
    have a := gap_inverse t ht R.meanLength A hw j
    have he (i : ℕ) (hi : i ≤ n) : profile t R.meanLength A i = f i :=
      (hp i).trans (W.observation i hi)
    unfold levelMass rawSlope at *
    rw [he j hj.le,he (j+1) hj,hquart j hj.le,hquart (j+1) hj] at a
    exact a
  constructor
  · refine ⟨(network_witness_necessary hn t f ht W).2.2,?_,?_,?_⟩
    · rw [← hquart 0 (Nat.zero_le _)]
      simp [quartet]
    · rw [← hquart n le_rfl, quartet_end n A ha]
      exact hw
    · intro j hj
      obtain ⟨a,b⟩ := hm j hj
      rcases edge_test n A ha j with ⟨⟨u,v⟩,_⟩|⟨u,v⟩
      · left; constructor <;> linarith
      · right; constructor <;> linarith
  · have hs : occupied n q ⊆ Finset.univ.image (fun i : R.sites => (A i).edge) := by
      intro j hj
      obtain ⟨hmem,hlt⟩ := Finset.mem_filter.mp hj
      obtain ⟨a,b⟩ := hm j (Finset.mem_range.mp hmem)
      rcases edge_test n A ha j with ⟨_,i,hi⟩|⟨u,v⟩
      · exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _, hi⟩
      · linarith
    have hsize := (Finset.card_le_card hs).trans Finset.card_image_le
    simp only [Finset.card_univ, Fintype.card_coe] at hsize
    have hg : R.sites.card - 1 ≤ r :=
      (graph_reticulation_lower_for_route W.program W.role W.source_role W.binary
        W.unique_sink W.sink).trans_eq W.reticulations
    omega

lemma gapLaw_edge {n : ℕ} {t f q : ℕ → ℝ} (ok : JointValid n t f q)
    (i : occupied n q) :
    i.val < n ∧ q i.val < levelMass t f i.val ∧ levelMass t f i.val < q (i.val+1) := by
  have hi := Finset.mem_filter.mp i.property
  have hj := Finset.mem_range.mp hi.1
  refine ⟨hj,?_⟩
  rcases ok.2.2.2 i.val hj with h|⟨a,b⟩
  · exact h
  · exact False.elim (hi.2.ne (a.trans b))

lemma gapLaw_sums {n : ℕ} {t f q : ℕ → ℝ} (ok : JointValid n t f q)
    (j : ℕ) (hj : j < n) :
    gapLeft (gapLaw n t f q) j = levelMass t f j - q j ∧
    gapRight (gapLaw n t f q) j = q (j+1) - levelMass t f j := by
  by_cases hm : j ∈ occupied n q
  · let a : occupied n q := ⟨j,hm⟩
    have test (v : occupied n q → ℝ) :
        (∑ i : occupied n q, if i.val = j then v i else 0) = v a := by
      have hh (i : occupied n q) : i.val = j ↔ i = a := ⟨fun h => Subtype.ext h,fun h => h ▸ rfl⟩
      simp [hh]
    exact ⟨test (fun i => (gapLaw n t f q i).left),
           test (fun i => (gapLaw n t f q i).right)⟩
  · have h0 (i : occupied n q) : i.val ≠ j := fun h => hm (h ▸ i.property)
    rcases ok.2.2.2 j hj with ⟨a,b⟩|⟨a,b⟩
    · exact False.elim (hm (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj,a.trans b⟩))
    · simp [gapLeft,gapRight,gapLaw,h0,a,b]

theorem gap_reconstruct {n : ℕ} (t f q : ℕ → ℝ)
    (ht : StrictMono t) (ok : JointValid n t f q) :
    let A := gapLaw n t f q
    Valid n A ∧ weight A = 1 ∧ Function.Injective (fun i => (A i).edge) ∧
      (∀ j ≤ n, profile t (decodedStem n t f) A j = f j) ∧
      ∀ j ≤ n, quartet A j = q j := by
  let A := gapLaw n t f q
  have ha : Valid n A := by
    intro i
    obtain ⟨a,b,c⟩ := gapLaw_edge ok i
    exact ⟨⟨sub_pos.mpr b,sub_pos.mpr c⟩,a⟩
  have hq : ∀ j ≤ n, quartet A j = q j := by
    intro j hj
    induction j with
    | zero => simp [quartet,ok.2.1]
    | succ j ih =>
      obtain ⟨u,v⟩ := gapLaw_sums ok j hj
      obtain ⟨a,b⟩ := gap_identities A j
      dsimp only [A] at *
      linarith [ih (by omega)]
  have hp (j : ℕ) (hj : j < n) : «prefix» A j = levelMass t f j := by
    rw [(gap_identities A j).1,hq j hj.le,(gapLaw_sums ok j hj).1]
    ring
  have hw : weight A = 1 := (quartet_end n A ha).symm.trans ((hq n le_rfl).trans ok.2.2.1)
  refine ⟨ha,hw,fun _ _ h => Subtype.ext h,?_,hq⟩
  let c := decodedStem n t f
  have diff (j : ℕ) (hj : j < n) :
      profile t c A (j+1) - profile t c A j = f (j+1) - f j := by
    have eq : slope t c A j = rawSlope t f j := by
      rw [slope_formula t ht,hw,hp j hj,levelMass]
      ring
    have nz := (sub_pos.mpr (ht (show j < j+1 from Nat.lt_succ_self j))).ne'
    exact (div_left_inj₀ nz).mp eq
  have const (j : ℕ) (hj : j ≤ n) :
      profile t c A j - f j = profile t c A 0 - f 0 := by
    induction j with
    | zero => rfl
    | succ j ih => linarith [diff j hj,ih (by omega)]
  have hc := recover_stem t ht c A n (fun i => (ha i).2) hw
  have hc' : c = (f 0 + f n - (t n - t 0))/2 := rfl
  intro i hi
  change profile t c A i = f i
  linarith [const i hi,const n le_rfl]

theorem refined_quartet {ι : Type*} [Fintype ι] [DecidableEq ι] (A : ι → Atom)
    (i : ι) (m : ℕ) (hm : 0 < m) (j : ℕ) :
    quartet (refinedAtoms A i m) j = quartet A j := by
  have same : quartet (splitAtom (A i) m) j =
      if (A i).edge < j then (A i).weight else 0 := by
    unfold quartet
    by_cases h : (A i).edge < j
    · simp_rw [show ∀ a : Fin m, (splitAtom (A i) m a).edge = (A i).edge from fun _ => rfl,
        ite_eq_left h]
      unfold Atom.weight
      rw [Finset.sum_add_distrib, split_left_sum _ m hm, split_right_sum _ m hm]
    · simp [splitAtom,h]
  unfold quartet refinedAtoms
  rw [Fintype.sum_sum_type]
  change (∑ a : {a : ι // a ≠ i}, if (A a.val).edge < j then (A a.val).weight else 0) +
    quartet (splitAtom (A i) m) j = _
  rw [same,add_comm]
  exact (Fintype.sum_eq_add_sum_subtype_ne
    (fun a => if (A a).edge < j then (A a).weight else 0) i).symm

/-- Exact positive binary realizations for raw distances and displayed quartet data. -/
theorem joint_spectrum {n : ℕ} (hn : 0 < n) (t f q : ℕ → ℝ)
    (ht : StrictMono t) (r : ℕ) :
    JointRealizes n t f q r ↔ JointValid n t f q ∧ (occupied n q).card - 1 ≤ r := by
  classical
  refine ⟨joint_necessary hn t f q ht,?_⟩
  rintro ⟨ok,hr⟩
  let A := gapLaw n t f q
  obtain ⟨ha,hw,he,hp,hq⟩ := gap_reconstruct t f q ht ok
  let i : occupied n q := Classical.choice (normalized_law_nonempty A hw)
  have hK : 0 < (occupied n q).card := by
    simpa only [Fintype.card_coe] using normalized_law_card_pos A hw
  let m := r + 2 - (occupied n q).card
  have hm : 0 < m := by dsimp [m]; omega
  have hv := refined_valid n A ha i m hm
  have hw' : weight (refinedAtoms A i m) = 1 := (refined_weight n A ha i m hm).trans hw
  have hi := refined_sites_injective A (fun j => (ha j).1) he i m hm t ht
  have H := joint_ladder_realizes n t ht (decodedStem n t f) ok.1
    (refinedAtoms A i m) hv hw' hi
  have hcount : Fintype.card (RefinedIndex i m) - 1 = r := by
    rw [refined_card,Fintype.card_coe]
    dsimp [m]
    omega
  rw [hcount] at H
  obtain ⟨W,hW⟩ := H
  have hf (j : ℕ) (hj : j ≤ n) :
      profile t (decodedStem n t f) (refinedAtoms A i m) j = f j :=
    (refined_same_profile n t _ A ha i m hm j).trans (hp j hj)
  refine ⟨W.reprofile f hf,?_⟩
  intro j hj
  exact (hW j hj).trans ((refined_quartet A i m hm j).trans (hq j hj))

/-- The common stem and the two weighted endpoint totals in each gap are complete. -/
theorem joint_fibre {ι κ : Type*} [Fintype ι] [Fintype κ]
    (n : ℕ) (t : ℕ → ℝ) (ht : StrictMono t) (c d : ℝ)
    (A : ι → Atom) (B : κ → Atom) (ha : Valid n A) (hb : Valid n B)
    (wa : weight A = 1) (wb : weight B = 1) :
    ((∀ j ≤ n, profile t c A j = profile t d B j) ∧
     ∀ j ≤ n, quartet A j = quartet B j) ↔
    c = d ∧ ∀ j < n, gapLeft A j = gapLeft B j ∧ gapRight A j = gapRight B j := by
  have ac := recover_stem t ht c A n (fun i => (ha i).2) wa
  have bc := recover_stem t ht d B n (fun i => (hb i).2) wb
  constructor
  · rintro ⟨e,q⟩
    constructor
    · rw [ac,bc,e 0 (by omega),e n le_rfl]
    · intro j hj
      obtain ⟨u,v⟩ := gap_inverse t ht c A wa j
      obtain ⟨s,r⟩ := gap_inverse t ht d B wb j
      unfold levelMass rawSlope at u v
      rw [e j hj.le,e (j+1) hj,q j hj.le] at u
      rw [e j hj.le,e (j+1) hj,q (j+1) hj] at v
      exact ⟨u.trans s.symm,v.trans r.symm⟩
  · rintro ⟨e,g⟩
    have q (j : ℕ) (hj : j ≤ n) : quartet A j = quartet B j := by
      induction j with
      | zero => simp [quartet]
      | succ j ih =>
        rw [(gap_identities A j).2,(gap_identities B j).2,(gap_identities A j).1,
          (gap_identities B j).1,(g j hj).1,(g j hj).2,ih (by omega)]
    have eq (j : ℕ) (hj : j ≤ n) :
        profile t c A j - profile t d B j = profile t c A 0 - profile t d B 0 := by
      induction j with
      | zero => rfl
      | succ j ih =>
        have u : slope t c A j = slope t d B j := by
          rw [slope_formula t ht,slope_formula t ht,wa,wb,(gap_identities A j).1,
            (gap_identities B j).1,(g j hj).1,q j (by omega)]
        have x : profile t c A (j+1) - profile t c A j =
            profile t d B (j+1) - profile t d B j :=
          (div_left_inj₀ (sub_pos.mpr (ht (show j < j+1 from Nat.lt_succ_self j))).ne').mp u
        linarith [ih (by omega)]
    refine ⟨fun j hj => ?_,q⟩
    linarith [eq j hj,eq n le_rfl]

theorem gap_stability (t f g q u : ℕ → ℝ) (ht : StrictMono t) (j : ℕ)
    (ε δ : ℝ) (a : |f j - g j| ≤ ε) (b : |f (j+1) - g (j+1)| ≤ ε)
    (p : |q j - u j| ≤ δ) (r : |q (j+1) - u (j+1)| ≤ δ) :
    let E := ε / (t (j+1) - t j) + δ
    |(levelMass t f j - q j) - (levelMass t g j - u j)| ≤ E ∧
    |(q (j+1) - levelMass t f j) - (u (j+1) - levelMass t g j)| ≤ E := by
  have h : 0 < t (j+1) - t j := sub_pos.mpr (ht (Nat.lt_succ_self _))
  rw [abs_le] at a b p r
  have m : |levelMass t f j - levelMass t g j| ≤ ε / (t (j+1) - t j) := by
    unfold levelMass rawSlope
    rw [abs_le]
    constructor <;> field_simp <;> linarith
  rw [abs_le] at m
  dsimp only
  constructor <;> rw [abs_le] <;> constructor <;> linarith

theorem gap_selection (q u : ℕ → ℝ) (j : ℕ) (δ : ℝ)
    (p : |q j - u j| ≤ δ) (r : |q (j+1) - u (j+1)| ≤ δ)
    (sep : q j < q (j+1) → 4*δ < q (j+1) - q j) :
    2*δ < u (j+1) - u j ↔ q j < q (j+1) := by
  rw [abs_le] at p r
  exact ⟨fun _ => by linarith,fun h => by linarith [sep h]⟩

end PathAttachment

end
