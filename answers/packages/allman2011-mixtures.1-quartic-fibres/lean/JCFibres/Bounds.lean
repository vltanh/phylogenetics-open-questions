import JCFibres.Reconstruction

namespace JCFibres

theorem affine_degree (a b : ℝ) : (affinePoly a b).natDegree ≤ 1 := by
  unfold affinePoly
  apply Polynomial.natDegree_add_le_of_degree_le
  · exact (Polynomial.natDegree_mul_le_of_le (by simp : (Polynomial.C a).natDegree ≤ 0)
      (by simp : (Polynomial.X : Polynomial ℝ).natDegree ≤ 1))
  · simp

theorem quartic_degree (d : Obs) : (quartic d).natDegree ≤ 4 := by
  have hA : (leftPoly d).natDegree ≤ 1 := affine_degree _ _
  have hD : ∀ j, (dualPoly d j).natDegree ≤ 1 := fun _ => affine_degree _ _
  have hA2 : (leftPoly d ^ 2).natDegree ≤ 2 := Polynomial.natDegree_pow_le_of_le 2 hA
  have hD2 : (dualPoly d 2 ^ 2).natDegree ≤ 2 :=
    Polynomial.natDegree_pow_le_of_le 2 (hD 2)
  have hlin (x : ℝ) : (Polynomial.C x * Polynomial.X).natDegree ≤ 1 :=
    Polynomial.natDegree_mul_le_of_le (by simp : (Polynomial.C x).natDegree ≤ 0)
      (by simp : (Polynomial.X : Polynomial ℝ).natDegree ≤ 1)
  have hleft : (Polynomial.C d.x * Polynomial.X-leftPoly d ^ 2).natDegree ≤ 2 := by
    simpa using Polynomial.natDegree_sub_le_of_le (hlin d.x) hA2
  have hright : (Polynomial.C d.y * leftPoly d ^ 2-Polynomial.C d.z*Polynomial.X).natDegree ≤ 2 := by
    have hh : (Polynomial.C d.y * leftPoly d ^ 2).natDegree ≤ 2 :=
      Polynomial.natDegree_mul_le_of_le (by simp : (Polynomial.C d.y).natDegree ≤ 0) hA2
    simpa using Polynomial.natDegree_sub_le_of_le hh (hlin d.z)
  unfold quartic
  apply Polynomial.natDegree_add_le_of_degree_le
  · exact Polynomial.natDegree_mul_le_of_le hleft hD2
  · exact Polynomial.natDegree_mul_le_of_le
      (Polynomial.natDegree_mul_le_of_le hright (hD 0)) (hD 1)

theorem at_most_four_roots (d : Obs) : (roots d).card ≤ 4 := by
  exact (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans (quartic_degree d))

theorem convex_straddles (p a b x : ℝ) (hp : 0 < p) (hp1 : p < 1)
    (hab : a ≠ b) (hx : x = p*a+(1-p)*b) :
    (a < x ∧ x < b) ∨ (b < x ∧ x < a) := by
  rcases lt_or_gt_of_ne hab with h | h
  · left
    have h1 : 0 < p*(b-a) := mul_pos hp (sub_pos.mpr h)
    have h2 : 0 < (1-p)*(b-a) := mul_pos (sub_pos.mpr hp1) (sub_pos.mpr h)
    constructor <;> nlinarith
  · right
    have h1 : 0 < p*(a-b) := mul_pos hp (sub_pos.mpr h)
    have h2 : 0 < (1-p)*(a-b) := mul_pos (sub_pos.mpr hp1) (sub_pos.mpr h)
    constructor <;> nlinarith

theorem eight_arithmetic (m n : ℕ) (h : m+n ≤ 4) : 2*m*n ≤ 8 := by
  have hm : m ≤ 4 := by omega
  have hn : n ≤ 4 := by omega
  interval_cases m <;> interval_cases n <;> norm_num at *

theorem regular_finite_fibre_bound (d : Obs) (hr : Regular d)
    (s : Finset Params) (hs : ∀ v ∈ s, Biological v ∧ observe v = d) : s.card ≤ 8 := by
  classical
  let lo := (roots d).filter fun t => leftL d t < d.x
  let hi := (roots d).filter fun t => ¬leftL d t < d.x
  let pairs := (lo.product hi) ∪ (hi.product lo)
  have hsum : lo.card+hi.card ≤ 4 := by
    have heq : lo.card+hi.card = (roots d).card :=
      Finset.card_filter_add_card_filter_not (s:=roots d) (fun t => leftL d t < d.x)
    rw [heq]
    exact at_most_four_roots d
  have maps : Set.MapsTo encode s pairs := by
    intro v hv
    rcases hs v hv with ⟨hb,ho⟩
    have hn := biological_nonzero hb
    have hd : delta (observe v) ≠ 0 := by simpa [ho] using hr.1
    have hc : covariance (observe v) ≠ 0 := by simpa [ho] using hr.2.1
    have ha1 := hn.2.2 v.a1 (by simp [edgeList])
    have ha2 := hn.2.2 v.a2 (by simp [edgeList])
    have hb1 := hn.2.2 v.b1 (by simp [edgeList])
    have hb2 := hn.2.2 v.b2 (by simp [edgeList])
    have ht : ratioA v ∈ roots d := by
      simp only [roots, Multiset.mem_toFinset, Polynomial.mem_roots hr.2.2,
        Polynomial.IsRoot.def]
      simpa [ho] using ratio_is_root v hn hd
    have hu : ratioB v ∈ roots d := by
      simp only [roots, Multiset.mem_toFinset, Polynomial.mem_roots hr.2.2,
        Polynomial.IsRoot.def]
      simpa [ho] using ratioB_is_root v hn hd
    have hLa : leftL d (ratioA v) = v.a1*v.a2 := by
      simpa [ho] using leftL_recover v hd ha1 ha2
    have hLb : leftL d (ratioB v) = v.b1*v.b2 := by
      simpa only [observe_swap, ho] using!
        leftL_recover (swap v) (by simpa [observe_swap] using hd) hb1 hb2
    have hx : d.x = v.p*(v.a1*v.a2)+(1-v.p)*(v.b1*v.b2) := by
      rw [← ho]
      simp [observe]
      ring
    have hcut := convex_straddles v.p (v.a1*v.a2) (v.b1*v.b2) d.x
      hb.1 hb.2.1 (left_product_ne hc) hx
    change encode v ∈ pairs
    simp only [pairs, lo, hi, encode, Finset.mem_union]
    rcases hcut with h | h
    · apply Or.inl
      apply Finset.mem_product.mpr
      simp only [Finset.mem_filter,hLa,hLb]
      exact ⟨⟨ht,h.1⟩,⟨hu,not_lt.mpr (le_of_lt h.2)⟩⟩
    · apply Or.inr
      apply Finset.mem_product.mpr
      simp only [Finset.mem_filter,hLa,hLb]
      exact ⟨⟨ht,not_lt.mpr (le_of_lt h.2)⟩,⟨hu,h.1⟩⟩
  have inj : Set.InjOn encode (s : Set Params) := by
    intro v hv w hw he
    have av := hs v hv
    have aw := hs w hw
    exact roots_determine v w (biological_nonzero av.1) (biological_nonzero aw.1)
      (av.2.trans aw.2.symm) (by simpa [av.2] using hr.1)
      (by simpa [av.2] using hr.2.1) he
  calc
    s.card ≤ pairs.card := Finset.card_le_card_of_injOn encode maps inj
    _ ≤ (lo.product hi).card+(hi.product lo).card := Finset.card_union_le _ _
    _ = 2*lo.card*hi.card := by simp [Finset.card_product]; ring
    _ ≤ 8 := eight_arithmetic _ _ hsum

theorem regular_fibre_list_bound (d : Obs) (hr : Regular d) (hp : planeCompatible d) :
    (fibreList d).card ≤ 8 := by
  apply regular_finite_fibre_bound d hr
  intro v hv
  exact (regular_fibre_enumeration d hr hp v).mp hv

end JCFibres
