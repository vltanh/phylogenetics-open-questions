import JCFibres.Algebra

namespace JCFibres

theorem nonzero_candidate (v : Params) (hn : Nonzero v)
    (hd : delta (observe v) ≠ 0) (hc : covariance (observe v) ≠ 0) :
    Candidate (observe v) (ratioA v) (ratioB v) := by
  have ha1 := hn.2.2 v.a1 (by simp [edgeList])
  have ha2 := hn.2.2 v.a2 (by simp [edgeList])
  have ha3 := hn.2.2 v.a3 (by simp [edgeList])
  have ha4 := hn.2.2 v.a4 (by simp [edgeList])
  have he := hn.2.2 v.e (by simp [edgeList])
  have hb1 := hn.2.2 v.b1 (by simp [edgeList])
  have hb2 := hn.2.2 v.b2 (by simp [edgeList])
  have hb3 := hn.2.2 v.b3 (by simp [edgeList])
  have hb4 := hn.2.2 v.b4 (by simp [edgeList])
  have hf := hn.2.2 v.f (by simp [edgeList])
  have hds : delta (observe (swap v)) ≠ 0 := by simpa [observe_swap] using hd
  have hAa := leftA_recover v hd ha2
  have hAb : leftA (observe v) (ratioB v) = v.b1 := by
    simpa only [observe_swap] using! leftA_recover (swap v) hds hb2
  have hLa := leftL_recover v hd ha1 ha2
  have hLb : leftL (observe v) (ratioB v) = v.b1*v.b2 := by
    simpa only [observe_swap] using! leftL_recover (swap v) hds hb1 hb2
  have hda := left_difference_ne v hd hb2
  have hdb : v.b1-ratioA v*v.b2 ≠ 0 := by
    simpa [swap, observe_swap, ratioA, ratioB] using left_difference_ne (swap v) hds ha2
  refine ⟨ratio_is_root v hn hd, ratioB_is_root v hn hd,
    ratio_ne v hd ha2 hb2, div_ne_zero ha1 ha2, div_ne_zero hb1 hb2,
    by simpa [hAa], by simpa [hAb], by simpa [hLa, hLb] using left_product_ne hc,
    ?_, ?_, ?_, ?_⟩
  · intro j
    rw [dual_at_a v ha2]
    apply mul_ne_zero (mul_ne_zero (mul_ne_zero hn.2.1 hf) hdb)
    fin_cases j <;> simp [cherry, hb3, hb4]
  · intro j
    rw [dual_at_b v hb2]
    apply mul_ne_zero (mul_ne_zero (mul_ne_zero hn.1 he) hda)
    fin_cases j <;> simp [cherry, ha3, ha4]
  · simpa [weight_recover v hn hd hc] using hn.1
  · simpa [weight_recover v hn hd hc] using hn.2.1

theorem quartic_root_equation (d : Obs) (t : ℝ)
    (ht : t ≠ 0) (h0 : dual d t 0 ≠ 0) (h1 : dual d t 1 ≠ 0)
    (hf : (quartic d).eval t = 0) :
    (d.x-leftL d t)*rightR d t + d.y*leftL d t-d.z = 0 := by
  rw [quartic_eval] at hf
  unfold leftL rightR
  field_simp
  linear_combination hf

theorem generated_plane (d : Obs) (t : ℝ) (ht : t ≠ 0) :
    ell1 d * leftA d t + ell2 d * (leftA d t / t) +
      leftA d t * (leftA d t / t) = 0 := by
  unfold leftA
  field_simp
  ring

theorem decode_forward (d : Obs) (hplane : planeCompatible d)
    (t u : ℝ) (hc : Candidate d t u) : observe (decode d t u) = d := by
  rcases hc with ⟨hft,hfu,htu,ht,hu,hAt,hAu,hLL,hdt,hdu,hp,hp1⟩
  have htu' : t-u ≠ 0 := sub_ne_zero.mpr htu
  have hut' : u-t ≠ 0 := sub_ne_zero.mpr htu.symm
  have hL : leftL d t-leftL d u ≠ 0 := sub_ne_zero.mpr hLL
  have ht0 := hdt 0
  have ht1 := hdt 1
  have ht2 := hdt 2
  have hu0 := hdu 0
  have hu1 := hdu 1
  have hu2 := hdu 2
  have hm0 : ∀ j, (observe (decode d t u)).m 0 j = d.m 0 j := by
    intro j
    fin_cases j <;> simp [observe, decode, cherry] <;>
      field_simp <;> unfold dual <;> ring
  have hm1 : ∀ j, (observe (decode d t u)).m 1 j = d.m 1 j := by
    intro j
    fin_cases j <;> simp [observe, decode, cherry] <;>
      field_simp <;> unfold dual <;> ring
  have hnewplane : ∀ j, ell1 d * (observe (decode d t u)).m 0 j +
      ell2 d * (observe (decode d t u)).m 1 j + (observe (decode d t u)).m 2 j = 0 := by
    intro j
    have hpt := generated_plane d t ht
    have hpu := generated_plane d u hu
    change ell1 d * ((decode d t u).p*(decode d t u).e*(decode d t u).a1*
        cherry (decode d t u).a3 (decode d t u).a4 j +
      (1-(decode d t u).p)*(decode d t u).f*(decode d t u).b1*
        cherry (decode d t u).b3 (decode d t u).b4 j) +
      ell2 d * ((decode d t u).p*(decode d t u).e*(decode d t u).a2*
        cherry (decode d t u).a3 (decode d t u).a4 j +
      (1-(decode d t u).p)*(decode d t u).f*(decode d t u).b2*
        cherry (decode d t u).b3 (decode d t u).b4 j) +
      ((decode d t u).p*(decode d t u).e*((decode d t u).a1*(decode d t u).a2)*
        cherry (decode d t u).a3 (decode d t u).a4 j +
      (1-(decode d t u).p)*(decode d t u).f*((decode d t u).b1*(decode d t u).b2)*
        cherry (decode d t u).b3 (decode d t u).b4 j) = 0
    change ell1 d * (decode d t u).a1 + ell2 d * (decode d t u).a2 +
      (decode d t u).a1 * (decode d t u).a2 = 0 at hpt
    change ell1 d * (decode d t u).b1 + ell2 d * (decode d t u).b2 +
      (decode d t u).b1 * (decode d t u).b2 = 0 at hpu
    linear_combination (decode d t u).p * (decode d t u).e *
        cherry (decode d t u).a3 (decode d t u).a4 j * hpt +
      (1-(decode d t u).p) * (decode d t u).f *
        cherry (decode d t u).b3 (decode d t u).b4 j * hpu
  have hx : (observe (decode d t u)).x = d.x := by
    dsimp only [observe, decode]
    calc
      _ = weight d t u * leftL d t + (1 - weight d t u) * leftL d u := by
        unfold leftL
        ring
      _ = d.x := by
        unfold weight
        field_simp [hL]
        ring
  have hEt := quartic_root_equation d t ht ht0 ht1 hft
  have hEu := quartic_root_equation d u hu hu0 hu1 hfu
  have hy : weight d t u * rightR d u + (1-weight d t u)*rightR d t = d.y := by
    unfold weight
    field_simp [hL]
    linear_combination hEu-hEt
  have hz : weight d t u * leftL d t * rightR d u +
      (1-weight d t u)*leftL d u*rightR d t = d.z := by
    unfold weight
    field_simp [hL]
    linear_combination leftL d t*hEu-leftL d u*hEt
  apply Obs.ext
  · funext i j
    fin_cases i
    · exact hm0 j
    · exact hm1 j
    · have hn := hnewplane j
      rw [hm0 j, hm1 j] at hn
      change (observe (decode d t u)).m 2 j = d.m 2 j
      linarith [hplane j]
  · exact hx
  · dsimp only [observe, decode]
    convert hy using 1 <;> unfold rightR <;> field_simp <;> ring
  · dsimp only [observe, decode]
    convert hz using 1 <;> unfold leftL rightR <;> field_simp <;> ring

theorem decode_encode (d : Obs) (t u : ℝ) (hc : Candidate d t u) :
    encode (decode d t u) = (t,u) := by
  rcases hc with ⟨_,_,_,ht,hu,hAt,hAu,_,_,_,_,_⟩
  apply Prod.ext <;> dsimp [encode, ratioA, ratioB, decode] <;> field_simp

theorem decode_nonzero (d : Obs) (t u : ℝ) (hc : Candidate d t u) :
    Nonzero (decode d t u) := by
  rcases hc with ⟨_,_,htu,ht,hu,hAt,hAu,_,hdt,hdu,hp,hp1⟩
  have htu' := sub_ne_zero.mpr htu
  have hut' := sub_ne_zero.mpr htu.symm
  refine ⟨hp,hp1,?_⟩
  intro a ha
  simp only [edgeList, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    dsimp only [decode] <;>
    simp [div_ne_zero, mul_ne_zero, hAt, hAu, ht, hu, hdt, hdu, hp, hp1, htu', hut']

theorem regular_fibre_enumeration (d : Obs) (hr : Regular d) (hp : planeCompatible d)
    (v : Params) : v ∈ fibreList d ↔ Biological v ∧ observe v = d := by
  classical
  constructor
  · intro hv
    rcases Finset.mem_image.mp hv with ⟨⟨t,u⟩,hpair,rfl⟩
    have hh := (Finset.mem_filter.mp hpair)
    have hc := (Finset.mem_filter.mp hh.1).2
    exact ⟨hh.2,decode_forward d hp t u hc⟩
  · rintro ⟨hv,he⟩
    have hn := biological_nonzero hv
    have hd : delta (observe v) ≠ 0 := by simpa [he] using hr.1
    have hc : covariance (observe v) ≠ 0 := by simpa [he] using hr.2.1
    have hp' := nonzero_candidate v hn hd hc
    rw [he] at hp'
    have rA : ratioA v ∈ roots d := by
      simp only [roots, Multiset.mem_toFinset, Polynomial.mem_roots hr.2.2,
        Polynomial.IsRoot.def]
      exact hp'.1
    have rB : ratioB v ∈ roots d := by
      simp only [roots, Multiset.mem_toFinset, Polynomial.mem_roots hr.2.2,
        Polynomial.IsRoot.def]
      exact hp'.2.1
    apply Finset.mem_image.mpr
    refine ⟨(ratioA v,ratioB v),?_,?_⟩
    · apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨rA,rB⟩,hp'⟩,?_⟩
      simpa [← he,decode_inverse v hn hd hc] using hv
    · simpa [he] using decode_inverse v hn hd hc

end JCFibres
