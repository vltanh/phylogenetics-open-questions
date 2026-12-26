import JCFibres.Fourier

namespace JCFibres

theorem delta_factor (v : Params) :
    delta (observe v) = v.p * v.e * (1-v.p) * v.f *
      (v.a1*v.b2-v.a2*v.b1) * (v.a3*v.b4-v.a4*v.b3) := by
  simp [delta, observe, cherry]
  ring

theorem covariance_factor (v : Params) :
    covariance (observe v) = v.p * (1-v.p) *
      (v.a1*v.a2-v.b1*v.b2) * (v.a3*v.a4-v.b3*v.b4) := by
  simp [covariance, observe]
  ring

theorem nonzero_delta_excludes_zero_weight (v : Params) (hd : delta (observe v) ≠ 0) :
    v.p ≠ 0 ∧ v.p ≠ 1 := by
  constructor <;> intro h <;> apply hd <;> simp [delta_factor,h]

theorem left_det_ne_zero {v : Params} (hd : delta (observe v) ≠ 0) :
    v.a1*v.b2-v.a2*v.b1 ≠ 0 := by
  intro h
  apply hd
  simp [delta_factor, h]

theorem left_product_ne {v : Params} (hc : covariance (observe v) ≠ 0) :
    v.a1*v.a2 ≠ v.b1*v.b2 := by
  intro h
  apply hc
  simp [covariance_factor, h]

theorem left_plane_a (v : Params) (hd : delta (observe v) ≠ 0) :
    ell1 (observe v) * v.a1 + ell2 (observe v) * v.a2 + v.a1*v.a2 = 0 := by
  unfold ell1 ell2
  field_simp [hd]
  simp [observe, cherry, delta]
  ring

theorem left_plane_b (v : Params) (hd : delta (observe v) ≠ 0) :
    ell1 (observe v) * v.b1 + ell2 (observe v) * v.b2 + v.b1*v.b2 = 0 := by
  have hs := left_plane_a (swap v) (by simpa [observe_swap] using hd)
  simpa only [observe_swap] using! hs

theorem observe_plane (v : Params) (hd : delta (observe v) ≠ 0) :
    planeCompatible (observe v) := by
  intro j
  have ha := left_plane_a v hd
  have hb := left_plane_b v hd
  change ell1 (observe v) * (v.p*v.e*v.a1*cherry v.a3 v.a4 j +
      (1-v.p)*v.f*v.b1*cherry v.b3 v.b4 j) +
    ell2 (observe v) * (v.p*v.e*v.a2*cherry v.a3 v.a4 j +
      (1-v.p)*v.f*v.b2*cherry v.b3 v.b4 j) +
    (v.p*v.e*(v.a1*v.a2)*cherry v.a3 v.a4 j +
      (1-v.p)*v.f*(v.b1*v.b2)*cherry v.b3 v.b4 j) = 0
  linear_combination v.p*v.e*cherry v.a3 v.a4 j * ha +
    (1-v.p)*v.f*cherry v.b3 v.b4 j * hb

theorem leftA_recover (v : Params) (hd : delta (observe v) ≠ 0) (ha2 : v.a2 ≠ 0) :
    leftA (observe v) (ratioA v) = v.a1 := by
  have hp := left_plane_a v hd
  unfold leftA ratioA
  field_simp [ha2]
  linear_combination -hp

theorem left_second_recover (v : Params) (hd : delta (observe v) ≠ 0)
    (ha1 : v.a1 ≠ 0) (ha2 : v.a2 ≠ 0) :
    leftA (observe v) (ratioA v) / ratioA v = v.a2 := by
  rw [leftA_recover v hd ha2]
  unfold ratioA
  field_simp

theorem leftL_recover (v : Params) (hd : delta (observe v) ≠ 0)
    (ha1 : v.a1 ≠ 0) (ha2 : v.a2 ≠ 0) :
    leftL (observe v) (ratioA v) = v.a1*v.a2 := by
  unfold leftL
  rw [leftA_recover v hd ha2]
  unfold ratioA
  field_simp
  <;> ring

theorem dual_at_b (v : Params) (hb2 : v.b2 ≠ 0) (j : Fin 3) :
    dual (observe v) (ratioB v) j =
      v.p*v.e*(v.a1-ratioB v*v.a2)*cherry v.a3 v.a4 j := by
  simp only [dual, observe, cherry, Matrix.cons_val_zero, Matrix.cons_val_one]
  unfold ratioB
  field_simp
  ring

theorem dual_at_a (v : Params) (ha2 : v.a2 ≠ 0) (j : Fin 3) :
    dual (observe v) (ratioA v) j =
      (1-v.p)*v.f*(v.b1-ratioA v*v.b2)*cherry v.b3 v.b4 j := by
  have hh := dual_at_b (swap v) ha2 j
  simpa only [observe_swap] using! hh

theorem ratio_ne (v : Params) (hd : delta (observe v) ≠ 0)
    (ha2 : v.a2 ≠ 0) (hb2 : v.b2 ≠ 0) : ratioA v ≠ ratioB v := by
  intro h
  have hz := left_det_ne_zero hd
  unfold ratioA ratioB at h
  apply hz
  exact sub_eq_zero.mpr (by simpa [mul_comm] using (div_eq_div_iff ha2 hb2).mp h)

theorem left_difference_ne (v : Params) (hd : delta (observe v) ≠ 0)
    (hb2 : v.b2 ≠ 0) : v.a1-ratioB v*v.a2 ≠ 0 := by
  intro h
  have hz := left_det_ne_zero hd
  apply hz
  unfold ratioB at h
  field_simp [hb2] at h
  linear_combination h

theorem right_recover (v : Params) (hn : Nonzero v) (hd : delta (observe v) ≠ 0) :
    dual (observe v) (ratioB v) 2 / dual (observe v) (ratioB v) 1 = v.a3 ∧
    dual (observe v) (ratioB v) 2 / dual (observe v) (ratioB v) 0 = v.a4 := by
  have he := hn.2.2 v.e (by simp [edgeList])
  have hb2 := hn.2.2 v.b2 (by simp [edgeList])
  have ha3 := hn.2.2 v.a3 (by simp [edgeList])
  have ha4 := hn.2.2 v.a4 (by simp [edgeList])
  have hdif := left_difference_ne v hd hb2
  have hp := hn.1
  simp [dual_at_b v hb2, cherry]
  constructor <;> field_simp <;> ring

theorem weight_recover (v : Params) (hn : Nonzero v)
    (hd : delta (observe v) ≠ 0) (hc : covariance (observe v) ≠ 0) :
    weight (observe v) (ratioA v) (ratioB v) = v.p := by
  have ha1 := hn.2.2 v.a1 (by simp [edgeList])
  have ha2 := hn.2.2 v.a2 (by simp [edgeList])
  have hb1 := hn.2.2 v.b1 (by simp [edgeList])
  have hb2 := hn.2.2 v.b2 (by simp [edgeList])
  have hb : leftL (observe v) (ratioB v) = v.b1*v.b2 := by
    simpa only [observe_swap] using!
      leftL_recover (swap v) (by simpa [observe_swap] using hd) hb1 hb2
  have hp := sub_ne_zero.mpr (left_product_ne hc)
  unfold weight
  rw [leftL_recover v hd ha1 ha2, hb]
  simp only [observe]
  field_simp [hp]
  ring

theorem internal_recover (v : Params) (hn : Nonzero v)
    (hd : delta (observe v) ≠ 0) (hc : covariance (observe v) ≠ 0) :
    (decode (observe v) (ratioA v) (ratioB v)).e = v.e := by
  have ha1 := hn.2.2 v.a1 (by simp [edgeList])
  have ha2 := hn.2.2 v.a2 (by simp [edgeList])
  have ha3 := hn.2.2 v.a3 (by simp [edgeList])
  have ha4 := hn.2.2 v.a4 (by simp [edgeList])
  have hb2 := hn.2.2 v.b2 (by simp [edgeList])
  have he := hn.2.2 v.e (by simp [edgeList])
  have hnrat := sub_ne_zero.mpr (ratio_ne v hd ha2 hb2)
  have hdif := left_difference_ne v hd hb2
  have hp := hn.1
  have hldet := left_det_ne_zero hd
  have hldet' : v.a1 * v.b2 - v.b1 * v.a2 ≠ 0 := by rw [mul_comm v.b1]; exact hldet
  simp only [decode, weight_recover v hn hd hc,
    left_second_recover v hd ha1 ha2, dual_at_b v hb2, cherry]
  simp
  unfold ratioA ratioB at *
  field_simp
  <;> ring
  <;> field_simp
  <;> ring

theorem decode_inverse (v : Params) (hn : Nonzero v)
    (hd : delta (observe v) ≠ 0) (hc : covariance (observe v) ≠ 0) :
    decode (observe v) (ratioA v) (ratioB v) = v := by
  have ha1 := hn.2.2 v.a1 (by simp [edgeList])
  have ha2 := hn.2.2 v.a2 (by simp [edgeList])
  have hb1 := hn.2.2 v.b1 (by simp [edgeList])
  have hb2 := hn.2.2 v.b2 (by simp [edgeList])
  have hns := nonzero_swap hn
  have hds : delta (observe (swap v)) ≠ 0 := by simpa [observe_swap] using hd
  have hcs : covariance (observe (swap v)) ≠ 0 := by simpa [observe_swap] using hc
  have rr := right_recover v hn hd
  have rr' := right_recover (swap v) hns hds
  have aa' := leftA_recover (swap v) hds hb2
  have ab' := left_second_recover (swap v) hds hb1 hb2
  have ie' := internal_recover (swap v) hns hds hcs
  apply Params.ext
  · exact weight_recover v hn hd hc
  · exact leftA_recover v hd ha2
  · exact left_second_recover v hd ha1 ha2
  · exact rr.1
  · exact rr.2
  · exact internal_recover v hn hd hc
  · simpa only [observe_swap] using! aa'
  · simpa only [observe_swap] using! ab'
  · simpa only [observe_swap] using! rr'.1
  · simpa only [observe_swap] using! rr'.2
  · have hw := weight_recover v hn hd hc
    have hws := weight_recover (swap v) hns hds hcs
    simp only [decode, hws] at ie'
    rw [observe_swap] at ie'
    simp only [decode, hw]
    exact ie'

theorem roots_determine (v w : Params) (hv : Nonzero v) (hw : Nonzero w)
    (he : observe v = observe w) (hd : delta (observe v) ≠ 0)
    (hc : covariance (observe v) ≠ 0) (hr : encode v = encode w) : v = w := by
  have h1 := congrArg Prod.fst hr
  have h2 := congrArg Prod.snd hr
  dsimp [encode] at h1 h2
  rw [← decode_inverse v hv hd hc, h1, h2, he]
  exact decode_inverse w hw (by simpa [← he] using hd) (by simpa [← he] using hc)

theorem quartic_eval (d : Obs) (t : ℝ) :
    (quartic d).eval t =
      (d.x*t-leftA d t^2)*dual d t 2^2 +
      (d.y*leftA d t^2-d.z*t)*dual d t 0*dual d t 1 := by
  simp [quartic, leftPoly, dualPoly, affinePoly, leftA, dual]
  ring

theorem ratio_is_root (v : Params) (hn : Nonzero v) (hd : delta (observe v) ≠ 0) :
    (quartic (observe v)).eval (ratioA v) = 0 := by
  have ha2 := hn.2.2 v.a2 (by simp [edgeList])
  rw [quartic_eval, leftA_recover v hd ha2]
  simp only [dual_at_a v ha2]
  simp [cherry, observe]
  unfold ratioA
  field_simp
  ring

theorem ratioB_is_root (v : Params) (hn : Nonzero v) (hd : delta (observe v) ≠ 0) :
    (quartic (observe v)).eval (ratioB v) = 0 := by
  simpa only [observe_swap] using!
    ratio_is_root (swap v) (nonzero_swap hn) (by simpa [observe_swap] using hd)

end JCFibres
