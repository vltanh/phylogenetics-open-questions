import JCFibres.Main

/-! Matching solutions. This module does not import the Challenge. -/

namespace JCFibresChallenge

open JCFibres

theorem fourier_table (v : Params) (g1 g2 g3 g4 : Fin 4) :
    fourierMix v g1 g2 g3 g4 = fourierFromObs (observe v) g1 g2 g3 g4 := by
  exact JCFibres.fourier_table v g1 g2 g3 g4

theorem observable_complete (v w : Params) :
    observe v = observe w ↔
      ∀ g1 g2 g3 g4, fourierMix v g1 g2 g3 g4 = fourierMix w g1 g2 g3 g4 := by
  exact JCFibres.observable_complete v w

theorem delta_factor (v : Params) :
    delta (observe v) = v.p * v.e * (1-v.p) * v.f *
      (v.a1*v.b2-v.a2*v.b1) * (v.a3*v.b4-v.a4*v.b3) := by
  exact JCFibres.delta_factor v

theorem covariance_factor (v : Params) :
    covariance (observe v) = v.p * (1-v.p) *
      (v.a1*v.a2-v.b1*v.b2) * (v.a3*v.a4-v.b3*v.b4) := by
  exact JCFibres.covariance_factor v

theorem nonzero_delta_excludes_zero_weight (v : Params) (hd : delta (observe v) ≠ 0) :
    v.p ≠ 0 ∧ v.p ≠ 1 := by
  exact JCFibres.nonzero_delta_excludes_zero_weight v hd

theorem decode_inverse (v : Params) (hn : Nonzero v)
    (hd : delta (observe v) ≠ 0) (hc : covariance (observe v) ≠ 0) :
    decode (observe v) (ratioA v) (ratioB v) = v := by
  exact JCFibres.decode_inverse v hn hd hc

theorem nonzero_candidate (v : Params) (hn : Nonzero v)
    (hd : delta (observe v) ≠ 0) (hc : covariance (observe v) ≠ 0) :
    Candidate (observe v) (ratioA v) (ratioB v) := by
  exact JCFibres.nonzero_candidate v hn hd hc

theorem decode_forward (d : Obs) (hplane : planeCompatible d)
    (t u : ℝ) (hc : Candidate d t u) : observe (decode d t u) = d := by
  exact JCFibres.decode_forward d hplane t u hc

theorem decode_encode (d : Obs) (t u : ℝ) (hc : Candidate d t u) :
    encode (decode d t u) = (t,u) := by
  exact JCFibres.decode_encode d t u hc

theorem decode_nonzero (d : Obs) (t u : ℝ) (hc : Candidate d t u) :
    Nonzero (decode d t u) := by
  exact JCFibres.decode_nonzero d t u hc

theorem regular_fibre_enumeration (d : Obs) (hr : Regular d) (hp : planeCompatible d)
    (v : Params) : v ∈ fibreList d ↔ Biological v ∧ observe v = d := by
  exact JCFibres.regular_fibre_enumeration d hr hp v

theorem quartic_degree (d : Obs) : (quartic d).natDegree ≤ 4 := by
  exact JCFibres.quartic_degree d

theorem regular_finite_fibre_bound (d : Obs) (hr : Regular d)
    (s : Finset Params) (hs : ∀ v ∈ s, Biological v ∧ observe v = d) : s.card ≤ 8 := by
  exact JCFibres.regular_finite_fibre_bound d hr s hs

theorem regular_fibre_list_bound (d : Obs) (hr : Regular d) (hp : planeCompatible d) :
    (fibreList d).card ≤ 8 := by
  exact JCFibres.regular_fibre_list_bound d hr hp

theorem sample_regular : Regular sampleObs := by
  exact JCFibres.sample_regular

theorem sample_quartic (t : ℝ) :
    (quartic sampleObs).eval t =
      (-323/83980800000000000000000) * (2*t-1) * (3*t-4) *
        (162687771*t^2-375397701*t+144403814) := by
  exact JCFibres.sample_quartic t

theorem sample_roots (s t : ℝ) (hs : s^2=208677757430449) :
    (quartic sampleObs).eval t = 0 ↔ ∃ i : Fin 4, t=rootAt s i := by
  exact JCFibres.sample_roots s t hs

theorem candidate_observations (s : ℝ) (hs : s^2=208677757430449) (k : Fin 6) :
    observe (candidateAt s k) = sampleObs := by
  exact JCFibres.candidate_observations s hs k

theorem candidate_biological_iff (s : ℝ) (hl : 14445683 < s) (hu : s < 14445684)
    (k : Fin 6) : Biological (candidateAt s k) ↔ k=1 ∨ k=3 ∨ k=4 := by
  exact JCFibres.candidate_biological_iff s hl hu k

theorem six_distinct : witnessSet.card = 6 := by
  exact JCFibres.six_distinct

theorem six_preimages_exact (v : Params) :
    Biological v ∧ observe v = sampleObs ↔ v ∈ witnessSet := by
  exact JCFibres.six_preimages_exact v

theorem witness_interior (v : Params) (hv : v ∈ witnessSet) : Interior v := by
  exact JCFibres.witness_interior v hv

theorem six_full_fourier_preimages (v : Params) :
    Biological v ∧ (∀ g1 g2 g3 g4,
      fourierMix v g1 g2 g3 g4=fourierMix sample g1 g2 g3 g4) ↔ v ∈ witnessSet := by
  exact JCFibres.six_full_fourier_preimages v

theorem reciprocal_pair (q t u y z : ℝ) (ht : t ≠ 0) (hu : u ≠ 0)
    (hx : q*t+(1-q)*u = 0) (hy : q*y+(1-q)*z = 0)
    (hc : q*t*y+(1-q)*u*z = 1) : y = -1/u ∧ z = -1/t := by
  exact JCFibres.reciprocal_pair q t u y z ht hu hx hy hc

theorem opposite_moment (a b c d w : ℝ) :
    (a - (w*a+(1-w)*b)) * (d - (w*c+(1-w)*d)) +
    ((w*a*c+(1-w)*b*d) - (w*a+(1-w)*b)*(w*c+(1-w)*d)) = 0 := by
  exact JCFibres.opposite_moment a b c d w

theorem singular_affine (a b c d e f t u : ℝ)
    (h0 : a*d = 0) (h1 : a*e+b*d = 0)
    (h2 : a*f+b*e+c*d ≠ 0) (h3 : b*f+c*e = 0) (h4 : c*f = 0)
    (h : (a+b*t+c*t^2)*(a+b*u+c*u^2) < 0) :
    a = 0 ∧ c = 0 ∧ d = 0 ∧ f = 0 ∧ b*e ≠ 0 := by
  exact JCFibres.singular_affine a b c d e f t u h0 h1 h2 h3 h4 h

theorem opposite_root_bound (F : Polynomial ℝ) (hF : F ≠ 0)
    (hd : F.natDegree ≤ 4) (s : Finset (ℝ × ℝ))
    (hs : ∀ p ∈ s, F.eval p.1 = 0 ∧ F.eval p.2 = 0 ∧ p.1*p.2 < 0) :
    s.card ≤ 8 := by
  exact JCFibres.opposite_root_bound F hF hd s hs

theorem affine_corner (a b x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1) :
    a ≤ (1-x)*a+x*b ∨ b ≤ (1-x)*a+x*b := by
  exact JCFibres.affine_corner a b x hx hx'

theorem rank_one_minimum (q r x y : ℝ)
    (hq : 0 < q) (hr : 0 < r) (hr' : r ≤ 1)
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    1+r*(x+y)+(1-r)*x/q ≤ (r*q+1-r)*(1+x/q)*(1+y/q)+r*(1-q) := by
  exact JCFibres.rank_one_minimum q r x y hq hr hr' hx hy

theorem singular_weights (t u b q w : ℝ) (ht : t ≠ u) (hb : b ≠ 0)
    (hm : q*t+(1-q)*u = 0) (hw : w*(b*t)+(1-w)*(b*u) = 0) : w = q := by
  exact JCFibres.singular_weights t u b q w ht hb hm hw

theorem rank_one_box (x y z : ℝ) (F : ℝ → ℝ → ℝ → ℝ)
    (hx : 0 ≤ x) (hx' : x ≤ 1) (hy : 0 ≤ y) (hy' : y ≤ 1)
    (hz : 0 ≤ z) (hz' : z ≤ 1)
    (h₁ : ∀ i j k, F i j k = (1-i)*F 0 j k+i*F 1 j k)
    (h₂ : ∀ i j k, F i j k = (1-j)*F i 0 k+j*F i 1 k)
    (h₃ : ∀ i j k, F i j k = (1-k)*F i j 0+k*F i j 1) :
    ∃ i j k : ℝ, (i=0 ∨ i=1) ∧ (j=0 ∨ j=1) ∧ (k=0 ∨ k=1) ∧ F i j k ≤ F x y z := by
  exact JCFibres.rank_one_box x y z F hx hx' hy hy' hz hz' h₁ h₂ h₃

end JCFibresChallenge
