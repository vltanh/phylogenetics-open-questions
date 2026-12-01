import JCFibres.Defs
import JCFibres.WitnessDefs

/-! Independent target statements. Intentional holes occur only here.
The canonical imported modules contain definitions, not result proofs. -/

namespace JCFibresChallenge

open JCFibres

theorem fourier_table (v : Params) (g1 g2 g3 g4 : Fin 4) :
    fourierMix v g1 g2 g3 g4 = fourierFromObs (observe v) g1 g2 g3 g4 := by
  sorry

theorem observable_complete (v w : Params) :
    observe v = observe w ↔
      ∀ g1 g2 g3 g4, fourierMix v g1 g2 g3 g4 = fourierMix w g1 g2 g3 g4 := by
  sorry

theorem delta_factor (v : Params) :
    delta (observe v) = v.p * v.e * (1-v.p) * v.f *
      (v.a1*v.b2-v.a2*v.b1) * (v.a3*v.b4-v.a4*v.b3) := by
  sorry

theorem covariance_factor (v : Params) :
    covariance (observe v) = v.p * (1-v.p) *
      (v.a1*v.a2-v.b1*v.b2) * (v.a3*v.a4-v.b3*v.b4) := by
  sorry

theorem nonzero_delta_excludes_zero_weight (v : Params) (hd : delta (observe v) ≠ 0) :
    v.p ≠ 0 ∧ v.p ≠ 1 := by
  sorry

theorem decode_inverse (v : Params) (hn : Nonzero v)
    (hd : delta (observe v) ≠ 0) (hc : covariance (observe v) ≠ 0) :
    decode (observe v) (ratioA v) (ratioB v) = v := by
  sorry

theorem nonzero_candidate (v : Params) (hn : Nonzero v)
    (hd : delta (observe v) ≠ 0) (hc : covariance (observe v) ≠ 0) :
    Candidate (observe v) (ratioA v) (ratioB v) := by
  sorry

theorem decode_forward (d : Obs) (hplane : planeCompatible d)
    (t u : ℝ) (hc : Candidate d t u) : observe (decode d t u) = d := by
  sorry

theorem decode_encode (d : Obs) (t u : ℝ) (hc : Candidate d t u) :
    encode (decode d t u) = (t,u) := by
  sorry

theorem decode_nonzero (d : Obs) (t u : ℝ) (hc : Candidate d t u) :
    Nonzero (decode d t u) := by
  sorry

theorem regular_fibre_enumeration (d : Obs) (hr : Regular d) (hp : planeCompatible d)
    (v : Params) : v ∈ fibreList d ↔ Biological v ∧ observe v = d := by
  sorry

theorem quartic_degree (d : Obs) : (quartic d).natDegree ≤ 4 := by
  sorry

theorem regular_finite_fibre_bound (d : Obs) (hr : Regular d)
    (s : Finset Params) (hs : ∀ v ∈ s, Biological v ∧ observe v = d) : s.card ≤ 8 := by
  sorry

theorem regular_fibre_list_bound (d : Obs) (hr : Regular d) (hp : planeCompatible d) :
    (fibreList d).card ≤ 8 := by
  sorry

theorem sample_regular : Regular sampleObs := by
  sorry

theorem sample_quartic (t : ℝ) :
    (quartic sampleObs).eval t =
      (-323/83980800000000000000000) * (2*t-1) * (3*t-4) *
        (162687771*t^2-375397701*t+144403814) := by
  sorry

theorem sample_roots (s t : ℝ) (hs : s^2=208677757430449) :
    (quartic sampleObs).eval t = 0 ↔ ∃ i : Fin 4, t=rootAt s i := by
  sorry

theorem candidate_observations (s : ℝ) (hs : s^2=208677757430449) (k : Fin 6) :
    observe (candidateAt s k) = sampleObs := by
  sorry

theorem candidate_biological_iff (s : ℝ) (hl : 14445683 < s) (hu : s < 14445684)
    (k : Fin 6) : Biological (candidateAt s k) ↔ k=1 ∨ k=3 ∨ k=4 := by
  sorry

theorem six_distinct : witnessSet.card = 6 := by
  sorry

theorem six_preimages_exact (v : Params) :
    Biological v ∧ observe v = sampleObs ↔ v ∈ witnessSet := by
  sorry

theorem witness_interior (v : Params) (hv : v ∈ witnessSet) : Interior v := by
  sorry

theorem six_full_fourier_preimages (v : Params) :
    Biological v ∧ (∀ g1 g2 g3 g4,
      fourierMix v g1 g2 g3 g4=fourierMix sample g1 g2 g3 g4) ↔ v ∈ witnessSet := by
  sorry

end JCFibresChallenge
