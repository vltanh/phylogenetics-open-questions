import JCFibres.Bounds
import JCFibres.WitnessDefs

namespace JCFibres

set_option Elab.async false

theorem radical_square : radical ^ 2 = 208677757430449 := by
  exact Real.sq_sqrt (by norm_num)

theorem radical_bounds : (14445683 : ℝ) < radical ∧ radical < 14445684 := by
  have hs := radical_square
  have hn : 0 ≤ radical := Real.sqrt_nonneg _
  constructor <;> nlinarith

theorem sample_interior : Interior sample := by
  norm_num [Interior, sample, edgeList]

theorem sample_delta : delta sampleObs = 5453/207360000000 := by
  norm_num [sampleObs, sample, observe, cherry, delta]

theorem sample_covariance : covariance sampleObs = 893/1728000000 := by
  norm_num [sampleObs, sample, observe, covariance]

theorem sample_quartic (t : ℝ) :
    (quartic sampleObs).eval t =
      (-323/83980800000000000000000) * (2*t-1) * (3*t-4) *
        (162687771*t^2-375397701*t+144403814) := by
  rw [quartic_eval]
  norm_num [sampleObs, sample, observe, cherry, delta, ell1, ell2, leftA, dual]
  ring

theorem sample_regular : Regular sampleObs := by
  refine ⟨by rw [sample_delta]; norm_num, by rw [sample_covariance]; norm_num, ?_⟩
  intro h
  have hh := congrArg (fun p : Polynomial ℝ => p.eval 0) h
  change (quartic sampleObs).eval 0 = (0 : Polynomial ℝ).eval 0 at hh
  rw [sample_quartic] at hh
  norm_num at hh

theorem sample_plane : planeCompatible sampleObs := by
  exact observe_plane sample sample_regular.1

theorem rootAt_injective (s : ℝ) (hl : 14445683 < s) (hu : s < 14445684) :
    Function.Injective (rootAt s) := by
  intro i j h
  fin_cases i <;> fin_cases j <;> norm_num [rootAt] at * <;> linarith

theorem sample_roots (s t : ℝ) (hs : s^2=208677757430449) :
    (quartic sampleObs).eval t = 0 ↔ ∃ i : Fin 4, t=rootAt s i := by
  have hq : 162687771*t^2-375397701*t+144403814 =
      162687771 * (t-rootAt s 0) * (t-rootAt s 3) := by
    norm_num [rootAt]
    ring_nf
    rw [hs]
    ring
  have he : (quartic sampleObs).eval t = 0 ↔
      2*t-1=0 ∨ 3*t-4=0 ∨ t-rootAt s 0=0 ∨ t-rootAt s 3=0 := by
    rw [sample_quartic, hq]
    norm_num [mul_eq_zero]
    tauto
  rw [he]
  constructor
  · rintro (h | h | h | h)
    · exact ⟨1,by norm_num [rootAt]; linarith⟩
    · exact ⟨2,by norm_num [rootAt]; linarith⟩
    · exact ⟨0,sub_eq_zero.mp h⟩
    · exact ⟨3,sub_eq_zero.mp h⟩
  · rintro ⟨i,rfl⟩
    fin_cases i <;> norm_num [rootAt]

private lemma observation0 (s : ℝ) (hs : s^2=208677757430449) :
    observe (candidateAt s 0) = sampleObs := by
  have h3 : s^3=208677757430449*s := by linear_combination s*hs
  have h4 : s^4=208677757430449^2 := by
    linear_combination (s^2+208677757430449)*hs
  apply Obs.ext
  all_goals try (funext i j; fin_cases i <;> fin_cases j)
  all_goals norm_num [candidateAt, sampleObs, sample, observe, cherry]
  all_goals ring_nf
  all_goals simp only [hs,h3,h4]
  all_goals ring

private lemma observation1 (s : ℝ) (hs : s^2=208677757430449) :
    observe (candidateAt s 1) = sampleObs := by
  have h3 : s^3=208677757430449*s := by linear_combination s*hs
  have h4 : s^4=208677757430449^2 := by
    linear_combination (s^2+208677757430449)*hs
  apply Obs.ext
  all_goals try (funext i j; fin_cases i <;> fin_cases j)
  all_goals norm_num [candidateAt, sampleObs, sample, observe, cherry]
  all_goals ring_nf
  all_goals simp only [hs,h3,h4]
  all_goals ring

private lemma observation2 (s : ℝ) (hs : s^2=208677757430449) :
    observe (candidateAt s 2) = sampleObs := by
  have h4 : s^4=208677757430449^2 := by
    linear_combination (s^2+208677757430449)*hs
  have h6 : s^6=208677757430449^3 := by
    linear_combination (s^4+208677757430449*s^2+208677757430449^2)*hs
  apply Obs.ext
  all_goals try (funext i j; fin_cases i <;> fin_cases j)
  all_goals norm_num [candidateAt, sampleObs, sample, observe, cherry]
  all_goals ring_nf
  all_goals simp only [hs,h4,h6]
  all_goals ring

private lemma observation3 (s : ℝ) :
    observe (candidateAt s 3) = sampleObs := by
  apply Obs.ext
  all_goals try (funext i j; fin_cases i <;> fin_cases j)
  all_goals norm_num [candidateAt, sampleObs, sample, observe, cherry]

private lemma observation4 (s : ℝ) (hs : s^2=208677757430449) :
    observe (candidateAt s 4) = sampleObs := by
  have h3 : s^3=208677757430449*s := by linear_combination s*hs
  have h4 : s^4=208677757430449^2 := by
    linear_combination (s^2+208677757430449)*hs
  apply Obs.ext
  all_goals try (funext i j; fin_cases i <;> fin_cases j)
  all_goals norm_num [candidateAt, sampleObs, sample, observe, cherry]
  all_goals ring_nf
  all_goals simp only [hs,h3,h4]
  all_goals ring

private lemma observation5 (s : ℝ) (hs : s^2=208677757430449) :
    observe (candidateAt s 5) = sampleObs := by
  have h3 : s^3=208677757430449*s := by linear_combination s*hs
  have h4 : s^4=208677757430449^2 := by
    linear_combination (s^2+208677757430449)*hs
  apply Obs.ext
  all_goals try (funext i j; fin_cases i <;> fin_cases j)
  all_goals norm_num [candidateAt, sampleObs, sample, observe, cherry]
  all_goals ring_nf
  all_goals simp only [hs,h3,h4]
  all_goals ring

theorem candidate_observations (s : ℝ) (hs : s^2=208677757430449) (k : Fin 6) :
    observe (candidateAt s k) = sampleObs := by
  fin_cases k
  · exact observation0 s hs
  · exact observation1 s hs
  · exact observation2 s hs
  · exact observation3 s
  · exact observation4 s hs
  · exact observation5 s hs

theorem candidate_nonzero (s : ℝ) (hl : 14445683 < s) (hu : s < 14445684)
    (k : Fin 6) : Nonzero (candidateAt s k) := by
  fin_cases k <;> norm_num [Nonzero,candidateAt,edgeList]
  all_goals repeat' apply And.intro
  all_goals linarith only [hl,hu]

theorem candidate_encodings (s : ℝ) (hs : s^2=208677757430449)
    (hl : 14445683 < s) (hu : s < 14445684) (k : Fin 6) :
    encode (candidateAt s k) =
      (rootAt s (candidatePairs k).1,rootAt s (candidatePairs k).2) := by
  have hn := candidate_nonzero s hl hu k
  have ha2 := hn.2.2 (candidateAt s k).a2 (by simp [edgeList])
  have hb2 := hn.2.2 (candidateAt s k).b2 (by simp [edgeList])
  apply Prod.ext
  · change (candidateAt s k).a1/(candidateAt s k).a2 = _
    apply (div_eq_iff ha2).mpr
    fin_cases k <;> norm_num [candidateAt,candidatePairs,rootAt] <;>
      ring_nf <;> simp only [hs] <;> ring
  · change (candidateAt s k).b1/(candidateAt s k).b2 = _
    apply (div_eq_iff hb2).mpr
    fin_cases k <;> norm_num [candidateAt,candidatePairs,rootAt] <;>
      ring_nf <;> simp only [hs] <;> ring

theorem good_candidate_interior (s : ℝ) (hl : 14445683 < s) (hu : s < 14445684)
    (k : Fin 6) (hk : k=1 ∨ k=3 ∨ k=4) : Interior (candidateAt s k) := by
  rcases hk with rfl | rfl | rfl
  all_goals norm_num [Interior,candidateAt,edgeList]
  all_goals repeat' apply And.intro
  all_goals linarith

theorem bad_candidates (s : ℝ) (hl : 14445683 < s) (hu : s < 14445684) :
    ¬Biological (candidateAt s 0) ∧ ¬Biological (candidateAt s 2) ∧
      ¬Biological (candidateAt s 5) := by
  refine ⟨?_,?_,?_⟩
  · intro h
    have hp := h.1
    norm_num [candidateAt] at hp
    linarith
  · intro h
    have hf := (h.2.2 (candidateAt s 2).f (by simp [edgeList])).2
    norm_num [candidateAt] at hf
    linarith
  · intro h
    have hp := h.2.1
    norm_num [candidateAt] at hp
    linarith

theorem candidate_biological_iff (s : ℝ) (hl : 14445683 < s) (hu : s < 14445684)
    (k : Fin 6) : Biological (candidateAt s k) ↔ k=1 ∨ k=3 ∨ k=4 := by
  constructor
  · intro h
    have hb := bad_candidates s hl hu
    fin_cases k
    · exact (hb.1 h).elim
    · decide
    · exact (hb.2.1 h).elim
    · decide
    · decide
    · exact (hb.2.2 h).elim
  · intro hk
    exact interior_biological (good_candidate_interior s hl hu k hk)

theorem encode_swap (v : Params) : encode (swap v) = (ratioB v,ratioA v) := by rfl

private lemma selected_encodings (P : Fin 6 → Params) (r : Fin 4 → ℝ)
    (h : ∀ i, encode (P i) = (r (candidatePairs i).1, r (candidatePairs i).2))
    (k : Fin 6) :
    encode (![P 1,swap (P 1),P 3,swap (P 3),P 4,swap (P 4)] k) =
      (r (validPairs k).1,r (validPairs k).2) := by
  have hs (i : Fin 6) : encode (swap (P i)) =
      (r (candidatePairs i).2, r (candidatePairs i).1) := by
    change Prod.swap (encode (P i)) = _
    rw [h i]
    rfl
  fin_cases k
  · exact h 1
  · exact hs 1
  · exact h 3
  · exact hs 3
  · exact h 4
  · exact hs 4

private lemma selected_property (P : Fin 6 → Params) (Q : Params → Prop)
    (hswap : ∀ v, Q v → Q (swap v)) (h1 : Q (P 1)) (h3 : Q (P 3))
    (h4 : Q (P 4)) (k : Fin 6) :
    Q (![P 1,swap (P 1),P 3,swap (P 3),P 4,swap (P 4)] k) := by
  fin_cases k
  · exact h1
  · exact hswap _ h1
  · exact h3
  · exact hswap _ h3
  · exact h4
  · exact hswap _ h4

theorem valid_encodings (s : ℝ) (hs : s^2=208677757430449)
    (hl : 14445683 < s) (hu : s < 14445684) (k : Fin 6) :
    encode (validAt s k) = (rootAt s (validPairs k).1,rootAt s (validPairs k).2) := by
  exact selected_encodings (candidateAt s) (rootAt s) (candidate_encodings s hs hl hu) k

theorem valid_interior (s : ℝ) (hl : 14445683 < s) (hu : s < 14445684)
    (k : Fin 6) : Interior (validAt s k) := by
  have h1 := good_candidate_interior s hl hu 1 (by simp)
  have h3 := good_candidate_interior s hl hu 3 (by simp)
  have h4 := good_candidate_interior s hl hu 4 (by simp)
  exact selected_property (candidateAt s) Interior (fun _ h => interior_swap h) h1 h3 h4 k

theorem valid_biological (s : ℝ) (hl : 14445683 < s) (hu : s < 14445684)
    (k : Fin 6) : Biological (validAt s k) := by
  have h1 := interior_biological (good_candidate_interior s hl hu 1 (by simp))
  have h3 := interior_biological (good_candidate_interior s hl hu 3 (by simp))
  have h4 := interior_biological (good_candidate_interior s hl hu 4 (by simp))
  exact selected_property (candidateAt s) Biological (fun _ h => biological_swap h) h1 h3 h4 k

theorem valid_observations (s : ℝ) (hs : s^2=208677757430449) (k : Fin 6) :
    observe (validAt s k) = sampleObs := by
  have h := candidate_observations s hs
  exact selected_property (candidateAt s) (fun v => observe v = sampleObs)
    (fun v hv => (observe_swap v).trans hv) (h 1) (h 3) (h 4) k

theorem validPairs_injective : Function.Injective validPairs := by
  unfold Function.Injective
  decide

theorem validAt_injective (s : ℝ) (hs : s^2=208677757430449)
    (hl : 14445683 < s) (hu : s < 14445684) : Function.Injective (validAt s) := by
  intro i j h
  apply validPairs_injective
  have hh := congrArg encode h
  rw [valid_encodings s hs hl hu,valid_encodings s hs hl hu] at hh
  apply Prod.ext
  · exact rootAt_injective s hl hu (congrArg Prod.fst hh)
  · exact rootAt_injective s hl hu (congrArg Prod.snd hh)

theorem six_distinct : witnessSet.card = 6 := by
  classical
  unfold witnessSet
  rw [Finset.card_image_of_injOn
    (validAt_injective radical radical_square radical_bounds.1 radical_bounds.2).injOn]
  simp

theorem pairs_complete (i j : Fin 4) (hij : i≠j) :
    ∃ k : Fin 6, candidatePairs k=(i,j) ∨ candidatePairs k=(j,i) := by
  revert i j
  decide

private lemma selected_cover (P : Fin 6 → Params) (k : Fin 6) (hk : k=1 ∨ k=3 ∨ k=4) :
    let V := ![P 1,swap (P 1),P 3,swap (P 3),P 4,swap (P 4)]
    (∃ i : Fin 6, V i=P k) ∧ (∃ i : Fin 6, V i=swap (P k)) := by
  rcases hk with rfl | rfl | rfl
  · exact ⟨⟨0,rfl⟩,⟨1,rfl⟩⟩
  · exact ⟨⟨2,rfl⟩,⟨3,rfl⟩⟩
  · exact ⟨⟨4,rfl⟩,⟨5,rfl⟩⟩

theorem valid_cover (s : ℝ) (k : Fin 6) (hk : k=1 ∨ k=3 ∨ k=4) :
    (∃ i : Fin 6, validAt s i=candidateAt s k) ∧
    (∃ i : Fin 6, validAt s i=swap (candidateAt s k)) := by
  exact selected_cover (candidateAt s) k hk

theorem six_preimages_exact (v : Params) :
    Biological v ∧ observe v = sampleObs ↔ v ∈ witnessSet := by
  classical
  have hs := radical_square
  have hl := radical_bounds.1
  have hu := radical_bounds.2
  constructor
  · rintro ⟨hb,ho⟩
    have hn := biological_nonzero hb
    have hd : delta (observe v) ≠ 0 := by simpa [ho] using sample_regular.1
    have hc : covariance (observe v) ≠ 0 := by simpa [ho] using sample_regular.2.1
    have hra : (quartic sampleObs).eval (ratioA v)=0 := by
      simpa [ho] using ratio_is_root v hn hd
    have hrb : (quartic sampleObs).eval (ratioB v)=0 := by
      simpa [ho] using ratioB_is_root v hn hd
    obtain ⟨i,hi⟩ := (sample_roots radical (ratioA v) hs).mp hra
    obtain ⟨j,hj⟩ := (sample_roots radical (ratioB v) hs).mp hrb
    have hneq : i≠j := by
      intro he
      have heq : ratioA v=ratioB v := by rw [hi,hj,he]
      exact ratio_ne v hd (hn.2.2 _ (by simp [edgeList]))
        (hn.2.2 _ (by simp [edgeList])) heq
    obtain ⟨k,hk⟩ := pairs_complete i j hneq
    have hkn := candidate_nonzero radical hl hu k
    have hko := candidate_observations radical hs k
    have hke := candidate_encodings radical hs hl hu k
    rcases hk with hk | hk
    · have he : encode v=encode (candidateAt radical k) := by
        rw [hke,hk]
        exact Prod.ext hi hj
      have hv := roots_determine v (candidateAt radical k) hn hkn
        (ho.trans hko.symm) hd hc he
      have good : k=1 ∨ k=3 ∨ k=4 :=
        (candidate_biological_iff radical hl hu k).mp (by simpa [← hv] using hb)
      obtain ⟨l,hh⟩ := (valid_cover radical k good).1
      apply Finset.mem_image.mpr
      exact ⟨l,Finset.mem_univ _,hh.trans hv.symm⟩
    · have he : encode v=encode (swap (candidateAt radical k)) := by
        rw [encode_swap]
        have h1 := congrArg Prod.fst hke
        have h2 := congrArg Prod.snd hke
        dsimp [encode] at h1 h2
        rw [hk] at h1 h2
        exact Prod.ext (hi.trans h2.symm) (hj.trans h1.symm)
      have hv := roots_determine v (swap (candidateAt radical k)) hn (nonzero_swap hkn)
        (ho.trans (by simpa [observe_swap] using hko.symm)) hd hc he
      have hb' : Biological (candidateAt radical k) := by
        have hh := biological_swap (v:=swap (candidateAt radical k)) (by simpa [← hv] using hb)
        simpa [swap_swap] using hh
      have good := (candidate_biological_iff radical hl hu k).mp hb'
      obtain ⟨l,hh⟩ := (valid_cover radical k good).2
      apply Finset.mem_image.mpr
      exact ⟨l,Finset.mem_univ _,hh.trans hv.symm⟩
  · intro hv
    rcases Finset.mem_image.mp hv with ⟨i,_,rfl⟩
    exact ⟨valid_biological radical hl hu i,valid_observations radical hs i⟩

theorem witness_interior (v : Params) (hv : v ∈ witnessSet) : Interior v := by
  rcases Finset.mem_image.mp hv with ⟨i,_,rfl⟩
  exact valid_interior radical radical_bounds.1 radical_bounds.2 i

theorem six_full_fourier_preimages (v : Params) :
    Biological v ∧ (∀ g1 g2 g3 g4,
      fourierMix v g1 g2 g3 g4=fourierMix sample g1 g2 g3 g4) ↔ v ∈ witnessSet := by
  rw [← observable_complete]
  exact six_preimages_exact v

end JCFibres
