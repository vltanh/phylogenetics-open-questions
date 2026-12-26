import RTDMosaic.Main


namespace RTDMosaicChallenge
open RTDMosaic

theorem window_train_cons (L a p k : ℕ) (as : List ℕ)
    (hL : k ≤ L) (ha : k ≤ a) :
    window (train L (a :: as)) p k =
      if p + k ≤ L then List.replicate k Base.C
      else if p < L then
        List.replicate (L-p) Base.C ++ List.replicate (k-(L-p)) Base.A
      else if p + k ≤ L+a then List.replicate k Base.A
      else if p < L+a then
        List.replicate (L+a-p) Base.A ++ List.replicate (k-(L+a-p)) Base.C
      else window (train L as) (p-(L+a)) k := by
  exact RTDMosaic.window_train_cons L a p k as hL ha

theorem histogram_a (L k : ℕ) (as : List ℕ)
    (hk : 0<k) (hL : k ≤ L) (ha : ∀ a∈as,k ≤ a) :
    returnHistogram (train L as) (List.replicate k Base.A) = formulaA L k as := by
  exact RTDMosaic.histogram_a L k as hk hL ha

theorem histogram_c (L k : ℕ) (as : List ℕ)
    (hk : 0<k) (hL : k ≤ L) (ha : ∀ a∈as,k ≤ a) :
    returnHistogram (train L as) (List.replicate k Base.C) = formulaC L k as := by
  exact RTDMosaic.histogram_c L k as hk hL ha

theorem histogram_ca (L u v : ℕ) (as : List ℕ)
    (hu : 0<u) (hv : 0<v) (hL : u+v ≤ L) (ha : ∀ a∈as,u+v ≤ a) :
    returnHistogram (train L as) (List.replicate u Base.C ++ List.replicate v Base.A) =
      formulaCA L (u+v) as := by
  exact RTDMosaic.histogram_ca L u v as hu hv hL ha

theorem histogram_ac (L u v : ℕ) (as : List ℕ)
    (hu : 0<u) (hv : 0<v) (hL : u+v ≤ L) (ha : ∀ a∈as,u+v ≤ a) :
    returnHistogram (train L as) (List.replicate u Base.A ++ List.replicate v Base.C) =
      formulaAC L (u+v) as := by
  exact RTDMosaic.histogram_ac L u v as hu hv hL ha

theorem histogram_other (L : ℕ) (as : List ℕ) (w : DNA)
    (hw : w ≠ []) (hL : w.length ≤ L) (ha : ∀ a∈as,w.length ≤ a)
    (hnot : ¬simpleWord w) : returnHistogram (train L as) w = 0 := by
  exact RTDMosaic.histogram_other L as w hw hL ha hnot

theorem short_profile_fibre (K L : ℕ) (as bs : List ℕ)
    (hK : 2 ≤ K) (hL : K ≤ L) (ha : ∀ a∈as,K ≤ a) (hb : ∀ b∈bs,K ≤ b) :
    ShortEqual K (train L as) (train L bs) ↔ SameRunData as bs := by
  exact RTDMosaic.short_profile_fibre K L as bs hK hL ha hb

theorem interior_permutation_data (first last : ℕ) (xs ys : List ℕ)
    (hp : xs.Perm ys) : SameRunData (first::(xs++[last])) (first::(ys++[last])) := by
  exact RTDMosaic.interior_permutation_data first last xs ys hp

theorem arbitrary_bound_mosaic_profiles (K L s t : ℕ)
    (hL : K ≤ L) (hs : K ≤ s) (ht : K ≤ t) :
    ShortEqual K (train L (pRuns s t)) (train L (rRuns s t)) ∧
    ShortEqual K (train L (qRuns s t)) (train L (rRuns s t)) := by
  exact RTDMosaic.arbitrary_bound_mosaic_profiles K L s t hL hs ht

theorem family_lengths (K : ℕ) :
    (familyP K).length=13*K+2 ∧ (familyQ K).length=13*K+2 ∧
    (familyR K).length=13*K+2 ∧ (prefixP K).length=7*K+1 ∧
    (prefixQ K).length=7*K+1 := by
  exact RTDMosaic.family_lengths K

theorem family_single_crossover (K : ℕ) :
    familyR K = (familyP K).take (7*K+1) ++ (familyQ K).drop (7*K+1) := by
  exact RTDMosaic.family_single_crossover K

theorem family_novel (K : ℕ) (hK : 1 ≤ K) :
    familyR K ≠ familyP K ∧ familyR K ≠ familyQ K := by
  exact RTDMosaic.family_novel K hK

theorem family_profiles (K : ℕ) :
    observe K (familyP K) = observe K (familyR K) ∧
    observe K (familyQ K) = observe K (familyR K) := by
  exact RTDMosaic.family_profiles K

theorem no_raw_parent_classifier (K : ℕ)
    (f : DNA → DNA → Observation K → Bool) :
    ¬(f (familyP K) (familyQ K) (observe K (familyP K)) = false ∧
      f (familyP K) (familyQ K) (observe K (familyR K)) = true) := by
  exact RTDMosaic.no_raw_parent_classifier K f

theorem family_randomized_error_sum (K : ℕ)
    (p : DNA → DNA → Observation K → ℝ) :
    p (familyP K) (familyQ K) (observe K (familyP K)) +
      (1-p (familyP K) (familyQ K) (observe K (familyR K))) = 1 := by
  exact RTDMosaic.family_randomized_error_sum K p

theorem family_worst_error (K : ℕ)
    (p : DNA → DNA → Observation K → ℝ) :
    (1/2 : ℝ) ≤ max (p (familyP K) (familyQ K) (observe K (familyP K)))
      (1-p (familyP K) (familyQ K) (observe K (familyR K))) := by
  exact RTDMosaic.family_worst_error K p

theorem equal_histograms_equal_moments (s t w : DNA)
    (h : returnHistogram s w = returnHistogram t w) :
    moments (literalReturns s w) = moments (literalReturns t w) := by
  exact RTDMosaic.equal_histograms_equal_moments s t w h

theorem greedy_filter_lower (k lower ready : ℕ) (ps : List ℕ) :
    greedyFrom k ready (ps.filter fun p => lower ≤ p) =
      greedyFrom k (max lower ready) ps := by
  exact RTDMosaic.greedy_filter_lower k lower ready ps

theorem suffix_recurrence (k p q : ℕ) (ps tail : List ℕ)
    (hnext : greedyFrom k (p + k) ps = q :: tail) :
    suffixSummary k 0 (p :: ps) =
      addGap (q - (p + k)) (moments (returnGaps k (q :: tail))) := by
  exact RTDMosaic.suffix_recurrence k p q ps tail hnext

theorem suffix_terminal (k p : ℕ) (ps : List ℕ)
    (hnext : greedyFrom k (p + k) ps = []) :
    suffixSummary k 0 (p :: ps) = ⟨0,0,0⟩ := by
  exact RTDMosaic.suffix_terminal k p ps hnext

theorem suffix_boundary_summary (k b : ℕ) (ps : List ℕ) :
    moments (returnGaps k (greedyFrom k 0 (ps.filter fun p => b ≤ p))) =
      suffixSummary k b ps := by
  exact RTDMosaic.suffix_boundary_summary k b ps

theorem prefix_summary_extend (k p q : ℕ) (ps : List ℕ)
    (hq : lastPos (p::ps)+k ≤ q) :
    moments (returnGaps k ((p::ps) ++ [q])) =
      addGap (q-(lastPos (p::ps)+k)) (moments (returnGaps k (p::ps))) := by
  exact RTDMosaic.prefix_summary_extend k p q ps hq

end RTDMosaicChallenge
