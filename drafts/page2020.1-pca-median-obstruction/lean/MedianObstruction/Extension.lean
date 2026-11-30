import MedianObstruction.Main

namespace MedianObstruction

lemma extended_restrict_segment {ι : Type*} {u v x : Extended ι}
    (hx : OnExtendedSegment u v x) : OnFullSegment (restrict u) (restrict v) (restrict x) := by
  obtain ⟨t, c, hx⟩ := hx
  exact ⟨t, c, fun i => hx (.inl i)⟩

lemma extended_restrict_upper {ι : Type*} {u v : Extended ι} {d : ℝ}
    (hd : ExtendedUpper u v d) : MetricUpper (restrict u) (restrict v) d :=
  fun i j => hd (.inl i) (.inl j)

lemma restrict_extend {ι : Type*} (u : Dissimilarity) (b : ι → ℝ) :
    restrict (extend u b) = u := rfl

lemma extended_embed_upper {ι : Type*} (H k : ℝ) (p q : Point) (b : ι → ℝ) (d : ℝ)
    (hd : dist p q ≤ d) : ExtendedUpper (extend (embed H k p) b) (extend (embed H k q) b) d := by
  have hold := (embed_metricUpper H k p q d).mpr hd
  have hn := le_trans (dist_nonneg p q) hd
  intro i j
  rcases i with i | i <;> rcases j with j | j
  · exact hold i j
  · have hi := hold i 1
    simpa [extend, embed] using hi
  · have hj := hold 1 j
    simpa [extend, embed] using hj
  · simpa [extend] using hn

lemma extended_embed_segment {ι : Type*} {p q z : Point} (hz : OnSegment p q z)
    (H k : ℝ) (b : ι → ℝ) :
    OnExtendedSegment (extend (embed H k p) b) (extend (embed H k q) b)
      (extend (embed H k z) b) := by
  obtain ⟨t, rfl⟩ := hz
  refine ⟨t, -max t 0, ?_⟩
  intro i
  rcases i with i | i
  · exact embed_mix H k p q t i
  · change b i = max (b i + t) (b i) + -max t 0
    have hm := max_shift t 0 (b i)
    have he : max (b i + t) (b i) = max t 0 + b i := by simpa [add_comm] using hm
    rw [he]
    ring

theorem extended_fit_lower {ι : Type*} {h r s : ℝ} (hh : 0 ≤ h) (hr : h ≤ r)
    (H k : ℝ) (b : ι → ℝ) (u v : Extended ι) (z : Fin 5 → Extended ι) (d : Fin 5 → ℝ)
    (hz : ∀ i, OnExtendedSegment u v (z i))
    (hd : ∀ i, ExtendedUpper (extend (fullSample H k h r s i) b) (z i) (d i)) :
    h ≤ total d := by
  exact full_fit_lower hh hr H k (restrict u) (restrict v) (fun i => restrict (z i)) d
    (fun i => extended_restrict_segment (hz i)) (fun i => extended_restrict_upper (hd i))

theorem extended_centered_fit_lower {ι : Type*} {h r s : ℝ}
    (hh : 0 ≤ h) (hr : h ≤ r) (hs : h ≤ s)
    (H k : ℝ) (b : ι → ℝ) (u v : Extended ι) (z : Fin 5 → Extended ι) (d : Fin 5 → ℝ)
    (hz : ∀ i, OnExtendedSegment u v (z i))
    (hd : ∀ i, ExtendedUpper (extend (fullSample H k h r s i) b) (z i) (d i))
    (hc : OnExtendedSegment u v (extend (embed H k (center h)) b)) :
    2 * h ≤ total d := by
  exact full_centered_fit_lower hh hr hs H k (restrict u) (restrict v) (fun i => restrict (z i)) d
    (fun i => extended_restrict_segment (hz i)) (fun i => extended_restrict_upper (hd i))
    (extended_restrict_segment hc)

theorem extended_unique_median {ι : Type*} (H k h r s : ℝ) (b : ι → ℝ)
    (x : Extended ι) (d : Fin 5 → ℝ)
    (hd : ∀ i, ExtendedUpper (extend (fullSample H k h r s i) b) x (d i))
    (hopt : total d ≤ 2 * r + 2 * s) :
    ExtendedEqual x (extend (embed H k (center h)) b) := by
  have hl := full_median_lower H k h r s (restrict x) d
    (fun i => extended_restrict_upper (hd i))
  have hn := hd 0 (.inl 1) (.inl 1)
  have hz : d 0 = 0 := by dsimp at hn; linarith
  refine ⟨x (.inl 1) - extend (embed H k (center h)) b (.inl 1), ?_⟩
  intro i
  have hi := hd 0 i (.inl 1)
  have h1 := hd 0 (.inl 1) i
  norm_num [fullSample, sample] at hi h1
  rw [hz] at hi h1
  linarith

theorem extended_median_attained {ι : Type*} {h r s : ℝ}
    (hh : 0 ≤ h) (hr : h ≤ r) (hs : h ≤ s) (H k : ℝ) (b : ι → ℝ) (i : Fin 5) :
    ExtendedUpper (extend (fullSample H k h r s i) b) (extend (embed H k (center h)) b)
      ((![0, r, s, r, s] : Fin 5 → ℝ) i) := by
  apply extended_embed_upper
  exact (embed_metricUpper H k _ _ _).mp (full_median_attained hh hr hs H k i)

theorem extended_best_fit_attained {ι : Type*} {h r s : ℝ}
    (hh : 0 ≤ h) (hr : h ≤ r) (hrs : r ≤ s) (H k : ℝ) (b : ι → ℝ) :
    (∀ i, OnExtendedSegment (extend (embed H k (down s)) b) (extend (embed H k (left s)) b)
      (extend (embed H k (bestFit r s i)) b)) ∧
    (∀ i, ExtendedUpper (extend (fullSample H k h r s i) b)
      (extend (embed H k (bestFit r s i)) b) ((![h, 0, 0, 0, 0] : Fin 5 → ℝ) i)) ∧
    total (![h, 0, 0, 0, 0] : Fin 5 → ℝ) = h := by
  refine ⟨fun i => extended_embed_segment (bestFit_on_segment hh hr hrs i) H k b, ?_, ?_⟩
  · intro i
    exact extended_embed_upper H k _ _ b _ (le_of_eq (bestFit_distances hh i))
  · simp [total]

theorem extended_centered_fit_attained {ι : Type*} {h r s : ℝ}
    (hh : 0 ≤ h) (hr : h ≤ r) (hrs : r ≤ s) (H k : ℝ) (b : ι → ℝ) :
    (∀ i, OnExtendedSegment (extend (embed H k (down s)) b) (extend (embed H k (-s, -h)) b)
      (extend (embed H k (centeredFit h r s i)) b)) ∧
    OnExtendedSegment (extend (embed H k (down s)) b) (extend (embed H k (-s, -h)) b)
      (extend (embed H k (center h)) b) ∧
    (∀ i, ExtendedUpper (extend (fullSample H k h r s i) b)
      (extend (embed H k (centeredFit h r s i)) b) ((![0, 0, 0, h, h] : Fin 5 → ℝ) i)) ∧
    total (![0, 0, 0, h, h] : Fin 5 → ℝ) = 2 * h := by
  refine ⟨fun i => extended_embed_segment (centeredFit_on_segment hh hr hrs i) H k b, ?_, ?_, ?_⟩
  · simpa [centeredFit] using
      extended_embed_segment (centeredFit_on_segment hh hr hrs (0 : Fin 5)) H k b
  · intro i
    exact extended_embed_upper H k _ _ b _ (le_of_eq (centeredFit_distances hh i))
  · simp [total]
    <;> ring

/-- Each added leaf attaches strictly above the preceding subtree. -/
theorem graft_new_triple {H : ℝ} {core : ℕ → ℕ → ℝ}
    (hcore : ∀ i j, i < 4 → j < 4 → core i j ≤ H)
    {i j k : ℕ} (hij : i < j) (hjk : j < k) (hk : 4 ≤ k) :
    graftDistance H core i k = graftDistance H core j k ∧
    graftDistance H core i j < graftDistance H core i k := by
  have hik : i < k := lt_trans hij hjk
  have hkr : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hjkr : (j : ℝ) < (k : ℝ) := by exact_mod_cast hjk
  have hik' : max i k = k := max_eq_right (le_of_lt hik)
  have hjk' : max j k = k := max_eq_right (le_of_lt hjk)
  have hij' : max i j = j := max_eq_right (le_of_lt hij)
  simp only [graftDistance, if_neg (ne_of_lt hik), if_neg (ne_of_lt hjk),
    if_neg (ne_of_lt hij), hik', hjk', hij', if_neg (not_lt.mpr hk)]
  constructor
  · rfl
  · by_cases hj : j < 4
    · rw [if_pos hj]
      have h := hcore i j (lt_trans hij hj) hj
      linarith
    · rw [if_neg hj]
      linarith

end MedianObstruction
