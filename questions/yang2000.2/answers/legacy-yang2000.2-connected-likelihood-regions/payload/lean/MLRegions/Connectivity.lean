import MLRegions.Segment

namespace MLRegions
noncomputable section
universe u
variable {ι : Type u} [Fintype ι]

theorem continuous_mix (p q : Vector ι) : Continuous (mix p q) := by
  unfold mix
  fun_prop

theorem core_subset_region {M A : Set (Vector ι)} (hM : ValidModel M)
    (hAM : A ⊆ M) : A ⊆ Region M A := by
  intro q hq
  exact ⟨q, hq, model_point_optimal hM (hAM hq)⟩

theorem data_joined_fit {M A : Set (Vector ι)} (hM : ValidModel M)
    {p q : Vector ι} (hq : q ∈ A) (h : Optimal M p q) :
    JoinedIn (Region M A) p q := by
  apply JoinedIn.ofLine (continuous_mix p q).continuousOn (mix_zero p q) (mix_one p q)
  rintro z ⟨t, ht, rfl⟩
  exact ⟨q, hq, optimal_mix hM h ht.1 ht.2⟩

/-- Main theorem: an arbitrary path-connected set of fitted distributions has
    a path-connected attained maximum-likelihood region. -/
theorem region_path_connected {M A : Set (Vector ι)} (hM : ValidModel M)
    (hAM : A ⊆ M) (hA : IsPathConnected A) : IsPathConnected (Region M A) := by
  obtain ⟨q₀, hq₀⟩ := hA.nonempty
  refine ⟨q₀, core_subset_region hM hAM hq₀, ?_⟩
  intro p hp
  obtain ⟨q, hq, hopt⟩ := hp
  exact ((hA.joinedIn q₀ hq₀ q hq).mono (core_subset_region hM hAM)).trans
    (data_joined_fit hM hq hopt).symm

/-- Continuous parameterizations give the needed core connectedness. -/
theorem parameterized_region_path_connected {Θ : Type*} [TopologicalSpace Θ]
    {D : Set Θ} {M : Set (Vector ι)} (hM : ValidModel M)
    (hD : IsPathConnected D) (f : Θ → Vector ι) (hf : ContinuousOn f D)
    (hfM : ∀ θ ∈ D, f θ ∈ M) : IsPathConnected (Region M (f '' D)) := by
  apply region_path_connected hM
  · rintro q ⟨θ, hθ, rfl⟩
    exact hfM θ hθ
  · exact hD.image' hf

private theorem separated_self {M A B : Set (Vector ι)} (hM : ValidModel M)
    (hAM : A ⊆ M) (hBM : B ⊆ M) (hAB : Disjoint A B) :
    A ⊆ SeparatedRegion M A B := by
  intro q hq
  refine ⟨q, hq, model_point_optimal hM (hAM hq), ?_⟩
  intro r hr hqr
  have hne : r ≠ q := by
    intro he
    subst r
    exact Set.disjoint_left.mp hAB hq hr
  exact (model_point_strict hM (hAM hq)).2 r (hBM hr) hne hqr

private theorem separated_segment {M A B : Set (Vector ι)} (hM : ValidModel M)
    (hBM : B ⊆ M) (hAB : Disjoint A B) {p q : Vector ι}
    (hq : q ∈ A) (hopt : Optimal M p q)
    (hstrict : ∀ r ∈ B, FiniteAt p r → Score p r < Score p q)
    {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) : mix p q t ∈ SeparatedRegion M A B := by
  by_cases ht0 : t = 0
  · simpa [ht0] using (show p ∈ SeparatedRegion M A B from ⟨q, hq, hopt, hstrict⟩)
  have htp : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
  have hs := optimal_mix_strict hM hopt htp ht1
  refine ⟨q, hq, hs.1, ?_⟩
  intro r hr hmr
  have hne : r ≠ q := by
    intro he
    subst r
    exact Set.disjoint_left.mp hAB hq hr
  exact hs.2 r (hBM hr) hne hmr

/-- Strict topology-winning regions are connected when their exclusive model
    core is connected.  No identifiability statement is silently assumed. -/
theorem separated_region_path_connected {M A B : Set (Vector ι)} (hM : ValidModel M)
    (hAM : A ⊆ M) (hBM : B ⊆ M) (hAB : Disjoint A B)
    (hA : IsPathConnected A) : IsPathConnected (SeparatedRegion M A B) := by
  obtain ⟨q₀, hq₀⟩ := hA.nonempty
  have hcore := separated_self hM hAM hBM hAB
  refine ⟨q₀, hcore hq₀, ?_⟩
  intro p hp
  obtain ⟨q, hq, hopt, hstrict⟩ := hp
  have hseg : JoinedIn (SeparatedRegion M A B) p q := by
    apply JoinedIn.ofLine (continuous_mix p q).continuousOn (mix_zero p q) (mix_one p q)
    rintro z ⟨t, ht, rfl⟩
    exact separated_segment hM hBM hAB hq hopt hstrict ht.1 ht.2
  exact ((hA.joinedIn q₀ hq₀ q hq).mono hcore).trans hseg.symm

theorem selector_at_model {M : Set (Vector ι)} (hM : ValidModel M)
    (select : Vector ι → Vector ι)
    (hselect : ∀ p, Probability p → Optimal M p (select p))
    {q : Vector ι} (hq : q ∈ M) : select q = q :=
  strict_optimum_unique (model_point_strict hM hq) (hselect q (hM q hq))

/-- The MLE selector can be discontinuous and break distribution ties arbitrarily.
    Its core-label classes still have connected inverse images. -/
theorem selected_region_path_connected {M A : Set (Vector ι)} (hM : ValidModel M)
    (hAM : A ⊆ M) (hA : IsPathConnected A) (select : Vector ι → Vector ι)
    (hselect : ∀ p, Probability p → Optimal M p (select p)) :
    IsPathConnected (SelectedRegion A select) := by
  have hcore : A ⊆ SelectedRegion A select := by
    intro q hq
    exact ⟨hM q (hAM hq), by simpa only [selector_at_model hM select hselect (hAM hq)] using hq⟩
  obtain ⟨q₀, hq₀⟩ := hA.nonempty
  refine ⟨q₀, hcore hq₀, ?_⟩
  intro p hp
  have hopt := hselect p hp.1
  have hseg : JoinedIn (SelectedRegion A select) p (select p) := by
    apply JoinedIn.ofLine (continuous_mix p (select p)).continuousOn
      (mix_zero p (select p)) (mix_one p (select p))
    rintro z ⟨t, ht, rfl⟩
    by_cases ht0 : t = 0
    · simpa [ht0] using hp
    have htp : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
    have hs := optimal_mix_strict hM hopt htp ht.2
    have he := strict_optimum_unique hs (hselect _ hs.1.1)
    exact ⟨hs.1.1, by simpa only [he] using hp.2⟩
  exact ((hA.joinedIn q₀ hq₀ (select p) hp.2).mono hcore).trans hseg.symm

theorem slide_continuous : Continuous (fun z : ℝ × (Vector ι × Vector ι) =>
    slide z.1 z.2) := by
  unfold slide mix
  fun_prop

theorem slide_preserves_incidence {M A : Set (Vector ι)} (hM : ValidModel M)
    {z : Vector ι × Vector ι} (hz : z ∈ Incidence M A) {t : ℝ}
    (ht : 0 ≤ t) (ht1 : t ≤ 1) : slide t z ∈ Incidence M A :=
  ⟨hz.1, optimal_mix hM hz.2 ht ht1⟩

theorem slide_endpoints (z : Vector ι × Vector ι) :
    slide 0 z = z ∧ slide 1 z = (z.2, z.2) := by
  rcases z with ⟨p, q⟩
  simp [slide]

theorem slide_fixes_diagonal (q : Vector ι) (t : ℝ) :
    slide t (q, q) = (q, q) := by simp [slide]

/-- In the saturated model every region is exactly its chosen core.  Thus
    arbitrary disconnected cores cannot satisfy a general connectedness theorem. -/
theorem saturated_region (A : Set (Vector ι)) (hA : A ⊆ simplex) :
    Region simplex A = A := by
  ext p
  constructor
  · rintro ⟨q, hq, hp⟩
    have hvalid : ValidModel (simplex : Set (Vector ι)) := fun _ h => h
    have he : q = p := strict_optimum_unique (model_point_strict hvalid hp.1) hp
    simpa only [he] using hq
  · intro hp
    exact ⟨p, hp, model_point_optimal (fun _ h => h) (hA hp)⟩

end
end MLRegions
