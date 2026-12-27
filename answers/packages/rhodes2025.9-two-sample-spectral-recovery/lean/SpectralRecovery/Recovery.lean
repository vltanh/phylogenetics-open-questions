import SpectralRecovery.Spectrum

/-!
# Recovery of finite positive, rate-separated edge profiles

An edge contributes its positive exponential density on one open lifetime
interval.  Its upper endpoint may be infinite.  The theorem compares arbitrary
finite families; it does not assume that their rates, endpoints, or numbers of
edges are already equal.
-/

noncomputable section

open scoped BigOperators

namespace SpectralRecovery

@[ext]
structure ExpEdge where
  rate : ℝ
  birth : ℝ
  death : Option ℝ
  amplitude : ℝ

def ExpEdge.Active (e : ExpEdge) (t : ℝ) : Prop :=
  e.birth < t ∧ match e.death with
    | none => True
    | some d => t < d

def ExpEdge.Valid (e : ExpEdge) : Prop :=
  0 < e.rate ∧ 0 < e.amplitude ∧
    ∀ d, e.death = some d → e.birth < d

def ExpEdge.coeff (e : ExpEdge) (t : ℝ) : ℝ :=
  by
    classical
    exact if e.Active t then e.amplitude else 0

def profileDensity {ι : Type*} [Fintype ι] (E : ι → ExpEdge) (t : ℝ) : ℝ :=
  ∑ i, (E i).coeff t * Real.exp (-(E i).rate * t)

def rateCoefficient {ι : Type*} [Fintype ι] (E : ι → ExpEdge) (r t : ℝ) : ℝ :=
  ∑ i, if (E i).rate = r then (E i).coeff t else 0

def profileRates {ι : Type*} [Fintype ι] (E : ι → ExpEdge) : Finset ℝ :=
  Finset.univ.image (fun i => (E i).rate)

def profileEndpoints {ι : Type*} [Fintype ι] (E : ι → ExpEdge) : Finset ℝ :=
  Finset.univ.image (fun i => (E i).birth) ∪
    Finset.univ.biUnion (fun i => match (E i).death with
      | none => ∅
      | some d => {d})

theorem rate_mem_profileRates {ι : Type*} [Fintype ι]
    (E : ι → ExpEdge) (i : ι) : (E i).rate ∈ profileRates E := by
  classical
  exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩

theorem birth_mem_profileEndpoints {ι : Type*} [Fintype ι]
    (E : ι → ExpEdge) (i : ι) : (E i).birth ∈ profileEndpoints E := by
  classical
  exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)

theorem death_mem_profileEndpoints {ι : Type*} [Fintype ι]
    (E : ι → ExpEdge) (i : ι) (d : ℝ) (hd : (E i).death = some d) :
    d ∈ profileEndpoints E := by
  classical
  apply Finset.mem_union_right
  apply Finset.mem_biUnion.mpr
  exact ⟨i, Finset.mem_univ i, by simp [hd]⟩

/-- A finite forbidden set leaves a nonempty gap around each point outside it. -/
theorem finite_endpoint_gap (B : Finset ℝ) (t : ℝ) :
    t ∉ B → ∃ a b, a < t ∧ t < b ∧ ∀ c ∈ B, c ≤ a ∨ b ≤ c := by
  classical
  induction B using Finset.induction_on with
  | empty =>
      intro _
      exact ⟨t - 1, t + 1, by linarith, by linarith, by simp⟩
  | @insert c B hc ih =>
      intro ht
      have htB : t ∉ B := fun h => ht (Finset.mem_insert_of_mem h)
      have hct : c ≠ t := by
        intro h
        subst c
        exact ht (Finset.mem_insert_self t B)
      obtain ⟨a, b, hat, htb, hgap⟩ := ih htB
      rcases lt_or_gt_of_ne hct with hct | htc
      · refine ⟨max a c, b, max_lt hat hct, htb, ?_⟩
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact Or.inl (le_max_right a x)
        · rcases hgap x hx with hxa | hbx
          · exact Or.inl (hxa.trans (le_max_left a c))
          · exact Or.inr hbx
      · refine ⟨a, min b c, hat, lt_min htb htc, ?_⟩
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact Or.inr (min_le_right b x)
        · rcases hgap x hx with hxa | hbx
          · exact Or.inl hxa
          · exact Or.inr ((min_le_left b c).trans hbx)

/-- Every nonempty real interval contains a point avoiding any finite set. -/
theorem interval_avoids_finite (B : Finset ℝ) :
    ∀ a b : ℝ, a < b → ∃ t, a < t ∧ t < b ∧ t ∉ B := by
  classical
  induction B using Finset.induction_on with
  | empty =>
      intro a b hab
      exact ⟨(a + b) / 2, by linarith, by linarith, by simp⟩
  | @insert c B hc ih =>
      intro a b hab
      by_cases hac : a < c
      · obtain ⟨t, hat, htu, htB⟩ := ih a (min b c) (lt_min hab hac)
        refine ⟨t, hat, htu.trans_le (min_le_left b c), ?_⟩
        have htc : t < c := htu.trans_le (min_le_right b c)
        simp only [Finset.mem_insert, not_or]
        exact ⟨ne_of_lt htc, htB⟩
      · obtain ⟨t, hat, htb, htB⟩ := ih a b hab
        refine ⟨t, hat, htb, ?_⟩
        have hct : c < t := (le_of_not_gt hac).trans_lt hat
        simp only [Finset.mem_insert, not_or]
        exact ⟨ne_of_gt hct, htB⟩

theorem active_constant_on_gap (e : ExpEdge) {a b s t : ℝ}
    (hs : s ∈ Set.Ioo a b) (ht : t ∈ Set.Ioo a b)
    (hb : e.birth ≤ a ∨ b ≤ e.birth)
    (hd : ∀ d, e.death = some d → d ≤ a ∨ b ≤ d) :
    e.Active s ↔ e.Active t := by
  have hbirth : e.birth < s ↔ e.birth < t := by
    rcases hb with hb | hb
    · constructor <;> intro _ <;> linarith [hs.1, ht.1]
    · constructor <;> intro h <;> linarith [hs.2, ht.2]
  cases hdeath : e.death with
  | none => simpa [ExpEdge.Active, hdeath] using hbirth
  | some d =>
      have hdeath' : s < d ↔ t < d := by
        rcases hd d hdeath with h | h
        · constructor <;> intro h' <;> linarith [hs.1, ht.1]
        · constructor <;> intro _ <;> linarith [hs.2, ht.2]
      simpa [ExpEdge.Active, hdeath] using and_congr hbirth hdeath'

theorem coefficient_constant_on_gap {ι : Type*} [Fintype ι]
    (E : ι → ExpEdge) {a b s t : ℝ}
    (hs : s ∈ Set.Ioo a b) (ht : t ∈ Set.Ioo a b)
    (hgap : ∀ c ∈ profileEndpoints E, c ≤ a ∨ b ≤ c) (r : ℝ) :
    rateCoefficient E r s = rateCoefficient E r t := by
  classical
  apply Finset.sum_congr rfl
  intro i _
  have hi : (E i).Active s ↔ (E i).Active t :=
    active_constant_on_gap (E i) hs ht
      (hgap _ (birth_mem_profileEndpoints E i))
      (fun d hd => hgap d (death_mem_profileEndpoints E i d hd))
  simp [ExpEdge.coeff, hi]

/-- Regroup the density over any finite superset of the actual rate set. -/
theorem profileDensity_group_rates {ι : Type*} [Fintype ι]
    (E : ι → ExpEdge) (R : Finset ℝ)
    (hR : ∀ i, (E i).rate ∈ R) (t : ℝ) :
    profileDensity E t =
      ∑ r : ↥R, rateCoefficient E r t * Real.exp (-(r : ℝ) * t) := by
  classical
  symm
  simp only [rateCoefficient, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  let ri : ↥R := ⟨(E i).rate, hR i⟩
  calc
    (∑ r : ↥R, (if (E i).rate = (r : ℝ) then (E i).coeff t else 0) *
        Real.exp (-(r : ℝ) * t)) =
      (if (E i).rate = (ri : ℝ) then (E i).coeff t else 0) *
        Real.exp (-(ri : ℝ) * t) := by
      apply Finset.sum_eq_single ri
      · intro r _ hr
        have hne : (E i).rate ≠ (r : ℝ) := by
          intro h
          apply hr
          exact Subtype.ext h.symm
        simp [hne]
      · intro h
        exact (h (Finset.mem_univ ri)).elim
    _ = (E i).coeff t * Real.exp (-(E i).rate * t) := by simp [ri]

theorem rateCoefficient_at_edge {ι : Type*} [Fintype ι]
    (E : ι → ExpEdge) (hsep : Function.Injective (fun i => (E i).rate))
    (i : ι) (t : ℝ) : rateCoefficient E (E i).rate t = (E i).coeff t := by
  classical
  unfold rateCoefficient
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    have hne : (E j).rate ≠ (E i).rate := fun h => hji (hsep h)
    simp [hne]
  · intro h
    exact (h (Finset.mem_univ i)).elim

/-- Equal densities determine each rate coefficient at every non-endpoint.
The two rate sets need not be known or equal in advance. -/
theorem equal_density_rate_coefficients {ι κ : Type*} [Fintype ι] [Fintype κ]
    (E : ι → ExpEdge) (F : κ → ExpEdge)
    (heq : ∀ t, t ∉ profileEndpoints E ∪ profileEndpoints F →
      profileDensity E t = profileDensity F t)
    {t : ℝ} (ht : t ∉ profileEndpoints E ∪ profileEndpoints F)
    (r : ℝ) (hr : r ∈ profileRates E ∪ profileRates F) :
    rateCoefficient E r t = rateCoefficient F r t := by
  classical
  let R := profileRates E ∪ profileRates F
  obtain ⟨a, b, hat, htb, hgap⟩ :=
    finite_endpoint_gap (profileEndpoints E ∪ profileEndpoints F) t ht
  have hEa : ∀ c ∈ profileEndpoints E, c ≤ a ∨ b ≤ c :=
    fun c hc => hgap c (Finset.mem_union_left _ hc)
  have hFa : ∀ c ∈ profileEndpoints F, c ≤ a ∨ b ≤ c :=
    fun c hc => hgap c (Finset.mem_union_right _ hc)
  have hER : ∀ i, (E i).rate ∈ R :=
    fun i => Finset.mem_union_left _ (rate_mem_profileRates E i)
  have hFR : ∀ j, (F j).rate ∈ R :=
    fun j => Finset.mem_union_right _ (rate_mem_profileRates F j)
  have hinj : Function.Injective (fun z : ↥R => -(z : ℝ)) := by
    intro x y h
    apply Subtype.ext
    linarith
  have hz : (fun z : ↥R => rateCoefficient E z t - rateCoefficient F z t) = 0 := by
    apply finite_exp_coefficients_unique_fintype
      (fun z : ↥R => -(z : ℝ))
      (fun z : ↥R => rateCoefficient E z t - rateCoefficient F z t)
      hinj (hat.trans htb)
    intro s hs
    have hEs := coefficient_constant_on_gap E hs ⟨hat, htb⟩ hEa
    have hFs := coefficient_constant_on_gap F hs ⟨hat, htb⟩ hFa
    have hsB : s ∉ profileEndpoints E ∪ profileEndpoints F := by
      intro h
      rcases hgap s h with hsa | hbs
      · exact (not_le_of_gt hs.1) hsa
      · exact (not_le_of_gt hs.2) hbs
    have hd := heq s hsB
    rw [profileDensity_group_rates E R hER,
      profileDensity_group_rates F R hFR] at hd
    simp_rw [hEs, hFs] at hd
    simpa only [sub_mul, Finset.sum_sub_distrib] using sub_eq_zero.mpr hd
  have hc := congrFun hz (⟨r, hr⟩ : ↥R)
  exact sub_eq_zero.mp hc

/-- A valid edge has active points arbitrarily close to its lower endpoint,
even after removing a finite exceptional set. -/
theorem active_point_before (e : ExpEdge) (hv : e.Valid) (B : Finset ℝ)
    (u : ℝ) (hu : e.birth < u) :
    ∃ t, e.Active t ∧ t < u ∧ t ∉ B := by
  cases hd : e.death with
  | none =>
      obtain ⟨t, hbt, htu, htB⟩ := interval_avoids_finite B e.birth u hu
      exact ⟨t, by simp [ExpEdge.Active, hd, hbt], htu, htB⟩
  | some d =>
      have hbd := hv.2.2 d hd
      obtain ⟨t, hbt, htu, htB⟩ :=
        interval_avoids_finite B e.birth (min u d) (lt_min hu hbd)
      refine ⟨t, ?_, htu.trans_le (min_le_left u d), htB⟩
      exact ⟨hbt, by simpa [hd] using htu.trans_le (min_le_right u d)⟩

/-- Positive single-edge coefficients determine the whole edge record, even
when equality is only supplied away from finitely many exceptional points. -/
theorem edge_record_from_coefficients (e f : ExpEdge)
    (he : e.Valid) (hf : f.Valid) (B : Finset ℝ)
    (hr : e.rate = f.rate)
    (hc : ∀ t, t ∉ B → e.coeff t = f.coeff t) : e = f := by
  classical
  have hactive : ∀ t, t ∉ B → (e.Active t ↔ f.Active t) := by
    intro t ht
    have hh := hc t ht
    by_cases ha : e.Active t <;> by_cases hb : f.Active t
    · exact iff_of_true ha hb
    · simp only [ExpEdge.coeff, if_pos ha, if_neg hb] at hh
      exact (ne_of_gt he.2.1 hh).elim
    · simp only [ExpEdge.coeff, if_neg ha, if_pos hb] at hh
      exact (ne_of_gt hf.2.1 hh.symm).elim
    · exact iff_of_false ha hb
  have hbirth : e.birth = f.birth := by
    apply le_antisymm
    · by_contra h
      have hfe : f.birth < e.birth := lt_of_not_ge h
      obtain ⟨t, hfa, hte, htB⟩ := active_point_before f hf B e.birth hfe
      have hea := (hactive t htB).mpr hfa
      exact (not_lt_of_ge hte.le) hea.1
    · by_contra h
      have hef : e.birth < f.birth := lt_of_not_ge h
      obtain ⟨t, hea, htf, htB⟩ := active_point_before e he B f.birth hef
      have hfa := (hactive t htB).mp hea
      exact (not_lt_of_ge htf.le) hfa.1
  have hamp : e.amplitude = f.amplitude := by
    obtain ⟨t, hea, _, htB⟩ := active_point_before e he B (e.birth + 1) (by linarith)
    have hfa := (hactive t htB).mp hea
    simpa only [ExpEdge.coeff, if_pos hea, if_pos hfa] using hc t htB
  have hdeath : e.death = f.death := by
    cases hed : e.death with
    | none =>
        cases hfd : f.death with
        | none => rfl
        | some d =>
            obtain ⟨t, hlt, _, htB⟩ :=
              interval_avoids_finite B (max e.birth d) (max e.birth d + 1) (by linarith)
            have hea : e.Active t := by
              refine ⟨(le_max_left e.birth d).trans_lt hlt, ?_⟩
              simp [hed]
            have hfa := (hactive t htB).mp hea
            have htd : t < d := by simpa [ExpEdge.Active, hfd] using hfa.2
            have hdt : d < t := (le_max_right e.birth d).trans_lt hlt
            exact (not_lt_of_ge hdt.le htd).elim
    | some d =>
        cases hfd : f.death with
        | none =>
            obtain ⟨t, hlt, _, htB⟩ :=
              interval_avoids_finite B (max f.birth d) (max f.birth d + 1) (by linarith)
            have hfa : f.Active t := by
              refine ⟨(le_max_left f.birth d).trans_lt hlt, ?_⟩
              simp [hfd]
            have hea := (hactive t htB).mpr hfa
            have htd : t < d := by simpa [ExpEdge.Active, hed] using hea.2
            have hdt : d < t := (le_max_right f.birth d).trans_lt hlt
            exact (not_lt_of_ge hdt.le htd).elim
        | some u =>
            have hdu : d = u := by
              apply le_antisymm
              · by_contra h
                have hud : u < d := lt_of_not_ge h
                have hbd : e.birth < d := he.2.2 d hed
                obtain ⟨t, hlt, htd, htB⟩ :=
                  interval_avoids_finite B (max e.birth u) d (max_lt hbd hud)
                have hea : e.Active t :=
                  ⟨(le_max_left e.birth u).trans_lt hlt, by simpa [hed] using htd⟩
                have hfa := (hactive t htB).mp hea
                have htu : t < u := by simpa [ExpEdge.Active, hfd] using hfa.2
                have hut : u < t := (le_max_right e.birth u).trans_lt hlt
                exact not_lt_of_ge hut.le htu
              · by_contra h
                have hdu : d < u := lt_of_not_ge h
                have hbu : f.birth < u := hf.2.2 u hfd
                obtain ⟨t, hlt, htu, htB⟩ :=
                  interval_avoids_finite B (max f.birth d) u (max_lt hbu hdu)
                have hfa : f.Active t :=
                  ⟨(le_max_left f.birth d).trans_lt hlt, by simpa [hfd] using htu⟩
                have hea := (hactive t htB).mpr hfa
                have htd : t < d := by simpa [ExpEdge.Active, hed] using hea.2
                have hdt : d < t := (le_max_right f.birth d).trans_lt hlt
                exact not_lt_of_ge hdt.le htd
            simpa [hed, hfd, hdu]
  apply ExpEdge.ext <;> assumption

/-- Each edge has a unique matching record in every separated positive family
with the same density. -/
theorem recover_one_edge {ι κ : Type*} [Fintype ι] [Fintype κ]
    (E : ι → ExpEdge) (F : κ → ExpEdge)
    (hE : ∀ i, (E i).Valid) (hF : ∀ j, (F j).Valid)
    (hEs : Function.Injective (fun i => (E i).rate))
    (hFs : Function.Injective (fun j => (F j).rate))
    (heq : ∀ t, t ∉ profileEndpoints E ∪ profileEndpoints F →
      profileDensity E t = profileDensity F t) (i : ι) :
    ∃! j, E i = F j := by
  classical
  let B := profileEndpoints E ∪ profileEndpoints F
  have hr : (E i).rate ∈ profileRates E ∪ profileRates F :=
    Finset.mem_union_left _ (rate_mem_profileRates E i)
  have hall : ∀ t, t ∉ B →
      rateCoefficient E (E i).rate t = rateCoefficient F (E i).rate t :=
    fun t ht => equal_density_rate_coefficients E F heq ht (E i).rate hr
  obtain ⟨t, hit, _, htB⟩ :=
    active_point_before (E i) (hE i) B ((E i).birth + 1) (by linarith)
  have hc := hall t htB
  rw [rateCoefficient_at_edge E hEs i] at hc
  have hex : ∃ j, (F j).rate = (E i).rate := by
    by_contra h
    have hn : ∀ j, (F j).rate ≠ (E i).rate := by simpa using h
    have hz : rateCoefficient F (E i).rate t = 0 := by
      simp [rateCoefficient, hn]
    rw [hz] at hc
    have hp : 0 < (E i).coeff t := by simpa [ExpEdge.coeff, hit] using (hE i).2.1
    exact ne_of_gt hp hc
  obtain ⟨j, hj⟩ := hex
  have hm : E i = F j := by
    apply edge_record_from_coefficients (E i) (F j) (hE i) (hF j) B hj.symm
    intro s hs
    have h := hall s hs
    rw [rateCoefficient_at_edge E hEs i, ← hj, rateCoefficient_at_edge F hFs j] at h
    exact h
  refine ⟨j, hm, ?_⟩
  intro k hk
  apply hFs
  change (F k).rate = (F j).rate
  rw [← hk, ← hm]

/-- Complete two-model identification, allowing different finite index types
and different numbers of edges a priori. -/
theorem separated_profiles_identifiable {ι κ : Type*} [Fintype ι] [Fintype κ]
    (E : ι → ExpEdge) (F : κ → ExpEdge)
    (hE : ∀ i, (E i).Valid) (hF : ∀ j, (F j).Valid)
    (hEs : Function.Injective (fun i => (E i).rate))
    (hFs : Function.Injective (fun j => (F j).rate))
    (heq : ∀ t, t ∉ profileEndpoints E ∪ profileEndpoints F →
      profileDensity E t = profileDensity F t) :
    (∀ i, ∃! j, E i = F j) ∧ (∀ j, ∃! i, F j = E i) := by
  exact ⟨fun i => recover_one_edge E F hE hF hEs hFs heq i,
    fun j => recover_one_edge F E hF hE hFs hEs
      (fun t ht => (heq t (by simpa [Finset.union_comm] using ht)).symm) j⟩

/-- With vertices indexed by their distinct ages, edge incidence is determined
by the recovered lifetime endpoints. -/
def ExpEdge.Follows (e f : ExpEdge) : Prop := e.death = some f.birth

theorem recovered_incidence (e₁ e₂ f₁ f₂ : ExpEdge)
    (h₁ : e₁ = f₁) (h₂ : e₂ = f₂) : e₁.Follows e₂ ↔ f₁.Follows f₂ := by
  subst f₁
  subst f₂
  rfl

end SpectralRecovery
