import CherryMRP.Binary

namespace CherryMRP
noncomputable section
open scoped BigOperators
variable {α : Type*} [DecidableEq α]

theorem star_matching_source {X : Finset α} {M : Family α}
    (hn : 3 ≤ X.card) (hMX : M ⊆ pairs X) (hM : Matching M) :
    CherrySource X (starMatching X M) := by
  have hX : X.Nonempty := Finset.card_pos.mp (by omega)
  refine ⟨star_matching_hierarchy hX hMX hM, ?_⟩
  intro C hC
  rcases Finset.mem_filter.mp hC with ⟨hCS, hc, hne⟩
  rcases mem_starMatching.mp hCS with hEq | ⟨x, hx, hEq⟩ | hCM
  · exact False.elim (hne hEq)
  · subst C
    simp at hc
  · exact hM.1 C hCM

theorem source_clusters_eq_cherries {X : Finset α} {H : Family α}
    (hn : 3 ≤ X.card) (hH : CherrySource X H) :
    nontrivialClusters X H = cherries X H := by
  ext e
  constructor
  · intro he
    have hecard := hH.2 e he
    have heH := (Finset.mem_filter.mp he).1
    apply Finset.mem_filter.mpr
    exact ⟨mem_pairs.mpr ⟨(hH.1.2.2.1 e heH).2, hecard⟩, heH⟩
  · intro he
    rcases Finset.mem_filter.mp he with ⟨heX, heH⟩
    have hecard := (mem_pairs.mp heX).2
    apply Finset.mem_filter.mpr
    refine ⟨heH, by omega, ?_⟩
    intro hEq
    subst e
    omega

/-- Source columns, including repeats and rational source weights, aggregate exactly. -/
theorem profile_score_bridge {ι : Type*} (I : Finset ι) (a : ι → ℚ)
    (X : Finset α) (input : ι → Family α) (H : Family α)
    (hn : 3 ≤ X.card) (hinput : ∀ i ∈ I, CherrySource X (input i)) :
    profileScore I a X input H = mrpScore X (profileWeight I a X input) H := by
  classical
  unfold profileScore mrpScore profileWeight
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  rw [source_clusters_eq_cherries hn (hinput i hi)]
  unfold cherries
  rw [Finset.sum_filter, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e he
  have hnont : e ∈ nontrivialClusters X (input i) ↔ e ∈ input i := by
    rw [source_clusters_eq_cherries hn (hinput i hi)]
    exact cherries_mem he
  by_cases h : e ∈ input i
  · simp [h, hnont.mpr h, cherries, he]
  · have hh : e ∉ nontrivialClusters X (input i) := fun he => h (hnont.mp he)
    simp [h, hh, cherries, he]

theorem profile_weight_nonnegative {ι : Type*} (I : Finset ι) (a : ι → ℚ)
    (X : Finset α) (input : ι → Family α) (ha : ∀ i ∈ I, 0 ≤ a i) :
    Nonnegative X (profileWeight I a X input) := by
  intro e he
  unfold profileWeight
  apply Finset.sum_nonneg
  intro i hi
  split_ifs
  · exact ha i hi
  · exact le_rfl

/-- Every pair-weight graph is the exact column aggregation of genuine sources. -/
theorem pair_sources_realize (X : Finset α) (w : Finset α → ℚ)
    (hn : 3 ≤ X.card) :
    (∀ e ∈ pairs X, CherrySource X (starMatching X {e})) ∧
    (∀ e ∈ pairs X,
      profileWeight (pairs X) w X (fun f => starMatching X {f}) e = w e) := by
  classical
  have hsource : ∀ e ∈ pairs X, CherrySource X (starMatching X {e}) := by
    intro e he
    apply star_matching_source hn (Finset.singleton_subset_iff.mpr he)
    simp [Matching, (mem_pairs.mp he).2]
  refine ⟨hsource, ?_⟩
  intro e he
  unfold profileWeight
  calc
    (∑ f ∈ pairs X, if e ∈ nontrivialClusters X (starMatching X {f}) then w f else 0) =
        ∑ f ∈ pairs X, if f = e then w f else 0 := by
      apply Finset.sum_congr rfl
      intro f hf
      rw [source_clusters_eq_cherries hn (hsource f hf),
        star_matching_cherries hn (Finset.singleton_subset_iff.mpr hf)]
      simp [eq_comm]
    _ = w e := by simp [he]

end
end CherryMRP
