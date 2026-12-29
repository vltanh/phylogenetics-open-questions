module

public import CladeLengths.Defs

@[expose] public noncomputable section

namespace CladeLengths

open Phylogenetics Finset Filter Topology

variable {X : Type*} [Fintype X] [DecidableEq X]

lemma absorption_support {F G : Finset (Finset X)} (hF : IsForest F)
    (h : kingmanAbsorption F G ≠ 0) :
    IsForest G ∧ F ⊆ G ∧ lineages G = lineages F := by
  rw [kingmanAbsorption_apply hF] at h
  split_ifs at h with h0 hGF h1
  · subst hGF
    exact ⟨hF, subset_rfl, rfl⟩
  · exact absurd rfl h
  · obtain ⟨h1, h2, h3, -⟩ := jumpMatrix_pow_support hF h
    exact ⟨h1, h2, h3⟩
  · exact absurd rfl h

lemma axisKernel_support {e A : Finset X} {t : ℝ}
    {F G : Finset (Finset X)} (hF : IsForest F)
    (h : axisKernel e t A F G ≠ 0) :
    IsForest G ∧ F ⊆ G ∧ lineages G = lineages F := by
  unfold axisKernel at h
  split_ifs at h
  · have hs := kingmanTransition_support hF h
    exact ⟨hs.1, hs.2.1, hs.2.2.1⟩
  · exact absorption_support hF h

lemma absorbed_root_mem {F G : Finset (Finset X)} (hF : IsForest F)
    (hFne : (lineages F).Nonempty) (h : kingmanAbsorption F G ≠ 0) :
    lineages F ∈ G := by
  have hs := absorption_support hF h
  have hk : #(roots G) = 1 := by
    rw [kingmanAbsorption_apply hF] at h
    split_ifs at h with h0 hGF h1
    · have : roots F = ∅ := card_eq_zero.mp h0
      have : lineages F = ∅ := by rw [← lineages_roots, this]; simp [lineages]
      exact False.elim (hFne.ne_empty this)
    · exact False.elim (h rfl)
    · exact h1
    · exact False.elim (h rfl)
  rw [← hs.2.2]
  exact lineages_mem_of_card_roots_eq_one hk

/-- Every supported boundary forest has all earlier species clades except
the single distinguished edge. -/
theorem axisForestDist_support {H : Finset (Finset X)} (hH : IsHierarchy H)
    (e : Finset X) (t : ℝ) {A : Finset X} (hA : A ∈ H)
    {G : Finset (Finset X)} (hG : axisForestDist H e t A G ≠ 0) :
    IsForest G ∧ sampledForest id A ⊆ G ∧ lineages G = A ∧
      ∀ C ∈ H, C ⊆ A → C ≠ e → C ∈ G := by
  induction A using Finset.strongInduction generalizing G with
  | H A ih =>
  rw [axisForestDist] at hG
  obtain ⟨f, -, hf⟩ := exists_ne_zero_of_sum_ne_zero hG
  have hprod := left_ne_zero_of_mul hf
  have hfB : ∀ B : childClusters H A,
      IsForest (f B) ∧ sampledForest id B ⊆ f B ∧ lineages (f B) = (B : Finset X) ∧
        ∀ C ∈ H, C ⊆ B → C ≠ e → C ∈ f B := by
    intro B
    have hBmem := mem_childClusters.1 B.2
    exact ih B hBmem.2.1 hBmem.1 (prod_ne_zero_iff.1 hprod B (mem_univ _))
  have hfB' : ∀ B : childClusters H A,
      IsForest (f B) ∧ lineages (f B) = univ.filter (fun l => id l ∈ (B : Finset X)) := by
    intro B
    simpa using ⟨(hfB B).1, (hfB B).2.2.1⟩
  obtain ⟨hF, hSF, hLF⟩ := hH.isForest_entering f hfB'
  have hLF' : lineages (univ.sup f ∪ sampledForest id A) = A := by simpa using hLF
  have hk := right_ne_zero_of_mul hf
  obtain ⟨hG1, hG2, hG3⟩ := axisKernel_support hF hk
  refine ⟨hG1, hSF.trans hG2, hG3.trans hLF', ?_⟩
  intro C hC hCA hCe
  rcases hCA.eq_or_ssubset with hEq | hCA
  · subst C
    have hk' : kingmanAbsorption (univ.sup f ∪ sampledForest id A) G ≠ 0 := by
      simpa [axisKernel, hCe] using hk
    have hn : (lineages (univ.sup f ∪ sampledForest id A)).Nonempty := by
      rw [hLF']; exact hH.2.2.1 A hA
    have hmem := absorbed_root_mem hF hn hk'
    rw [hLF'] at hmem
    exact hmem
  · obtain ⟨B, hB, hCB⟩ := hH.exists_mem_childClusters_superset hC hCA
    have hc : C ∈ f ⟨B, hB⟩ := (hfB ⟨B, hB⟩).2.2.2 C hC hCB hCe
    exact hG2 (mem_union_left _ (Finset.mem_sup.2 ⟨⟨B, hB⟩, mem_univ _, hc⟩))


/-- Convergence for any rates of divergence on the other edges. -/
theorem boundary_limit {H : Finset (Finset X)} (hH : IsHierarchy H)
    {e : Finset X} (he : e ≠ univ) (t : ℝ) (len : ℝ → Finset X → ℝ)
    (hfixed : ∀ u, len u e = t)
    (hlong : ∀ B ∈ H, B ≠ e → B ≠ univ → Tendsto (fun u => len u B) atTop atTop)
    {A : Finset X} (hA : A ∈ H) (G : Finset (Finset X)) :
    Tendsto (fun u => forestDist H (len u) id A G) atTop
      (𝓝 (axisForestDist H e t A G)) := by
  induction A using Finset.strongInduction generalizing G with
  | H A ih =>
  have unfoldA (u : ℝ) : forestDist H (len u) id A G =
      ∑ f : childClusters H A → Finset (Finset X),
        (∏ B : childClusters H A, forestDist H (len u) id B (f B)) *
        populationKernel (len u) A (univ.sup f ∪ sampledForest id A) G := by
    rw [forestDist]
  simp_rw [unfoldA]
  rw [axisForestDist]
  refine tendsto_finsetSum _ (fun f _ => ?_)
  have hp : Tendsto (fun u => ∏ B : childClusters H A, forestDist H (len u) id B (f B))
      atTop (𝓝 (∏ B : childClusters H A, axisForestDist H e t B (f B))) := by
    refine tendsto_finsetProd _ (fun B _ => ?_)
    exact ih B (mem_childClusters.1 B.2).2.1 (mem_childClusters.1 B.2).1 _
  let F := univ.sup f ∪ sampledForest id A
  by_cases hF : IsForest F
  · refine hp.mul ?_
    by_cases hroot : A = univ
    · subst A
      simp only [populationKernel, axisKernel, ite_eq_right (Ne.symm he)]
      exact tendsto_const_nhds
    by_cases hspecial : A = e
    · subst A
      simp only [populationKernel, axisKernel, ite_eq_right he, hfixed]
      exact tendsto_const_nhds
    simp only [populationKernel, axisKernel, ite_eq_right hspecial, ite_eq_right hroot]
    exact (tendsto_kingmanTransition hF G).comp (hlong A hA hspecial hroot)
  · have vanish (u : ℝ) :
        ∏ B : childClusters H A, forestDist H (len u) id B (f B) = 0 := by
      by_contra hn
      apply hF
      refine (hH.isForest_entering f (s := id) ?_).1
      intro B
      obtain ⟨h, -, hl⟩ := forestDist_support hH (len u) id (mem_childClusters.1 B.2).1
        (prod_ne_zero_iff.1 hn B (mem_univ _))
      exact ⟨h, hl⟩
    simp_rw [vanish] at hp ⊢
    rw [tendsto_nhds_unique hp tendsto_const_nhds]
    simp only [zero_mul]
    exact tendsto_const_nhds

theorem axis_limit {H : Finset (Finset X)} (hH : IsHierarchy H)
    {e : Finset X} (he : e ≠ univ) (t : ℝ)
    {A : Finset X} (hA : A ∈ H) (G : Finset (Finset X)) :
    Tendsto (fun u => forestDist H (axisLength e t u) id A G) atTop
      (𝓝 (axisForestDist H e t A G)) := by
  apply boundary_limit hH he t _ (fun u => by simp [axisLength]) _ hA G
  intro B _ hne _
  simp only [axisLength, ite_eq_right hne]
  exact tendsto_id

theorem axis_law {H : Finset (Finset X)} (hH : IsHierarchy H)
    {e : Finset X} (he : e ≠ univ) {t : ℝ} (ht : 0 ≤ t)
    {A : Finset X} (hA : A ∈ H) :
    (∀ G, 0 ≤ axisForestDist H e t A G) ∧ ∑ G, axisForestDist H e t A G = 1 := by
  constructor
  · intro G
    refine ge_of_tendsto (axis_limit hH he t hA G) ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with u hu
    apply forestDist_nonneg hH _ id hA G
    intro B _
    unfold axisLength
    split <;> assumption
  · have hlim := tendsto_finsetSum univ (fun G _ => axis_limit hH he t hA G)
    simp_rw [forestDist_sum hH _ id hA] at hlim
    exact tendsto_nhds_unique hlim tendsto_const_nhds

/-- A triple isolates a binary edge in any forest containing the other species clusters. -/
theorem isolating_triple {H : Finset (Finset X)} (hb : IsBinaryHierarchy H)
    {e : Finset X} (hmem : e ∈ H) (he : e ≠ univ) (hcard : 2 ≤ #e) :
    ∃ a ∈ e, ∃ b ∈ e, ∃ c ∉ e, a ≠ b ∧
      ∀ G : Finset (Finset X), IsForest G → (∀ D ∈ H, D ≠ e → D ∈ G) →
        ∀ D ∈ G, a ∈ D → b ∈ D → c ∉ D → D = e := by
  have hh := hb.1
  obtain ⟨A,hA,B,hB,hAB,hab⟩ := hb.2 e hmem hcard
  obtain ⟨a,ha⟩ := hh.2.2.1 _ hA
  obtain ⟨b,hb'⟩ := hh.2.2.1 _ hB
  have hca := hh.childClusters_eq_pair hA hB hAB hab
  have hAe := (mem_childClusters.mp (show A ∈ childClusters H e by simp [hca])).2.1
  have hBe := (mem_childClusters.mp (show B ∈ childClusters H e by simp [hca])).2.1
  let P := parentCluster H e
  have hp : P ∈ H := hh.parentCluster_mem hmem he
  have hs : e ⊂ P := hh.ssubset_parentCluster hmem he
  have hside : ∃ S ∈ H, Disjoint e S ∧ e ∪ S = P := by
    obtain ⟨U,hU,V,hV,hd,hUV⟩ := hb.2 P hp (hcard.trans (card_le_card hs.1))
    have hm : e ∈ childClusters H P := hh.mem_childClusters_parentCluster hmem he
    rw [hh.childClusters_eq_pair hU hV hd hUV, mem_insert, mem_singleton] at hm
    rcases hm with rfl | rfl
    · exact ⟨V,hV,hd,hUV⟩
    · exact ⟨U,hU,hd.symm, (union_comm _ _).trans hUV⟩
  obtain ⟨S,hS,hd,heS⟩ := hside
  obtain ⟨c,hc⟩ := hh.2.2.1 _ hS
  have hce : c ∉ e := disjoint_left.mp hd.symm hc
  have hcp : c ∈ P := heS ▸ mem_union_right _ hc
  have hne : a ≠ b := fun h => disjoint_left.mp hAB ha (h.symm ▸ hb')
  refine ⟨a,hAe.1 ha,b,hBe.1 hb',c,hce,hne,?_⟩
  intro G hg hgH D hD haD hbD hcD
  have hpG := hgH P hp (Finset.ssubset_iff_subset_ne.mp hs).2.symm
  have haG := hgH A hA (Finset.ssubset_iff_subset_ne.mp hAe).2
  have hbG := hgH B hB (Finset.ssubset_iff_subset_ne.mp hBe).2
  have hsG := hgH S hS (fun h => hce (h ▸ hc))
  have hAD : A ⊆ D := by
    rcases hg.2 A haG D hD with h|h|h
    · exact h
    · exact False.elim (disjoint_left.mp hAB (h hbD) hb')
    · exact False.elim (disjoint_left.mp h ha haD)
  have hBD : B ⊆ D := by
    rcases hg.2 B hbG D hD with h|h|h
    · exact h
    · exact False.elim (disjoint_left.mp hAB ha (h haD))
    · exact False.elim (disjoint_left.mp h hb' hbD)
  have hDP : D ⊆ P := by
    rcases hg.2 D hD P hpG with h|h|h
    · exact h
    · exact False.elim (hcD (h hcp))
    · exact False.elim (disjoint_left.mp h haD (hs.1 (hAe.1 ha)))
  have hDS : Disjoint D S := by
    rcases hg.2 D hD S hsG with h|h|h
    · exact False.elim (disjoint_left.mp hd (hAe.1 ha) (h haD))
    · exact False.elim (hcD (h hc))
    · exact h
  apply Subset.antisymm _ (show e ⊆ D by rw [← hab]; exact union_subset hAD hBD)
  intro x hx
  have hxp := hDP hx
  rw [← heS, mem_union] at hxp
  exact hxp.resolve_right (disjoint_left.mp hDS hx)

lemma isolating_formula {H : Finset (Finset X)} (hH : IsHierarchy H)
    {e : Finset X} (hmem : e ∈ H) {a b c : X} (ha : a ∈ e) (hb : b ∈ e)
    (hc : c ∉ e) (hab : a ≠ b)
    (hiso : ∀ D ∈ H, a ∈ D → b ∈ D → c ∉ D → D = e)
    (len : Finset X → ℝ) (hpos : ∀ D ∈ H, D ≠ univ → 0 < len D) :
    (∑ G : Finset (Finset X), if ∃ D ∈ G, a ∈ D ∧ b ∈ D ∧ c ∉ D then
      forestDist H len id univ G else 0) = 1 - 2 / 3 * Real.exp (-len e) := by
  let σ : SpeciesTree X := ⟨H,hH.1,hH.2.1,hH.2.2.1,hH.2.2.2,len,hpos⟩
  have hac : a ≠ c := fun h => hc (h ▸ ha)
  have hbc : b ≠ c := fun h => hc (h ▸ hb)
  have hfilter : (σ.clusters.filter (fun D => a ∈ D ∧ b ∈ D ∧ c ∉ D)) = {e} := by
    ext D
    rw [mem_filter, mem_singleton]
    exact ⟨fun h => hiso _ h.1 h.2.1 h.2.2.1 h.2.2.2, fun h => h.symm ▸ ⟨hmem,ha,hb,hc⟩⟩
  have hf := (Allman2011.triple_rootedTripleProb_of_resolved σ hab hac hbc
    ⟨e,hmem,ha,hb,hc⟩).1
  rw [hfilter, sum_singleton] at hf
  exact hf

theorem clade_upper {H : Finset (Finset X)} (hb : IsBinaryHierarchy H)
    {e : Finset X} (hmem : e ∈ H) (he : e ≠ univ) (hcard : 2 ≤ #e)
    (len : Finset X → ℝ) (hpos : ∀ D ∈ H, D ≠ univ → 0 < len D) :
    cladeMass H len e ≤ 1 - 2 / 3 * Real.exp (-len e) := by
  obtain ⟨a, ha, b, hb', c, hc, hab, hi⟩ := isolating_triple hb hmem he hcard
  have hh := hb.1
  have hf : IsForest H := ⟨hh.2.2.1,hh.2.2.2⟩
  rw [← isolating_formula hh hmem ha hb' hc hab (hi H hf (fun _ h _ => h)) len hpos]
  refine sum_le_sum (fun G _ => ?_)
  by_cases h : e ∈ G
  · have hw : ∃ D ∈ G, a ∈ D ∧ b ∈ D ∧ c ∉ D := ⟨e,h,ha,hb',hc⟩
    rw [ite_eq_left h, ite_eq_left hw]
  rw [ite_eq_right h]
  split
  · exact forestDist_nonneg_of_ne_univ hh (fun D hD hn => (hpos D hD hn).le) id hh.1 G
  exact le_rfl

theorem clade_limit {H : Finset (Finset X)} (hH : IsHierarchy H)
    {e : Finset X} (he : e ≠ univ) (t : ℝ) (len : ℝ → Finset X → ℝ)
    (hfixed : ∀ u, len u e = t)
    (hlong : ∀ B ∈ H, B ≠ e → B ≠ univ → Tendsto (fun u => len u B) atTop atTop)
    (C : Finset X) :
    Tendsto (fun u => cladeMass H (len u) C) atTop (𝓝 (boundaryMass H e t C)) := by
  unfold cladeMass boundaryMass
  refine tendsto_finsetSum _ (fun G _ => ?_)
  by_cases h : C ∈ G
  · simp only [ite_eq_left h]
    exact boundary_limit hH he t len hfixed hlong hH.1 G
  simp only [ite_eq_right h]
  exact tendsto_const_nhds

theorem boundary_clade {H : Finset (Finset X)} (hb : IsBinaryHierarchy H)
    {e : Finset X} (hmem : e ∈ H) (he : e ≠ univ) (hcard : 2 ≤ #e)
    {t : ℝ} (ht : 0 < t) {C : Finset X} (hC : C ∈ H) :
    boundaryMass H e t C = if C = e then 1 - 2 / 3 * Real.exp (-t) else 1 := by
  have hh := hb.1
  by_cases h : C = e
  · subst C
    rw [ite_eq_left rfl]
    obtain ⟨a, ha, b, hb', c, hc, hab, hi⟩ := isolating_triple hb hmem he hcard
    have hf : IsForest H := ⟨hh.2.2.1,hh.2.2.2⟩
    let T : Finset (Finset X) → Prop := fun G => ∃ D ∈ G, a ∈ D ∧ b ∈ D ∧ c ∉ D
    let : DecidablePred T := fun G => inferInstanceAs (Decidable (∃ D ∈ G, a ∈ D ∧ b ∈ D ∧ c ∉ D))
    have hs : boundaryMass H e t e =
        ∑ G, if T G then axisForestDist H e t univ G else 0 := by
      refine sum_congr rfl (fun G _ => ?_)
      by_cases hg : axisForestDist H e t univ G = 0
      · simp only [hg, ite_self]
      have hg' := axisForestDist_support hh e t hh.1 hg
      have iffG : T G ↔ e ∈ G := by
        refine ⟨?_, fun hm => ⟨e, hm, ha, hb', hc⟩⟩
        rintro ⟨B,hB,ha',hb'',hc'⟩
        have heq := hi G hg'.1 (fun D hm hn => hg'.2.2.2 D hm (subset_univ _) hn)
          B hB ha' hb'' hc'
        exact heq ▸ hB
      simp only [iffG]
    rw [hs]
    have hlim : Tendsto (fun u => ∑ G, if T G then forestDist H (axisLength e t u) id univ G
        else 0) atTop (𝓝 (∑ G, if T G then axisForestDist H e t univ G else 0)) := by
      refine tendsto_finsetSum _ (fun G _ => ?_)
      by_cases hg : T G
      · simp only [ite_eq_left hg]
        exact axis_limit hh he t hh.1 G
      simp only [ite_eq_right hg]
      exact tendsto_const_nhds
    apply tendsto_nhds_unique hlim
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
    have hp : ∀ B ∈ H, B ≠ univ → 0 < axisLength e t u B := by
      intro B _ _
      unfold axisLength
      split <;> assumption
    have hz := isolating_formula hh hmem ha hb' hc hab (hi H hf (fun _ h _ => h))
      (axisLength e t u) hp
    rw [show axisLength e t u e = t by simp [axisLength]] at hz
    exact hz.symm
  rw [ite_eq_right h, ← (axis_law hh he ht.le hh.1).2]
  refine sum_congr rfl (fun G _ => ?_)
  by_cases hg : axisForestDist H e t univ G = 0
  · simp only [hg, ite_self]
  exact ite_eq_left ((axisForestDist_support hh e t hh.1 hg).2.2.2 C hC (subset_univ _) h)

end CladeLengths
