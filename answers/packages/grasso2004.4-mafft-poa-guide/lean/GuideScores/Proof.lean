module

public import GuideScores.Model

@[expose] public section

namespace GuideScoresChallenge

open GuideScores

variable {A : Type*} [LinearOrder A]

private theorem representative_mem (t : Guide A) : t.representative ∈ t.leaves := by
  induction t with
  | leaf a => simp [Guide.representative, Guide.leaves]
  | fork l r hl hr =>
    rw [Guide.representative, Guide.leaves, Finset.mem_union]
    rcases le_total l.representative r.representative with h | h
    · exact Or.inl (by simpa [min_eq_left h] using hl)
    · exact Or.inr (by simpa [min_eq_right h] using hr)

private theorem postorder_length (t : Guide A) (ht : t.Valid) :
    t.postorderPairs.length + 1 = t.leaves.card := by
  induction t with
  | leaf a => simp [Guide.postorderPairs, Guide.leaves]
  | fork l r hl hr =>
    obtain ⟨hvl, hvr, hd⟩ := ht
    have hleft := hl hvl
    have hright := hr hvr
    simp only [Guide.leaves, Guide.postorderPairs, List.length_append, List.length_singleton,
      Finset.card_union_of_disjoint hd]
    omega

theorem pair_count (t : Guide A) (ht : t.Valid) :
    t.scoredPairs.length = t.leaves.card - 1 := by
  simp only [Guide.scoredPairs, List.length_map, List.length_zipIdx]
  have h := postorder_length t ht
  omega

private theorem component_eq {clusters : Finset (Finset A)} {c : Finset A} {a : A}
    (hc : c ∈ clusters) (ha : a ∈ c)
    (h : ∀ d ∈ clusters, a ∈ d → d = c) : component clusters a = c := by
  ext x
  simp only [component, Finset.mem_biUnion, Finset.mem_filter, id_eq]
  constructor
  · rintro ⟨d, ⟨hd, hda⟩, hx⟩
    simpa [h d hd hda] using hx
  · intro hx
    exact ⟨c, ⟨hc, ha⟩, hx⟩

private theorem runPairs_append (clusters : Finset (Finset A)) (xs ys : List (A × A)) :
    runPairs clusters (xs ++ ys) =
      (let x := runPairs clusters xs
       let y := runPairs x.1 ys
       (y.1, x.2 ++ y.2)) := by
  induction xs generalizing clusters with
  | nil => simp [runPairs]
  | cons pair xs ih =>
    obtain ⟨a, b⟩ := pair
    simp only [List.cons_append, runPairs]
    split <;> simp [ih]

private theorem singletonClusters_union (s t : Finset A) :
    singletonClusters (s ∪ t) = singletonClusters s ∪ singletonClusters t :=
  Finset.image_union s t

omit [LinearOrder A] in
private theorem outside_of_disjoint {a : A} {c d : Finset A}
    (h : Disjoint c d) (ha : a ∈ c) : a ∉ d :=
  fun hb => Finset.disjoint_left.mp h ha hb

private theorem postorder_frame (t : Guide A) (ht : t.Valid) (frame : Finset (Finset A))
    (hf : ∀ c ∈ frame, Disjoint t.leaves c) :
    runPairs (singletonClusters t.leaves ∪ frame) t.postorderPairs =
      (insert t.leaves frame, t.postorderClades) := by
  induction t generalizing frame with
  | leaf a => simp [Guide.leaves, Guide.postorderPairs, Guide.postorderClades,
      singletonClusters, runPairs]
  | fork l r ihl ihr =>
    obtain ⟨hl, hr, hd⟩ := ht
    have hfl : ∀ c ∈ singletonClusters r.leaves ∪ frame, Disjoint l.leaves c := by
      intro c hc
      rcases Finset.mem_union.mp hc with hc | hc
      · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hc
        exact hd.mono_right (by simpa using ha)
      · exact (hf c hc).mono_left Finset.subset_union_left
    have hfr : ∀ c ∈ insert l.leaves frame, Disjoint r.leaves c := by
      intro c hc
      rcases Finset.mem_insert.mp hc with rfl | hc
      · exact hd.symm
      · exact (hf c hc).mono_left Finset.subset_union_right
    have hlFrame : l.leaves ∉ frame := fun h =>
      outside_of_disjoint (hf _ h) (Finset.mem_union_left _ (representative_mem l))
        (representative_mem l)
    have hrFrame : r.leaves ∉ frame := fun h =>
      outside_of_disjoint (hf _ h) (Finset.mem_union_right _ (representative_mem r))
        (representative_mem r)
    have hne : l.leaves ≠ r.leaves := fun h =>
      outside_of_disjoint hd (representative_mem l) (h ▸ representative_mem l)
    have hcL : component (insert r.leaves (insert l.leaves frame)) l.representative = l.leaves := by
      apply component_eq (by simp) (representative_mem l)
      intro c hc ha
      rcases Finset.mem_insert.mp hc with rfl | hc
      · exact (outside_of_disjoint hd (representative_mem l) ha).elim
      rcases Finset.mem_insert.mp hc with rfl | hc
      · rfl
      · exact (outside_of_disjoint (hf _ hc)
          (Finset.mem_union_left _ (representative_mem l)) ha).elim
    have hcR : component (insert r.leaves (insert l.leaves frame)) r.representative = r.leaves := by
      apply component_eq (by simp) (representative_mem r)
      intro c hc ha
      rcases Finset.mem_insert.mp hc with rfl | hc
      · rfl
      exact (outside_of_disjoint (hfr c hc) (representative_mem r) ha).elim
    have hframe : insert l.leaves (singletonClusters r.leaves ∪ frame) =
        singletonClusters r.leaves ∪ insert l.leaves frame := by ext; simp
    have herase : ((insert r.leaves (insert l.leaves frame)).erase l.leaves).erase r.leaves =
        frame := by
      ext c
      simp only [Finset.mem_erase, Finset.mem_insert]
      by_cases hlc : c = l.leaves
      · subst c
        simp [hlFrame]
      by_cases hrc : c = r.leaves
      · subst c
        simp [hrFrame]
      simp [hlc, hrc]
    simp only [Guide.leaves, Guide.postorderPairs, Guide.postorderClades, singletonClusters_union,
      Finset.union_assoc, runPairs_append]
    rw [ihl hl _ hfl]
    simp only [hframe]
    rw [ihr hr _ hfr]
    simp [runPairs, hcL, hcR, hne, herase, List.append_assoc]

theorem postorder_replay (t : Guide A) (ht : t.Valid) :
    runPairs (singletonClusters t.leaves) t.postorderPairs =
      ({t.leaves}, t.postorderClades) := by
  simpa using postorder_frame t ht ∅ (by simp)

omit [LinearOrder A] in
private theorem byScore_trans (a b c : ScoredPair A)
    (h₁ : decide (b.score ≤ a.score) = true) (h₂ : decide (c.score ≤ b.score) = true) :
    decide (c.score ≤ a.score) = true := by
  simpa using le_trans (of_decide_eq_true h₂) (of_decide_eq_true h₁)

omit [LinearOrder A] in
private theorem byScore_total (a b : ScoredPair A) :
    (decide (b.score ≤ a.score) || decide (a.score ≤ b.score)) = true := by
  rcases le_total b.score a.score with h | h <;> simp [h]

omit [LinearOrder A] in
private theorem sort_prefix (xs ys : List (ScoredPair A))
    (hs : xs.Pairwise fun a b => decide (b.score ≤ a.score))
    (hc : ∀ a ∈ xs, ∀ b ∈ ys, b.score ≤ a.score) :
    (xs ++ ys).mergeSort (fun a b => decide (b.score ≤ a.score)) =
      xs ++ ys.mergeSort (fun a b => decide (b.score ≤ a.score)) := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have ha : ∀ b ∈ xs ++ ys, b.score ≤ a.score := by
      intro b hb
      rcases List.mem_append.mp hb with hb | hb
      · exact of_decide_eq_true (List.rel_of_pairwise_cons hs hb)
      · exact hc a (by simp) b hb
    obtain ⟨l₁, l₂, h₁, h₂, h₃⟩ :=
      List.mergeSort_cons (le := fun (a b : ScoredPair A) => decide (b.score ≤ a.score))
        byScore_trans byScore_total a (xs ++ ys)
    have hn : l₁ = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro b hb
      have hmem : b ∈ xs ++ ys := List.mem_mergeSort.mp (h₂.symm ▸ List.mem_append_left _ hb)
      simpa [ha b hmem] using h₃ b hb
    subst l₁
    rw [List.nil_append] at h₁ h₂
    simp only [List.cons_append, h₁]
    rw [← h₂, ih hs.tail (fun b hb => hc b (by simp [hb]))]

private theorem scored_positive (t : Guide A) (p : ScoredPair A) (hp : p ∈ t.scoredPairs) :
    0 < p.score := by
  obtain ⟨index, hi, rfl⟩ := List.getElem_of_mem hp
  simp only [Guide.scoredPairs, List.length_map, List.length_zipIdx] at hi
  simp [Guide.scoredPairs, List.getElem_zipIdx]
  omega

private theorem scored_order (t : Guide A) :
    t.scoredPairs.Pairwise fun a b => decide (b.score ≤ a.score) := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj h
  simp [Guide.scoredPairs, List.getElem_zipIdx]
  omega

private theorem scored_endpoints (t : Guide A) :
    t.scoredPairs.map ScoredPair.endpoints = t.postorderPairs := by
  simp [Guide.scoredPairs, List.map_map, Function.comp_def]

private theorem runPairs_one (leaves : Finset A) (edges : List (A × A))
    (hm : ∀ pair ∈ edges, pair.1 ∈ leaves ∧ pair.2 ∈ leaves) :
    runPairs {leaves} edges = ({leaves}, []) := by
  induction edges with
  | nil => simp [runPairs]
  | cons edge edges ih =>
    obtain ⟨a, b⟩ := edge
    obtain ⟨ha, hb⟩ := hm (a, b) (by simp)
    have hcomp (x : A) (hx : x ∈ leaves) : component {leaves} x = leaves :=
      component_eq (by simp) hx (by simp)
    simp only [runPairs, hcomp a ha, hcomp b hb]
    exact ih fun pair hp => hm pair (by simp [hp])

theorem ranked_replay (t : Guide A) (ht : t.Valid) (extra : List (ScoredPair A))
    (hextra : ∀ p ∈ extra,
      p.score ≤ 0 ∧ p.endpoints.1 ∈ t.leaves ∧ p.endpoints.2 ∈ t.leaves) :
    runPairs (singletonClusters t.leaves) (descendingPairs (t.scoredPairs ++ extra)) =
      ({t.leaves}, t.postorderClades) := by
  have hc : ∀ a ∈ t.scoredPairs, ∀ b ∈ extra, b.score ≤ a.score :=
    fun a ha b hb => (hextra b hb).1.trans (scored_positive t a ha).le
  have hm : ∀ pair ∈ (extra.mergeSort
      (fun a b => decide (b.score ≤ a.score))).map ScoredPair.endpoints,
      pair.1 ∈ t.leaves ∧ pair.2 ∈ t.leaves := by
    intro pair hp
    obtain ⟨p, hp, hpair⟩ := List.mem_map.mp hp
    rw [← hpair]
    exact (hextra p (List.mem_mergeSort.mp hp)).2
  simp only [descendingPairs, sort_prefix _ _ (scored_order t) hc, List.map_append,
    scored_endpoints, runPairs_append, postorder_replay t ht, runPairs_one _ _ hm, List.append_nil]

private def Separated (clusters : Finset (Finset A)) : Prop :=
  ∀ u ∈ clusters, ∀ v ∈ clusters, u ≠ v → Disjoint u v

private theorem component_mem_or_empty {clusters : Finset (Finset A)} (hsep : Separated clusters)
    (a : A) : component clusters a ∈ clusters ∨ component clusters a = ∅ := by
  by_cases h : ∃ c ∈ clusters, a ∈ c
  · obtain ⟨c, hc, ha⟩ := h
    have hcomp : component clusters a = c := by
      apply component_eq hc ha
      intro d hd hda
      by_contra hne
      exact outside_of_disjoint (hsep d hd c hc hne) hda ha
    exact Or.inl (hcomp.symm ▸ hc)
  · right
    have hf : clusters.filter (fun c => a ∈ c) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro c hc
      obtain ⟨hc, ha⟩ := Finset.mem_filter.mp hc
      exact h ⟨c, hc, ha⟩
    simp [component, hf]

private theorem singleton_separated (leaves : Finset A) : Separated (singletonClusters leaves) := by
  intro u hu v hv huv
  obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hu
  obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hv
  exact Finset.disjoint_singleton.mpr (fun h => huv (congrArg (fun x : A => ({x} : Finset A)) h))

private theorem merge_separated {clusters : Finset (Finset A)} {u v : Finset A}
    (hsep : Separated clusters) (hu : u ∈ clusters ∨ u = ∅) (hv : v ∈ clusters ∨ v = ∅) :
    Separated (insert (u ∪ v) ((clusters.erase u).erase v)) := by
  have hjoin (c : Finset A) (hc : c ∈ (clusters.erase u).erase v) : Disjoint (u ∪ v) c := by
    obtain ⟨hcv, hcu, hcm⟩ := Finset.mem_erase.mp hc |>.imp_right Finset.mem_erase.mp
    apply Finset.disjoint_union_left.mpr
    constructor
    · rcases hu with hu | rfl
      · exact hsep u hu c hcm hcu.symm
      · simp
    · rcases hv with hv | rfl
      · exact hsep v hv c hcm hcv.symm
      · simp
  intro c hc d hd hcd
  rcases Finset.mem_insert.mp hc with rfl | hc
  · rcases Finset.mem_insert.mp hd with hd | hd
    · exact (hcd hd.symm).elim
    · exact hjoin d hd
  · rcases Finset.mem_insert.mp hd with rfl | hd
    · exact (hjoin c hc).symm
    · exact hsep c (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hc))
        d (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hd)) hcd

private theorem merge_card_lower {clusters : Finset (Finset A)} {u v : Finset A}
    (hsep : Separated clusters) (hu : u ∈ clusters ∨ u = ∅) (hv : v ∈ clusters ∨ v = ∅)
    (hne : u ≠ v) :
    clusters.card ≤ (insert (u ∪ v) ((clusters.erase u).erase v)).card + 1 := by
  have hsize := Finset.card_le_card (Finset.subset_insert (u ∪ v) ((clusters.erase u).erase v))
  have heraseU : clusters.card ≤ (clusters.erase u).card + 1 := by
    rw [Finset.card_erase_eq_ite]
    split <;> omega
  have heraseV : (clusters.erase u).card ≤ ((clusters.erase u).erase v).card + 1 := by
    have hvCard := Finset.card_erase_eq_ite (a := v) (s := clusters.erase u)
    rw [hvCard]
    split <;> omega
  by_cases hjoined : u ∪ v ∈ (clusters.erase u).erase v
  · obtain ⟨hcv, hcu, hcm⟩ := Finset.mem_erase.mp hjoined |>.imp_right Finset.mem_erase.mp
    have hU : u = ∅ := by
      rcases hu with hu | hu
      · have hd : Disjoint u u :=
          (hsep u hu (u ∪ v) hcm hcu.symm).mono_right Finset.subset_union_left
        simpa using hd
      · exact hu
    have hV : v = ∅ := by
      rcases hv with hv | hv
      · have hd : Disjoint v v :=
          (hsep v hv (u ∪ v) hcm hcv.symm).mono_right Finset.subset_union_right
        simpa using hd
      · exact hv
    exact (hne (hU.trans hV.symm)).elim
  · rw [Finset.card_insert_of_notMem hjoined]
    omega

private theorem runPairs_card_lower (clusters : Finset (Finset A)) (edges : List (A × A))
    (hsep : Separated clusters) : clusters.card ≤ (runPairs clusters edges).1.card + edges.length := by
  induction edges generalizing clusters with
  | nil => simp [runPairs]
  | cons edge edges ih =>
    obtain ⟨a, b⟩ := edge
    simp only [runPairs, List.length_cons]
    split
    · have h := ih clusters hsep
      omega
    · rename_i hne
      have hu := component_mem_or_empty hsep a
      have hv := component_mem_or_empty hsep b
      have hstep := merge_card_lower hsep hu hv hne
      have htail := ih _ (merge_separated hsep hu hv)
      dsimp only
      omega

theorem pair_lower_bound (leaves : Finset A) (edges : List (A × A))
    (h : (runPairs (singletonClusters leaves) edges).1 = {leaves}) :
    leaves.card - 1 ≤ edges.length := by
  have hcard := runPairs_card_lower _ edges (singleton_separated leaves)
  rw [h, Finset.card_singleton] at hcard
  have hsingle : (singletonClusters leaves).card = leaves.card :=
    Finset.card_image_of_injective leaves Finset.singleton_injective
  omega

end GuideScoresChallenge
