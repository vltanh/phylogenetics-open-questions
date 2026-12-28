import ClusterMultiplicity.Defs

namespace ClusterMultiplicity

private def hybrid (h : Bool) : Fin 6 := if h then 4 else 5

private def exampleNetwork (h : Bool) : Network (Fin 4) (Fin 6) := sharpNetwork (hybrid h)

private def inClosure (h : Bool) (u v : Fin 6) : Prop :=
  u = v ∨ u = 0 ∨ (u = 1 ∧ v ≠ 0) ∨ (u = 2 ∧ v = hybrid h) ∨
    (u = 3 ∧ (v = 4 ∨ v = 5))

local instance (h : Bool) (u v : Fin 6) : Decidable (inClosure h u v) := by
  unfold inClosure
  infer_instance

local instance (g : Network (Fin 4) (Fin 6)) (u v : Fin 6) : Decidable (g.arc u v) :=
  inferInstanceAs (Decidable ((u,v) ∈ g.arcs))

local instance (g : Network (Fin 4) (Fin 6)) (u v : Fin 6) : Decidable (g.normalStep u v) := by
  unfold Network.normalStep
  infer_instance

private theorem edge_forward :
    ∀ h (u v : Fin 6), (exampleNetwork h).arc u v → u < v := by decide

private theorem closure_step :
    ∀ h (u v w : Fin 6), inClosure h u v → (exampleNetwork h).arc v w → inClosure h u w := by
  decide

private theorem closure_next :
    ∀ h (u v : Fin 6), u ≠ v → inClosure h u v →
      ∃ c : Fin 6, (exampleNetwork h).arc u c ∧ u < c ∧ inClosure h c v := by
  decide

private theorem exact_closure (h : Bool) (u v : Fin 6) :
    (exampleNetwork h).reach u v ↔ inClosure h u v := by
  constructor
  · intro reach
    induction reach with
    | refl => exact Or.inl rfl
    | tail _ e ih => exact closure_step h _ _ _ ih e
  · revert v
    induction u using (measure (fun a : Fin 6 => 6 - a.val)).wf.induction with
    | h u ih =>
      intro v hit
      by_cases eq : u = v
      · subst v
        exact Relation.ReflTransGen.refl
      · obtain ⟨c, hc, hlt, cv⟩ := closure_next h u v eq hit
        have smaller : 6 - c.val < 6 - u.val := by
          change u.val < c.val at hlt
          omega
        exact (Relation.ReflTransGen.single hc).trans (ih c smaller v cv)

private theorem all_edges_nonredundant :
    ∀ h (u v w : Fin 6), (exampleNetwork h).arc u v →
      inClosure h u w → inClosure h w v → w = u ∨ w = v := by
  decide

private theorem labels_cover_small_degree :
    ∀ h (v : Fin 6), ((exampleNetwork h).children v).card ≤ 1 →
      ∃ x, (exampleNetwork h).sample x = v := by
  decide

private theorem example_valid (h : Bool) : (exampleNetwork h).valid := by
  refine ⟨?_,?_,?_,labels_cover_small_degree h,?_⟩
  · intro v cycle
    have shorter {a b} (hab : Relation.TransGen (exampleNetwork h).arc a b) : a < b := by
      induction hab with
      | single e => exact edge_forward h _ _ e
      | tail _ e ih => exact ih.trans (edge_forward h _ _ e)
    exact (lt_irrefl v) (shorter cycle)
  · intro v
    change (exampleNetwork h).reach (0 : Fin 6) v
    exact (exact_closure h 0 v).mpr (Or.inr (Or.inl rfl))
  · intro u v e w uw wv
    exact all_edges_nonredundant h u v w e ((exact_closure h _ _).mp uw)
      ((exact_closure h _ _).mp wv)
  · intro v
    cases h <;> fin_cases v
    · exact ⟨0, Relation.ReflTransGen.refl⟩
    · exact ⟨1, Relation.ReflTransGen.single (by decide)⟩
    · exact ⟨1, Relation.ReflTransGen.refl⟩
    · exact ⟨2, Relation.ReflTransGen.single (by decide)⟩
    · exact ⟨2, Relation.ReflTransGen.refl⟩
    · exact ⟨3, Relation.ReflTransGen.refl⟩
    · exact ⟨0, Relation.ReflTransGen.refl⟩
    · exact ⟨1, Relation.ReflTransGen.single (by decide)⟩
    · exact ⟨1, Relation.ReflTransGen.refl⟩
    · exact ⟨3, Relation.ReflTransGen.single (by decide)⟩
    · exact ⟨2, Relation.ReflTransGen.refl⟩
    · exact ⟨3, Relation.ReflTransGen.refl⟩

private def exampleSite (origin : Fin 6) (present : Finset (Fin 6)) : Site (Fin 6) :=
  ⟨some origin, fun v => decide (v ∈ present)⟩

private def exampleSites (h : Bool) : List (Site (Fin 6)) :=
  [exampleSite 1 {1,2,3,4,5}, exampleSite 3 {3,4,5}, exampleSite 4 {4}, exampleSite 5 {5},
    if h then exampleSite 2 {2,4} else exampleSite 1 {1,2,3,4},
    if h then exampleSite 1 {1,2,3,5} else exampleSite 2 {2,5}]

private theorem example_site_valid (h : Bool) : ∀ s ∈ exampleSites h, s.valid (exampleNetwork h) := by
  intro s hs
  cases h
  · simp [exampleSites] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl <;> unfold Site.valid <;> decide
  · simp [exampleSites] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl <;> unfold Site.valid <;> decide

private def exampleCluster (h : Bool) (v : Fin 6) : Finset (Fin 4) :=
  Finset.univ.filter fun x => inClosure h v ((exampleNetwork h).sample x)

private theorem checked_cluster (h : Bool) (v : Fin 6) :
    (exampleNetwork h).cluster v = exampleCluster h v := by
  ext x
  classical
  simp only [Network.cluster, exampleCluster, Finset.mem_filter, Finset.mem_univ, true_and]
  exact exact_closure h _ _

private theorem site_list_supports (h : Bool) :
    (exampleSites h).map (Site.support (exampleNetwork h)) = sharpData 1 := by
  cases h <;> decide

private theorem marker_exists : ∀ h (v : Fin 6), v ≠ (exampleNetwork h).root →
    0 < ((exampleSites h).filter fun s =>
      decide (s.origin = some v ∧ s.support (exampleNetwork h) = exampleCluster h v)).length := by
  decide

private theorem replicate_filter_length {A : Type} (sites : List A) (b : ℕ) (p : A → Bool) :
    ((sites.flatMap (List.replicate b)).filter p).length = b * (sites.filter p).length := by
  induction sites with
  | nil => simp
  | cons s sites ih =>
    simp only [List.flatMap_cons, List.filter_append, List.length_append, ih, List.filter_replicate]
    by_cases hp : p s = true
    · simp [hp, mul_add, Nat.add_comm]
    · have h : p s = false := Bool.eq_false_iff.mpr hp
      simp [h]

private theorem repeated_supports (h : Bool) (b : ℕ) :
    ((exampleSites h).flatMap (List.replicate b)).map (Site.support (exampleNetwork h)) = sharpData b := by
  rw [List.map_flatMap]
  simp only [List.map_replicate]
  change ((exampleSites h).map (Site.support (exampleNetwork h))).flatMap (List.replicate b) = _
  rw [site_list_supports]
  simp [sharpData]

private theorem base_count (h : Bool) (s : Finset (Fin 4)) :
    multiplicity ((exampleSites h).map (Site.support (exampleNetwork h))) s ≤ 1 := by
  rw [site_list_supports]
  revert s
  decide

private theorem weak_example (h : Bool) (b : ℕ) :
    weakMarkerCondition (exampleNetwork h) ((exampleSites h).flatMap (List.replicate b)) b := by
  constructor
  · intro v hv
    rw [checked_cluster, replicate_filter_length]
    have hit := marker_exists h v hv
    exact le_mul_of_one_le_right' (by omega)
  · intro c _ _
    unfold multiplicity
    rw [List.map_flatMap]
    simp only [List.map_replicate]
    change _ ≤ b
    have hflat : ((exampleSites h).flatMap
        (fun s => List.replicate b (s.support (exampleNetwork h)))) =
      ((exampleSites h).map (Site.support (exampleNetwork h))).flatMap (List.replicate b) := by
      simp [List.flatMap_map]
    rw [hflat, replicate_filter_length]
    simpa [multiplicity] using Nat.mul_le_mul_left b (base_count h c)

private theorem legal_replicated (h : Bool) (b : ℕ) :
    ∀ s ∈ (exampleSites h).flatMap (List.replicate b), s.valid (exampleNetwork h) := by
  intro s hs
  obtain ⟨t, ht, hs⟩ := List.mem_flatMap.mp hs
  obtain ⟨_,rfl⟩ := List.mem_replicate.mp hs
  exact example_site_valid h s ht

/-- Distinct normal networks realize the same panel at the relaxed threshold. -/
theorem strict_threshold_sharp (b : ℕ) (_positive : 0 < b) :
    let first := sharpNetwork 4
    let second := sharpNetwork 5
    first.arcs ≠ second.arcs ∧
    ∃ (a c : List (Site (Fin 6))),
      first.valid ∧ second.valid ∧ (∀ s ∈ a, s.valid first) ∧ (∀ s ∈ c, s.valid second) ∧
      a.map (Site.support first) = sharpData b ∧ c.map (Site.support second) = sharpData b ∧
      weakMarkerCondition first a b ∧ weakMarkerCondition second c b := by
  dsimp only
  refine ⟨by decide, (exampleSites true).flatMap (List.replicate b),
    (exampleSites false).flatMap (List.replicate b), example_valid true, example_valid false,
    legal_replicated true b, legal_replicated false b, repeated_supports true b,
    repeated_supports false b, weak_example true b, weak_example false b⟩

end ClusterMultiplicity
