module
public import TripletReflection.Frontier
public section

namespace TripletReflection

/-- Taxa belonging to any cell with more than one allowed outgroup. -/
@[expose] def ambiguousTaxa (X : Taxa) (T : Profile) : Taxa :=
  (ambiguous X T).biUnion id

theorem ambiguousTaxa_card (X : Taxa) (T : Profile) :
    (ambiguousTaxa X T).card ≤ 3 * (ambiguous X T).card := by
  unfold ambiguousTaxa
  calc
    ((ambiguous X T).biUnion id).card ≤ ∑ q ∈ ambiguous X T, (id q).card :=
      Finset.card_biUnion_le
    _ = ∑ _q ∈ ambiguous X T, (3 : Nat) := by
      apply Finset.sum_congr rfl
      intro q hq
      exact (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hq).1).2
    _ = _ := by simp [Nat.mul_comm]

theorem anchor_free_core_subset {X B : Taxa} {T : Profile}
    (hsub : B ⊆ X)
    (hfree : ∀ d ∈ B, ¬ cold B (restrict T B) d) :
    B ⊆ ambiguousTaxa X T := by
  classical
  intro d hd
  by_contra hout
  apply hfree d hd
  refine ⟨hd, fun q hq hmem => hout ?_⟩
  exact Finset.mem_biUnion.mpr ⟨q, ambiguous_restrict_subset hsub hq, hmem⟩

private theorem mem_forest_union (x : Nat) (forest : List Taxa) :
    x ∈ forest.foldr (fun (A B : Finset Nat) => A ∪ B) ∅ ↔ ∃ C ∈ forest, x ∈ C := by
  induction forest with
  | nil => simp
  | cons C forest ih =>
    simp only [List.foldr_cons, Finset.mem_union, ih, List.mem_cons]
    constructor
    · rintro (hC | ⟨B, hB, hx⟩)
      · exact ⟨C, Or.inl rfl, hC⟩
      · exact ⟨B, Or.inr hB, hx⟩
    · rintro ⟨B, rfl | hB, hx⟩
      · exact Or.inl hx
      · exact Or.inr ⟨B, hB, hx⟩

theorem card_disjoint_forest (forest : List Taxa) (hdisj : forest.Pairwise Disjoint) :
    (forest.foldr (fun (A B : Finset Nat) => A ∪ B) ∅).card = (forest.map Finset.card).sum := by
  induction forest with
  | nil => simp
  | cons B forest ih =>
    obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp hdisj
    have hds : Disjoint B (forest.foldr (fun (A B : Finset Nat) => A ∪ B) ∅) := by
      apply Finset.disjoint_left.mpr
      intro x hx hf
      have hm := (mem_forest_union x forest).mp hf
      obtain ⟨C, hC, hxC⟩ := hm
      exact Finset.disjoint_left.mp (hhead C hC) hx hxC
    simp only [List.foldr_cons, List.map_cons, List.sum_cons, Finset.card_union_of_disjoint hds,
      ih htail]

theorem core_forest_card {X : Taxa} {T : Profile} (forest : List Taxa)
    (hdisj : forest.Pairwise Disjoint) (hsub : ∀ B ∈ forest, B ⊆ X)
    (hfree : ∀ B ∈ forest, ∀ d ∈ B, ¬ cold B (restrict T B) d) :
    (forest.map Finset.card).sum ≤ 3 * (ambiguous X T).card := by
  rw [← card_disjoint_forest forest hdisj]
  refine (Finset.card_le_card ?_).trans (ambiguousTaxa_card X T)
  induction forest with
  | nil => simp
  | cons B forest ih =>
    refine Finset.union_subset
      (anchor_free_core_subset (hsub B List.mem_cons_self) (hfree B List.mem_cons_self))
      (ih ?_ ?_ ?_)
    · exact (List.pairwise_cons.mp hdisj).2
    · intro C hC
      exact hsub C (List.mem_cons_of_mem _ hC)
    · intro C hC
      exact hfree C (List.mem_cons_of_mem _ hC)

theorem scaffold_card {X : Taxa} {T : Profile} {d : Nat} {groups : List Taxa}
    (h : scaffold X T d groups) : (groups.map Finset.card).sum + 1 = X.card := by
  rw [← card_disjoint_forest groups h.2.1, h.2.2.2.1]
  exact Finset.card_erase_add_one h.1.1

theorem simplifyForest_decreases {T : Profile} {A B : List Taxa}
    (h : simplifyForest T A B) :
    (B.map Finset.card).sum < (A.map Finset.card).sum ∨
      ((B.map Finset.card).sum = (A.map Finset.card).sum ∧ B.length < A.length) := by
  obtain ⟨l, r, G, rfl, h⟩ := h
  obtain ⟨_, rfl⟩ | ⟨d, groups, hs, rfl⟩ := h
  · by_cases hG : G.card = 0
    · right
      simp [hG, Nat.add_assoc]
    · left
      simp only [List.map_append, List.sum_append, List.map_cons, List.sum_cons]
      omega
  · left
    have hc := scaffold_card hs
    simp only [List.map_append, List.sum_append, List.map_cons, List.sum_cons]
    omega

theorem profile_card_as_cell_sum {X : Taxa} {T : Profile} (hT : WellFormed X T) :
    T.card = ∑ q ∈ X.powersetCard 3, (options T q).card := by
  have hf : T.filter (fun t => t.1 ∈ X.powersetCard 3) = T := by
    apply Finset.filter_eq_self.mpr
    intro t ht
    exact Finset.mem_powersetCard.mpr ⟨(hT t ht).1, (hT t ht).2.1⟩
  calc
    T.card = (T.filter (fun t => t.1 ∈ X.powersetCard 3)).card := by rw [hf]
    _ = ∑ q ∈ X.powersetCard 3, (T.filter (fun t => t.1 = q)).card :=
      (Finset.sum_card_fiberwise_eq_card_filter T (X.powersetCard 3) Prod.fst).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro q _
      have heq : T.filter (fun t => t.1 = q) = (options T q).image (fun x => (q,x)) := by
        ext t
        obtain ⟨p,x⟩ := t
        constructor
        · intro ht
          obtain ⟨hm, rfl⟩ := Finset.mem_filter.mp ht
          exact Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨(hT (p,x) hm).2.2, hm⟩, rfl⟩
        · intro ht
          obtain ⟨v,hv,hpair⟩ := Finset.mem_image.mp ht
          cases hpair
          exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hv).2, rfl⟩
      rw [heq, Finset.card_image_of_injective _ (fun _ _ hev => congrArg Prod.snd hev)]

theorem width_parameter_bound {X : Taxa} {T : Profile} (hT : WellFormed X T) :
    bound X T ≤ X.card + 6 * (ambiguous X T).card := by
  have hsum : T.card ≤ X.card.choose 3 + 2 * (ambiguous X T).card := by
    rw [profile_card_as_cell_sum hT]
    calc
      (∑ q ∈ X.powersetCard 3, (options T q).card) ≤
          ∑ q ∈ X.powersetCard 3, (1 + if 2 ≤ (options T q).card then 2 else 0) := by
        apply Finset.sum_le_sum
        intro q hq
        have hsize : (options T q).card ≤ 3 :=
          (Finset.card_filter_le ..).trans (Finset.mem_powersetCard.mp hq).2.le
        split_ifs <;> omega
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_ite]
        simp [ambiguous, Nat.mul_comm]
  unfold bound
  omega

theorem anchor_free_width {X : Taxa} {T : Profile} (hT : WellFormed X T)
    (hfree : ∀ d ∈ X, ¬ cold X T d) :
    bound X T ≤ 9 * (ambiguous X T).card := by
  have hc : X.card ≤ 3 * (ambiguous X T).card := by
    refine (Finset.card_le_card (anchor_free_core_subset (Finset.Subset.refl X) ?_)).trans
      (ambiguousTaxa_card X T)
    intro d hd
    have hr : restrict T X = T := by
      exact Finset.filter_eq_self.mpr fun t ht => (hT t ht).1
    rw [hr]
    exact hfree d hd
  have hw := width_parameter_bound hT
  omega

end TripletReflection
