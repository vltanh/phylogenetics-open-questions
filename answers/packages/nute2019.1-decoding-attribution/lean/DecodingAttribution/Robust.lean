module
public import DecodingAttribution.Conflict

@[expose] public noncomputable section

namespace DecodingAttribution

open Finset

theorem omissionFloor_le {α γ : Type} [DecidableEq α] (F : Finset α) (G : Finset γ)
    (families : γ → Finset α) (lower : γ → ℕ) (q : ℕ)
    (O : Finset α) (hO : O ⊆ F) (hq : O.card ≤ q) :
    omissionFloor F G families lower q ≤ remaining G families lower O := by
  exact inf'_le _ (mem_filter.mpr ⟨mem_powerset.mpr hO,hq⟩)

theorem omissionFloor_attained {α γ : Type} [DecidableEq α] (F : Finset α) (G : Finset γ)
    (families : γ → Finset α) (lower : γ → ℕ) (q : ℕ) :
    ∃ O ⊆ F, O.card ≤ q ∧ omissionFloor F G families lower q = remaining G families lower O := by
  unfold omissionFloor
  obtain ⟨O,hO,e⟩ := exists_mem_eq_inf'
    (⟨∅,by simp⟩ : (F.powerset.filter (fun O => O.card ≤ q)).Nonempty)
    (remaining G families lower)
  exact ⟨O,mem_powerset.mp (mem_filter.mp hO).1,(mem_filter.mp hO).2,e⟩

/-- Every omission leaves at least the stated mass outside the selected families. -/
theorem omission_residual {α γ ι : Type} [DecidableEq α]
    (F : Finset α) (G : Finset γ) (families : γ → Finset α) (lower : γ → ℕ) (q : ℕ)
    (outside : γ → Finset ι) (owner : γ → ι → α)
    (O : Finset α) (hO : O ⊆ F) (hq : O.card ≤ q)
    (localBound : ∀ g ∈ G, Disjoint (families g) O → lower g ≤ (outside g).card)
    (incidence : ∀ g ∈ G, ∀ t ∈ outside g, owner g t ∈ families g) :
    omissionFloor F G families lower q ≤
      ∑ g ∈ G, ((outside g).filter (fun t => owner g t ∉ O)).card := by
  apply le_trans (omissionFloor_le F G families lower q O hO hq)
  unfold remaining
  apply sum_le_sum
  intro g hg
  split
  · rename_i h
    rw [filter_eq_self.mpr (fun t ht => disjoint_left.mp h (incidence g hg t ht))]
    exact localBound g hg h
  · exact Nat.zero_le _

theorem omission_spread {α γ ι : Type} [DecidableEq α]
    (F : Finset α) (G : Finset γ) (families : γ → Finset α) (lower : γ → ℕ) (q : ℕ)
    (outside : γ → Finset ι) (owner : γ → ι → α)
    (localBound : ∀ g ∈ G, lower g ≤ (outside g).card)
    (incidence : ∀ g ∈ G, ∀ t ∈ outside g, owner g t ∈ families g)
    (within : ∀ g ∈ G, families g ⊆ F)
    (pos : 0 < omissionFloor F G families lower q) :
    q < (G.biUnion fun g => (outside g).image (owner g)).card := by
  let O := G.biUnion fun g => (outside g).image (owner g)
  have hin (g : γ) (hg : g ∈ G) (t : ι) (ht : t ∈ outside g) : owner g t ∈ O :=
    mem_biUnion.mpr ⟨g,hg,mem_image_of_mem _ ht⟩
  have hO : O ⊆ F := by
    intro a ha
    obtain ⟨g,hg,h⟩ := mem_biUnion.mp ha
    obtain ⟨t,ht,rfl⟩ := mem_image.mp h
    exact within g hg (incidence g hg t ht)
  by_contra! hq
  have h := pos.trans_le (omission_residual F G families lower q outside owner
    O hO hq (fun g hg _ => localBound g hg) incidence)
  refine (ne_of_gt h) (sum_eq_zero ?_)
  intro g hg
  rw [card_eq_zero,filter_eq_empty_iff]
  exact fun t ht h => h (hin g hg t ht)

/-- The bound is attained in the relaxation that permits arbitrary allocations of each
certificate's mass among its incident families. -/
theorem omission_sharp {α γ : Type} [DecidableEq α] (F : Finset α) (G : Finset γ)
    (families : γ → Finset α) (lower : γ → ℕ) (q : ℕ)
    (hne : ∀ g, (families g).Nonempty) :
    ∃ O ⊆ F, O.card ≤ q ∧ ∃ f : γ → α, (∀ g, f g ∈ families g) ∧
      omissionFloor F G families lower q =
        ∑ g ∈ G, if f g ∉ O then lower g else 0 := by
  obtain ⟨O,hO,hq,e⟩ := omissionFloor_attained F G families lower q
  have pick (g : γ) : ∃ a ∈ families g, a ∉ O ↔ Disjoint (families g) O := by
    by_cases h : Disjoint (families g) O
    · obtain ⟨a,ha⟩ := hne g
      exact ⟨a,ha,iff_of_true (disjoint_left.mp h ha) h⟩
    obtain ⟨a,ha,hmem⟩ := not_disjoint_iff.mp h
    exact ⟨a,ha,iff_of_false (not_not.mpr hmem) h⟩
  choose f hf he using pick
  refine ⟨O,hO,hq,f,hf,e.trans ?_⟩
  exact sum_congr rfl (fun g _ => if_congr (he g).symm rfl rfl)

private lemma remaining_eq {α γ : Type} [DecidableEq α] (G : Finset γ)
    (families : γ → Finset α) (lower : γ → ℕ) (O V : Finset α)
    (agree : ∀ g ∈ G, ∀ a ∈ families g, a ∈ O ↔ a ∈ V) :
    remaining G families lower O = remaining G families lower V := by
  apply sum_congr rfl
  intro g hg
  apply if_congr _ rfl rfl
  rw [disjoint_left,disjoint_left]
  exact forall_congr' (fun a => forall_congr' (fun ha => not_congr (agree g hg a ha)))

theorem omission_combine {α γ : Type} [DecidableEq α] [DecidableEq γ]
    (F J : Finset α) (G H : Finset γ) (families : γ → Finset α) (lower : γ → ℕ) (q : ℕ)
    (left : ∀ g ∈ G, families g ⊆ F)
    (right : ∀ g ∈ H, families g ⊆ J) (hv : Disjoint F J) (he : Disjoint G H) :
    omissionFloor (F ∪ J) (G ∪ H) families lower q =
      combineFloors (omissionFloor F G families lower) (omissionFloor J H families lower) q := by
  have splitCost (O : Finset α) :
      remaining (G ∪ H) families lower O =
        remaining G families lower O + remaining H families lower O :=
    sum_union he
  apply le_antisymm
  · apply le_inf'
    intro i hi
    obtain ⟨A,hA,ha,ea⟩ := omissionFloor_attained F G families lower i
    obtain ⟨B,hB,hb,eb⟩ := omissionFloor_attained J H families lower (q-i)
    have hu : (A ∪ B).card ≤ q := by
      have := card_union_le A B
      have := mem_range.mp hi
      omega
    refine (omissionFloor_le _ _ _ _ _ (A ∪ B) (union_subset_union hA hB) hu).trans_eq ?_
    rw [splitCost,ea,eb]
    congr 1
    · apply remaining_eq
      intro g hg a h
      have hn : a ∉ B := fun hb => disjoint_left.mp hv (left g hg h) (hB hb)
      simp [hn]
    · apply remaining_eq
      intro g hg a h
      have hn : a ∉ A := fun ha => disjoint_left.mp hv (hA ha) (right g hg h)
      simp [hn]
  · obtain ⟨O,hO,hq,e⟩ := omissionFloor_attained (F ∪ J) (G ∪ H) families lower q
    have hs := card_inter_add_card_sdiff O F
    have hJ : O \ F ⊆ J := by
      intro a ha
      exact (mem_union.mp (hO (mem_sdiff.mp ha).1)).resolve_left (mem_sdiff.mp ha).2
    have eG : remaining G families lower O = remaining G families lower (O ∩ F) := by
      apply remaining_eq
      intro g hg a ha
      simp [left g hg ha]
    have eH : remaining H families lower O = remaining H families lower (O \ F) := by
      apply remaining_eq
      intro g hg a ha
      have hn : a ∉ F := disjoint_left.mp hv.symm (right g hg ha)
      simp [hn]
    unfold combineFloors
    apply le_trans (inf'_le _ (mem_range.mpr (show (O ∩ F).card < q + 1 by omega)))
    rw [e,splitCost,eG,eH]
    exact Nat.add_le_add
      (omissionFloor_le _ _ _ _ _ _ inter_subset_right le_rfl)
      (omissionFloor_le _ _ _ _ _ _ hJ (by omega))

theorem omission_zero_iff {α γ : Type} [DecidableEq α]
    (F : Finset α) (G : Finset γ) (families : γ → Finset α) (lower : γ → ℕ) (q : ℕ) :
    omissionFloor F G families lower q = 0 ↔
      ∃ O ⊆ F, O.card ≤ q ∧ ∀ g ∈ G, 0 < lower g → ∃ a ∈ families g, a ∈ O := by
  constructor
  · intro hz
    obtain ⟨O,hO,hq,e⟩ := omissionFloor_attained F G families lower q
    refine ⟨O,hO,hq,?_⟩
    intro g hg h
    apply not_disjoint_iff.mp
    intro hd
    have sum : remaining G families lower O = 0 := e.symm.trans hz
    unfold remaining at sum
    have t := (sum_eq_zero_iff_of_nonneg (by intros; omega)).mp sum g hg
    rw [ite_eq_left hd] at t
    exact (ne_of_gt h) t
  · rintro ⟨O,hO,hq,hit⟩
    apply Nat.eq_zero_of_le_zero
    apply le_trans (omissionFloor_le F G families lower q O hO hq)
    apply le_of_eq
    apply sum_eq_zero
    intro g hg
    split
    · rename_i hd
      exact Nat.eq_zero_of_not_pos (fun h => not_disjoint_iff.mpr (hit g hg h) hd)
    · rfl

/-- Each group has its own common two-row alignment. A token belongs to the
family in which its missed link was observed. -/
theorem robust_conflict {α γ ι : Type} [DecidableEq α] [DecidableEq ι]
    (F : Finset α) (G : Finset γ) (families : γ → Finset α) (q : ℕ)
    (lengths : γ → Counts 2) (E : γ → Alignment 2) (valid : ∀ g ∈ G, Valid (lengths g) (E g))
    (S : γ → Finset ι) (x y rank : γ → ι → ℕ) (K : γ → ℕ) (owner : γ → ι → α)
    (bounded : ∀ g ∈ G, ∀ t ∈ S g, rank g t < K g)
    (separate : ∀ g ∈ G, ∀ t ∈ S g, ∀ u ∈ S g, rank g t = rank g u →
      ((x g t < x g u ∧ y g t < y g u) ∨ (x g t = x g u ∧ y g t = y g u) ∨
        (x g u < x g t ∧ y g u < y g t)) → t = u)
    (incidence : ∀ g ∈ G, ∀ t ∈ S g, owner g t ∈ families g)
    (O : Finset α) (hO : O ⊆ F) (hq : O.card ≤ q) :
    omissionFloor F G families (fun g => (S g).card - K g) q ≤
      ∑ g ∈ G, ((S g).filter (fun t =>
        ((0,x g t),(1,y g t)) ∉ pairs (E g) ∧ owner g t ∉ O)).card := by
  let outside (g : γ) :=
    (S g).filter fun t => ((0,x g t),(1,y g t)) ∉ pairs (E g)
  have localBound (g : γ) (hg : g ∈ G) : (S g).card - K g ≤ (outside g).card :=
    conflict_bound _ _ (valid g hg) 0 1 _ _ _ _ _ (bounded g hg) (separate g hg)
  have hi (g : γ) (hg : g ∈ G) (t : ι) (ht : t ∈ outside g) :=
    incidence g hg t (mem_filter.mp ht).1
  simpa only [outside,filter_filter] using
    omission_residual F G families _ q outside owner O hO hq (fun g hg _ => localBound g hg) hi

/-- If one category is confined to the selected families, the other must
account for the remaining exclusions outside them. -/
theorem omission_tradeoff {α γ ι : Type} [DecidableEq α]
    (F : Finset α) (G : Finset γ) (families : γ → Finset α) (lower : γ → ℕ) (q : ℕ)
    (outside other : γ → Finset ι) (owner : γ → ι → α)
    (O : Finset α) (hO : O ⊆ F) (hq : O.card ≤ q)
    (localBound : ∀ g ∈ G, Disjoint (families g) O → lower g ≤ (outside g).card)
    (incidence : ∀ g ∈ G, ∀ t ∈ outside g, owner g t ∈ families g)
    (covered : ∀ g ∈ G, ∀ t ∈ outside g, owner g t ∈ O ∨ t ∈ other g) :
    omissionFloor F G families lower q ≤
      ∑ g ∈ G, ((other g).filter (fun t => owner g t ∉ O)).card := by
  apply le_trans (omission_residual F G families lower q outside owner O hO hq localBound incidence)
  apply sum_le_sum
  intro g hg
  apply card_le_card
  intro t ht
  obtain ⟨ht,hn⟩ := mem_filter.mp ht
  exact mem_filter.mpr ⟨(covered g hg t ht).resolve_left hn,hn⟩

theorem omission_dichotomy {α γ ι : Type} [DecidableEq α]
    (F : Finset α) (G : Finset γ) (families : γ → Finset α) (lower : γ → ℕ) (q : ℕ)
    (outside : γ → Finset ι) (owner : γ → ι → α)
    (localBound : ∀ g ∈ G, lower g ≤ (outside g).card)
    (incidence : ∀ g ∈ G, ∀ t ∈ outside g, owner g t ∈ families g)
    (within : ∀ g ∈ G, families g ⊆ F)
    (A B : Finset α) (covered : ∀ g ∈ G, ∀ t ∈ outside g, owner g t ∈ A ∪ B)
    (pos : 0 < omissionFloor F G families lower (2*q)) :
    q < A.card ∨ q < B.card := by
  have spread := omission_spread F G families lower (2*q) outside owner
    localBound incidence within pos
  have sub : (G.biUnion fun g => (outside g).image (owner g)) ⊆ A ∪ B := by
    intro a ha
    obtain ⟨g,hg,h⟩ := mem_biUnion.mp ha
    obtain ⟨t,ht,rfl⟩ := mem_image.mp h
    exact covered g hg t ht
  have h := (card_le_card sub).trans (card_union_le A B)
  omega

end DecodingAttribution
