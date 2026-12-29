module

public import SoftCluster.PairDefs
public import SoftCluster.Closure

@[expose] public section

namespace SoftCluster

variable {α : Type*}

theorem top_side_exists [Fintype α] (H : Finset (Finset α)) (hH : FullHierarchy H)
    {a b : α} (hab : a ≠ b) : ∃ C, TopSide H a b C := by
  classical
  let S := H.filter (fun C => a ∈ C ∧ b ∉ C)
  have hs : S.Nonempty := ⟨{a}, Finset.mem_filter.mpr ⟨hH.2.2 a, by simp [Ne.symm hab]⟩⟩
  obtain ⟨C, hC, hmax⟩ := S.exists_max_image Finset.card hs
  obtain ⟨hc, ha, hb⟩ := Finset.mem_filter.mp hC
  refine ⟨C, hc, ha, hb, ?_⟩
  intro D hd had hbd
  rcases hH.1 D hd C hc with h | h | h
  · exact h
  · have he := Finset.eq_of_subset_of_card_le h (hmax D (Finset.mem_filter.mpr ⟨hd, had, hbd⟩))
    exact he.symm.subset
  · exact False.elim (Finset.disjoint_left.mp h had ha)

variable [DecidableEq α]

@[simp] theorem seed_subset {p : α × α} {A : Finset α} :
    seed p ⊆ A ↔ p.1 ∈ A ∧ p.2 ∈ A := by
  simp [seed, Finset.insert_subset_iff]

theorem top_side_arc (H : Finset (Finset α)) {a b : α} {C D : Finset α}
    (hc : TopSide H a b C) (hd : TopSide H b a D) (r : α × α) :
    Arc H (a,b) r ↔ seed r ⊆ insert b C ∨ seed r ⊆ insert a D := by
  have hab : seed (a,b) ⊆ insert b C :=
    seed_subset.mpr ⟨Finset.mem_insert_of_mem hc.2.1, Finset.mem_insert_self _ _⟩
  have hba : seed (a,b) ⊆ insert a D :=
    seed_subset.mpr ⟨Finset.mem_insert_self _ _, Finset.mem_insert_of_mem hd.2.1⟩
  constructor
  · rintro (h | ⟨E, he, hmeet, hmiss, hr⟩)
    · exact Or.inl (h.trans hab)
    obtain ⟨x,hx,hxe⟩ := Finset.not_disjoint_iff.mp hmeet
    simp [seed] at hx
    rcases hx with rfl | rfl
    · have hbe : b ∉ E := fun hb => hmiss (seed_subset.mpr ⟨hxe, hb⟩)
      exact Or.inl (hr.trans (Finset.union_subset hab
        ((hc.2.2.2 E he hxe hbe).trans (Finset.subset_insert _ _))))
    · have hae : a ∉ E := fun ha => hmiss (seed_subset.mpr ⟨ha, hxe⟩)
      exact Or.inr (hr.trans (Finset.union_subset hba
        ((hd.2.2.2 E he hxe hae).trans (Finset.subset_insert _ _))))
  · rintro (h | h)
    · right
      refine ⟨C, hc.1, Finset.not_disjoint_iff.mpr ⟨a, by simp [seed], hc.2.1⟩,
        fun hs => hc.2.2.1 (seed_subset.mp hs).2, h.trans ?_⟩
      exact Finset.insert_subset_iff.mpr ⟨by simp [seed], Finset.subset_union_right⟩
    · right
      refine ⟨D, hd.1, Finset.not_disjoint_iff.mpr ⟨b, by simp [seed], hd.2.1⟩,
        fun hs => hd.2.2.1 (seed_subset.mp hs).1, h.trans ?_⟩
      exact Finset.insert_subset_iff.mpr ⟨by simp [seed], Finset.subset_union_right⟩

private theorem arc_bound {F : Finset (Finset α)} {p r : α × α} {A : Finset α}
    (ha : Stable F A) (hp : seed p ⊆ A) (h : Arc F p r) : seed r ⊆ A := by
  rcases h with h | ⟨C, hc, hmeet, hmiss, hr⟩
  · exact h.trans hp
  rcases ha C hc with h | h | h
  · exact False.elim (hmiss (hp.trans h))
  · exact hr.trans (Finset.union_subset hp h)
  · exact False.elim (hmeet (h.mono_left hp))

private theorem reach_inflate {F : Finset (Finset α)} {p : α × α} {A C : Finset α}
    (h : ∀ r, seed r ⊆ A → Reach F p r) (hc : C ∈ F) (hx : Crosses A C) :
    ∀ r, seed r ⊆ A ∪ C → Reach F p r := by
  obtain ⟨u,hu,huc⟩ := Finset.not_disjoint_iff.mp
    (show ¬ Disjoint A C from fun d => hx (Or.inr (Or.inr d)))
  obtain ⟨v,hv,hvc⟩ := Finset.not_subset.mp
    (show ¬ A ⊆ C from fun sub => hx (Or.inl sub))
  intro r hr
  have extend (b : α) (hb : b ∈ A) (hbc : b ∉ C)
      (hsub : seed r ⊆ seed (u,b) ∪ C) : Reach F p r := by
    exact Relation.ReflTransGen.tail (h (u,b) (seed_subset.mpr ⟨hu,hb⟩))
      (Or.inr ⟨C, hc, Finset.not_disjoint_iff.mpr ⟨u, by simp [seed], huc⟩,
        fun sub => hbc (seed_subset.mp sub).2, hsub⟩)
  obtain ⟨hx, hy⟩ := seed_subset.mp hr
  by_cases hxC : r.1 ∈ C
  · by_cases hyC : r.2 ∈ C
    · exact extend v hv hvc ((seed_subset.mpr ⟨hxC, hyC⟩).trans Finset.subset_union_right)
    · exact extend r.2 ((Finset.mem_union.mp hy).resolve_right hyC) hyC
        (seed_subset.mpr ⟨Finset.mem_union_right _ hxC, by simp [seed]⟩)
  · have hxA := (Finset.mem_union.mp hx).resolve_right hxC
    by_cases hyC : r.2 ∈ C
    · exact extend r.1 hxA hxC
        (seed_subset.mpr ⟨by simp [seed], Finset.mem_union_right _ hyC⟩)
    · exact h r (seed_subset.mpr ⟨hxA, (Finset.mem_union.mp hy).resolve_right hyC⟩)

private theorem reach_fuel {F : Finset (Finset α)} {p : α × α} (k : ℕ) (A : Finset α)
    (h : ∀ r, seed r ⊆ A → Reach F p r) :
    ∀ r, seed r ⊆ closureFuel F k A → Reach F p r := by
  classical
  induction k generalizing A with
  | zero => exact h
  | succ k ih =>
    apply ih (advance F A)
    unfold advance
    split_ifs with hh
    · exact reach_inflate h (Classical.choose_spec hh).1 (Classical.choose_spec hh).2
    · exact h

variable [Fintype α]

theorem reach_iff (F : Finset (Finset α)) (p r : α × α) :
    Reach F p r ↔ seed r ⊆ close F (seed p) := by
  constructor
  · intro h
    induction h with
    | refl => exact (closure_spec F _).1
    | tail _ harc ih => exact arc_bound (closure_spec F _).2.1 ih harc
  · exact reach_fuel (Fintype.card α) (seed p)
      (fun _ h => Relation.ReflTransGen.single (Or.inl h)) r

theorem reach_closure (F : Finset (Finset α)) (p r : α × α) :
    Reach F p r ↔ close F (seed r) ⊆ close F (seed p) := by
  rw [reach_iff]
  exact ⟨(closure_spec F _).2.2 _ (closure_spec F _).2.1,
    fun h => (closure_spec F _).1.trans h⟩

end SoftCluster
