import SpeciesRemovalKernel.Defs

namespace SpeciesRemovalKernel.Tree
variable {α : Type*} [DecidableEq α]

theorem support_keep (t : Tree α) (K : Finset α) :
    support (keep t K) = support t ∩ K := by
  induction t with
  | empty => simp [keep, support]
  | tip x => by_cases hx : x ∈ K <;> simp [keep, support, hx]
  | fork l r ihl ihr =>
      ext x
      simp [keep, support, ihl, ihr, and_or_left]

theorem keep_keep (t : Tree α) (A B : Finset α) :
    keep (keep t A) B = keep t (A ∩ B) := by
  induction t with
  | empty => rfl
  | tip x => by_cases ha : x ∈ A <;> by_cases hb : x ∈ B <;>
      simp [keep, ha, hb]
  | fork l r ihl ihr => simp [keep, ihl, ihr]

theorem support_ofList (xs : List α) : support (ofList xs) = xs.toFinset := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ofList, support, ih]

theorem support_bundle (A : Finset α) : support (bundle A) = A := by
  simp [bundle, support_ofList]

theorem sep_support {S : Tree α} {A B : Finset α} (hab : Sep S A B) :
    A ⊆ support S ∧ B ⊆ support S := by
  induction S with
  | empty => exact False.elim hab
  | tip x => exact False.elim hab
  | fork l r ihl ihr =>
      rcases hab with h | h | h | h
      · exact ⟨Finset.Subset.trans h.1 Finset.subset_union_left,
          Finset.Subset.trans h.2 Finset.subset_union_right⟩
      · exact ⟨Finset.Subset.trans h.1 Finset.subset_union_right,
          Finset.Subset.trans h.2 Finset.subset_union_left⟩
      · exact ⟨Finset.Subset.trans (ihl h).1 Finset.subset_union_left,
          Finset.Subset.trans (ihl h).2 Finset.subset_union_left⟩
      · exact ⟨Finset.Subset.trans (ihr h).1 Finset.subset_union_right,
          Finset.Subset.trans (ihr h).2 Finset.subset_union_right⟩

theorem sep_mono {S : Tree α} {A B C D : Finset α}
    (hab : Sep S A B) (hca : C ⊆ A) (hdb : D ⊆ B) : Sep S C D := by
  induction S with
  | empty => exact False.elim hab
  | tip x => exact False.elim hab
  | fork l r ihl ihr =>
      rcases hab with h | h | h | h
      · exact Or.inl ⟨hca.trans h.1, hdb.trans h.2⟩
      · exact Or.inr (Or.inl ⟨hca.trans h.1, hdb.trans h.2⟩)
      · exact Or.inr (Or.inr (Or.inl (ihl h)))
      · exact Or.inr (Or.inr (Or.inr (ihr h)))

theorem subtree_trans {t u v : Tree α} (htu : Subtree t u) (huv : Subtree u v) :
    Subtree t v := by
  induction huv with
  | here => exact htu
  | left h ih => exact Subtree.left ih
  | right h ih => exact Subtree.right ih

theorem sep_subtree {t S : Tree α} (ht : Subtree t S)
    {A B : Finset α} (hab : Sep t A B) : Sep S A B := by
  induction ht with
  | here => exact hab
  | left _ ih => exact Or.inr (Or.inr (Or.inl ih))
  | right _ ih => exact Or.inr (Or.inr (Or.inr ih))

theorem md_keep_subtree (t : Tree α) (K : Finset α)
    {S : Tree α} (ht : Subtree t S) : MD S (keep t K) := by
  induction t generalizing S with
  | empty => trivial
  | tip x => by_cases hx : x ∈ K <;> simp [keep, MD, hx]
  | fork l r ihl ihr =>
      refine ⟨ihl (subtree_trans (Subtree.left (Subtree.here l)) ht),
        ihr (subtree_trans (Subtree.right (Subtree.here r)) ht), ?_⟩
      apply Or.inr; apply Or.inr; apply Or.inr
      apply sep_subtree ht
      exact Or.inl ⟨by rw [support_keep]; exact Finset.inter_subset_left,
        by rw [support_keep]; exact Finset.inter_subset_left⟩

theorem md_subtree {S t u : Tree α} (ht : Subtree t u) (hu : MD S u) : MD S t := by
  induction ht with
  | here => exact hu
  | left _ ih => exact ih hu.1
  | right _ ih => exact ih hu.2.1

theorem subtree_keep {t u : Tree α} (ht : Subtree t u) (K : Finset α) :
    Subtree (keep t K) (keep u K) := by
  induction ht with
  | here t => exact Subtree.here _
  | left _ ih => exact Subtree.left ih
  | right _ ih => exact Subtree.right ih

theorem member_subtree_combine {ts : List (Tree α)} {t : Tree α} (h : t ∈ ts) :
    Subtree t (combine ts) := by
  induction ts with
  | nil => simp at h
  | cons x xs ih =>
      rcases List.mem_cons.mp h with rfl | hm
      · exact Subtree.left (Subtree.here t)
      · exact Subtree.right (ih hm)

theorem keep_combine (ts : List (Tree α)) (K : Finset α) :
    keep (combine ts) K = combine (ts.map (fun t => keep t K)) := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp [combine, keep, ih]

theorem support_combine_contains {ts : List (Tree α)} {t : Tree α} {x : α}
    (ht : t ∈ ts) (hx : x ∈ support t) : x ∈ support (combine ts) := by
  induction ts with
  | nil => simp at ht
  | cons u us ih =>
      rcases List.mem_cons.mp ht with rfl | hm
      · exact Finset.mem_union_left _ hx
      · exact Finset.mem_union_right _ (ih hm)

theorem md_combine_shared {S : Tree α} {x : α} (ts : List (Tree α))
    (hm : ∀ t ∈ ts, MD S t) (hx : ∀ t ∈ ts, x ∈ support t) :
    MD S (combine ts) := by
  induction ts with
  | nil => trivial
  | cons t ts ih =>
      refine ⟨hm t (by simp), ih (by intro u hu; exact hm u (by simp [hu]))
        (by intro u hu; exact hx u (by simp [hu])), ?_⟩
      cases ts with
      | nil => exact Or.inr (Or.inl rfl)
      | cons u us =>
          apply Or.inr; apply Or.inr; apply Or.inl
          exact ⟨x, Finset.mem_inter.mpr ⟨hx t (by simp),
            support_combine_contains (by simp) (hx u (by simp))⟩⟩

theorem support_join (l r : Tree α) : support (join l r) = support l ∪ support r := by
  cases l <;> cases r <;> simp [join, support]

theorem support_tidy (t : Tree α) : support (tidy t) = support t := by
  induction t with
  | empty => rfl
  | tip x => rfl
  | fork l r ihl ihr => simp [tidy, support_join, support, ihl, ihr]

theorem md_join_iff (S l r : Tree α) :
    MD S (join l r) ↔ MD S (fork l r) := by
  cases l <;> cases r <;> simp [join, MD, Good, support]

theorem md_tidy_gene_iff (S t : Tree α) : MD S (tidy t) ↔ MD S t := by
  induction t with
  | empty => rfl
  | tip x => rfl
  | fork l r ihl ihr =>
      simp only [tidy, md_join_iff, MD, support_tidy, ihl, ihr]

theorem sep_join_iff (l r : Tree α) (A B : Finset α)
    (ha : A.Nonempty) (hb : B.Nonempty) :
    Sep (join l r) A B ↔ Sep (fork l r) A B := by
  have ha0 : ¬ A ⊆ (∅ : Finset α) := by simpa using ha.ne_empty
  have hb0 : ¬ B ⊆ (∅ : Finset α) := by simpa using hb.ne_empty
  cases l <;> cases r <;> simp [join, Sep, support, ha0, hb0]

theorem sep_tidy_iff (S : Tree α) (A B : Finset α)
    (ha : A.Nonempty) (hb : B.Nonempty) : Sep (tidy S) A B ↔ Sep S A B := by
  induction S with
  | empty => rfl
  | tip x => rfl
  | fork l r ihl ihr =>
      rw [tidy, sep_join_iff _ _ _ _ ha hb]
      simp only [Sep, support_tidy, ihl, ihr]

theorem good_tidy_species_iff (S : Tree α) (A B : Finset α) :
    Good (tidy S) A B ↔ Good S A B := by
  by_cases ha : A = ∅
  · simp [Good, ha]
  by_cases hb : B = ∅
  · simp [Good, hb]
  simp only [Good, ha, hb, false_or]
  rw [sep_tidy_iff S A B (Finset.nonempty_iff_ne_empty.mpr ha)
    (Finset.nonempty_iff_ne_empty.mpr hb)]

theorem md_tidy_species_iff (S t : Tree α) : MD (tidy S) t ↔ MD S t := by
  induction t with
  | empty => rfl
  | tip x => rfl
  | fork l r ihl ihr => simp only [MD, ihl, ihr, good_tidy_species_iff]

theorem md_tidy_iff (S t : Tree α) : MD (tidy S) (tidy t) ↔ MD S t := by
  rw [md_tidy_gene_iff, md_tidy_species_iff]

theorem unique_ofList (xs : List α) (hn : xs.Nodup) : Unique (ofList xs) := by
  induction xs with
  | nil => trivial
  | cons x xs ih =>
      rcases List.nodup_cons.mp hn with ⟨hx,ht⟩
      refine ⟨trivial,ih ht,?_⟩
      simpa [support, support_ofList] using hx

@[simp] theorem unique_bundle (A : Finset α) : Unique (bundle A) :=
  unique_ofList _ (Finset.nodup_toList _)

theorem noUnary_tidy (t : Tree α) : NoUnary (tidy t) := by
  induction t with
  | empty => trivial
  | tip x => trivial
  | fork l r ihl ihr =>
      cases hl : tidy l <;> cases hr : tidy r <;>
        simp_all [tidy, join, NoUnary]

theorem unique_tidy {t : Tree α} (ht : Unique t) : Unique (tidy t) := by
  induction t with
  | empty => trivial
  | tip x => trivial
  | fork l r ihl ihr =>
      have hdl : Unique (tidy l) := ihl ht.1
      have hdr : Unique (tidy r) := ihr ht.2.1
      have hdis : Disjoint (support (tidy l)) (support (tidy r)) := by
        simpa [support_tidy] using ht.2.2
      cases hl : tidy l <;> cases hr : tidy r <;>
        simp_all [tidy, join, Unique]

end SpeciesRemovalKernel.Tree
