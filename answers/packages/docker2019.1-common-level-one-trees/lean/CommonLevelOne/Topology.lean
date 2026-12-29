module

public import CommonLevelOne.ClusterDefs

@[expose] public section

namespace CommonLevelOne

namespace Tree

variable {α : Type} [DecidableEq α]

@[simp] theorem mem_taxa (t : Tree α) (i : α) : i ∈ t.taxa ↔ i ∈ t.leaves := by
  simp [taxa]

@[simp] theorem taxa_leaf (a : α) : (leaf a).taxa = {a} := by
  simp [taxa, leaves]

@[simp] theorem taxa_fork (l r : Tree α) : (fork l r).taxa = l.taxa ∪ r.taxa := by
  simp [taxa, leaves]

theorem taxa_nonempty (t : Tree α) : t.taxa.Nonempty := by
  induction t with
  | leaf x => simp
  | fork u v hi _ =>
    rw [taxa_fork]
    exact hi.mono Finset.subset_union_left

theorem wf_fork (l r : Tree α) :
    (fork l r).leaves.Nodup ↔
      l.leaves.Nodup ∧ r.leaves.Nodup ∧ Disjoint l.taxa r.taxa := by
  simp [leaves,List.nodup_append,Finset.disjoint_left]
  aesop

theorem top_clade (t : Tree α) : Clade t.taxa t := by
  cases t <;> simp [Clade]

theorem clade_bounds {t : Tree α} {C : Finset α} (hc : Clade C t) :
    C.Nonempty ∧ C ⊆ t.taxa := by
  induction t with
  | leaf x =>
    simp only [Clade] at hc
    simp [hc]
  | fork l r il ir =>
    rcases hc with h | h | h
    · rw [← taxa_fork] at h
      rw [h]
      exact ⟨taxa_nonempty _,Finset.Subset.refl _⟩
    · rw [taxa_fork]
      exact ⟨(il h).1,(il h).2.trans Finset.subset_union_left⟩
    · rw [taxa_fork]
      exact ⟨(ir h).1,(ir h).2.trans Finset.subset_union_right⟩

omit [DecidableEq α] in
private theorem no_cover {A B : Finset α} (h : Disjoint A B) (hn : A.Nonempty) :
    ¬ A ⊆ B := by
  obtain ⟨x,hx⟩ := hn
  exact fun hsub => Finset.disjoint_left.mp h hx (hsub hx)

omit [DecidableEq α] in
private theorem both {C A B : Finset α} (h : Disjoint A B)
    (hn : C.Nonempty) (ha : C ⊆ A) (hb : C ⊆ B) : False := by
  obtain ⟨x,hx⟩ := hn
  exact Finset.disjoint_left.mp h (ha hx) (hb hx)

private theorem sides {C : Finset α} {u v : Tree α}
    (hc : Clade C (.fork u v)) (small : C ≠ u.taxa ∪ v.taxa) :
    C ⊆ u.taxa ∨ C ⊆ v.taxa := by
  rcases hc with he | hu | hv
  · contradiction
  · exact Or.inl (clade_bounds hu).2
  · exact Or.inr (clade_bounds hv).2

private theorem left_iff {C : Finset α} {u v : Tree α}
    (hd : Disjoint u.taxa v.taxa) (sub : C ⊆ u.taxa) :
    Clade C (.fork u v) ↔ Clade C u := by
  refine ⟨?_,fun h => Or.inr (Or.inl h)⟩
  rintro (he | hu | hv)
  · rw [he] at sub
    exact (no_cover hd.symm (taxa_nonempty v) (Finset.subset_union_right.trans sub)).elim
  · exact hu
  · exact (both hd (clade_bounds hv).1 sub (clade_bounds hv).2).elim

private theorem swap (C : Finset α) (u v : Tree α) :
    Clade C (.fork u v) ↔ Clade C (.fork v u) := by
  simp only [Clade,Finset.union_comm,or_comm]

private theorem align {A B C D : Finset α}
    (hc : C.Nonempty) (hd : D.Nonempty)
    (dis : Disjoint C D) (eq : A ∪ B = C ∪ D)
    (hs : A ⊆ C ∨ A ⊆ D) (ht : B ⊆ C ∨ B ⊆ D) :
    A = C ∧ B = D ∨ A = D ∧ B = C := by
  have tet : C ⊆ A ∪ B := by rw [eq]; exact Finset.subset_union_left
  have tet' : D ⊆ A ∪ B := by rw [eq]; exact Finset.subset_union_right
  have rev {a b c d : Finset α} (h : Disjoint c d)
      (t : c ⊆ a ∪ b) (sub : b ⊆ d) : c ⊆ a := by
    intro x hx
    exact (Finset.mem_union.mp (t hx)).resolve_right (fun hy =>
      Finset.disjoint_left.mp h hx (sub hy))
  rcases hs with hs | hs <;> rcases ht with ht | ht
  · exact (no_cover dis.symm hd (tet'.trans (Finset.union_subset hs ht))).elim
  · have t : D ⊆ B ∪ A := by rwa [Finset.union_comm]
    exact Or.inl ⟨hs.antisymm (rev dis tet ht),ht.antisymm (rev dis.symm t hs)⟩
  · have t : C ⊆ B ∪ A := by rwa [Finset.union_comm]
    exact Or.inr ⟨hs.antisymm (rev dis.symm tet' ht),ht.antisymm (rev dis t hs)⟩
  · exact (no_cover dis hc (tet.trans (Finset.union_subset hs ht))).elim

private theorem project {a b c d : Tree α}
    (hd : Disjoint a.taxa b.taxa) (hd' : Disjoint c.taxa d.taxa)
    (eq : a.taxa = c.taxa)
    (same : ∀ C, Clade C (.fork a b) ↔ Clade C (.fork c d)) :
    ∀ C, Clade C a ↔ Clade C c := by
  intro C
  constructor
  · intro h
    have sub : C ⊆ c.taxa := eq ▸ (clade_bounds h).2
    exact (left_iff hd' sub).mp ((same C).mp (Or.inr (Or.inl h)))
  · intro h
    have sub : C ⊆ a.taxa := eq.symm ▸ (clade_bounds h).2
    exact (left_iff hd sub).mp ((same C).mpr (Or.inr (Or.inl h)))

private theorem fork_not_leaf {a b : Tree α} {x : α}
    (hd : Disjoint a.taxa b.taxa)
    (same : ∀ C, Clade C (.fork a b) ↔ Clade C (.leaf x)) : False := by
  have ha : a.taxa = {x} := (same _).mp (Or.inr (Or.inl (top_clade a)))
  have hb : b.taxa = {x} := (same _).mp (Or.inr (Or.inr (top_clade b)))
  simp [ha,hb] at hd

theorem iso_clades {t u : Tree α} (ht : t.leaves.Nodup) (hu : u.leaves.Nodup) :
    Iso t u ↔ ∀ C, Clade C t ↔ Clade C u := by
  constructor
  · intro h
    clear ht hu
    induction h with
    | leaf => exact fun _ => Iff.rfl
    | @direct a b c d _ _ ia ib =>
      have ac := Finset.Subset.antisymm (clade_bounds ((ia _).mp (top_clade a))).2
        (clade_bounds ((ia _).mpr (top_clade c))).2
      have bd := Finset.Subset.antisymm (clade_bounds ((ib _).mp (top_clade b))).2
        (clade_bounds ((ib _).mpr (top_clade d))).2
      intro C
      simp only [Clade,ac,bd,ia,ib]
    | @swapped a b c d _ _ ia ib =>
      have ad := Finset.Subset.antisymm (clade_bounds ((ia _).mp (top_clade a))).2
        (clade_bounds ((ia _).mpr (top_clade d))).2
      have bc := Finset.Subset.antisymm (clade_bounds ((ib _).mp (top_clade b))).2
        (clade_bounds ((ib _).mpr (top_clade c))).2
      intro C
      rw [swap C c d]
      simp only [Clade,ad,bc,ia,ib]
  · intro same
    induction t generalizing u with
    | leaf x =>
      cases u with
      | leaf y =>
        have he : ({x} : Finset α) = {y} := (same _).mp rfl
        have : x = y := by simpa using he
        subst y
        exact .leaf x
      | fork c d => exact (fork_not_leaf ((wf_fork c d).mp hu).2.2 (fun C => (same C).symm)).elim
    | fork a b ia ib =>
      obtain ⟨ha,hb,hab⟩ := (wf_fork a b).mp ht
      cases u with
      | leaf x => exact (fork_not_leaf hab same).elim
      | fork c d =>
        obtain ⟨hc,hd,hcd⟩ := (wf_fork c d).mp hu
        have eq := Finset.Subset.antisymm
          (clade_bounds ((same _).mp (top_clade _))).2
          (clade_bounds ((same _).mpr (top_clade _))).2
        rw [taxa_fork,taxa_fork] at eq
        have asub := sides ((same a.taxa).mp (Or.inr (Or.inl (top_clade a))))
          (by
            intro heq
            apply no_cover hab.symm (taxa_nonempty b)
            rw [heq,← eq]
            exact Finset.subset_union_right)
        have bsub := sides ((same b.taxa).mp (Or.inr (Or.inr (top_clade b))))
          (by
            intro heq
            apply no_cover hab (taxa_nonempty a)
            rw [heq,← eq]
            exact Finset.subset_union_left)
        rcases align (taxa_nonempty c) (taxa_nonempty d) hcd eq asub bsub with
          ⟨ac,bd⟩ | ⟨ad,bc⟩
        · exact .direct (ia ha hc (project hab hcd ac same))
            (ib hb hd (project hab.symm hcd.symm bd (fun C =>
              (swap C b a).trans ((same C).trans (swap C c d)))))
        · exact .swapped (ia ha hd (project hab hcd.symm ad (fun C =>
              (same C).trans (swap C c d))))
            (ib hb hc (project hab.symm hcd bc (fun C => (swap C b a).trans (same C))))

end Tree
end CommonLevelOne
