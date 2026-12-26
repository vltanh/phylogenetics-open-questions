module

public import AfricanRootBackbones.Depth

@[expose] public section

namespace AfricanRootBackbones

private theorem spine_labels {α : Type} [DecidableEq α] (B : Finset α) (ws : List α)
    (t : Tree α) (h : displaysSpine B ws t) : t.labels = B ∪ ws.toFinset := by
  induction ws generalizing t with
  | nil => simpa [displaysSpine] using h
  | cons a ws ih =>
    cases t with
    | leaf b => exact False.elim h
    | fork l r =>
      rcases h with ⟨rfl,hs⟩ | ⟨rfl,hs⟩
      · simp [ih r hs]
      · simp [ih l hs]

private def SpineClades {α : Type} [DecidableEq α] (B : Finset α) (ws : List α)
    (t : Tree α) : Prop :=
  ∀ j : ℕ, 1 ≤ j → j ≤ ws.length → hasClade (B ∪ (ws.drop j).toFinset) t

private theorem spine_clades {α : Type} [DecidableEq α] (B : Finset α) (ws : List α)
    (t : Tree α) (h : displaysSpine B ws t) : SpineClades B ws t := by
  induction ws generalizing t with
  | nil => intro j h1 h2; simp at h2; omega
  | cons a ws ih =>
    intro j h1 h2
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    have hk : k ≤ ws.length := by simp at h2; omega
    change hasClade (B ∪ (ws.drop k).toFinset) t
    cases t with
    | leaf b => exact False.elim h
    | fork l r =>
      rcases h with ⟨rfl,hs⟩ | ⟨rfl,hs⟩
      · refine Or.inr (Or.inr ?_)
        cases k with
        | zero => simpa [← spine_labels B ws r hs] using clade_labels r
        | succ k => exact ih r hs _ (by omega) hk
      · refine Or.inr (Or.inl ?_)
        cases k with
        | zero => simpa [← spine_labels B ws l hs] using clade_labels l
        | succ k => exact ih l hs _ (by omega) hk

private theorem fork_complement {α : Type} [DecidableEq α] (off main : Tree α)
    {a : α} {C : Finset α} (ha : a ∉ C)
    (hl : off.labels ∪ main.labels = insert a C)
    (hn : off.leaves.Nodup) (hd : off.leaves.Disjoint main.leaves)
    (hc : C ⊆ main.labels) :
    off = .leaf a ∧ main.labels = C := by
  have hsmall : off.labels ⊆ {a} := by
    intro x hx
    have htot : x ∈ insert a C := hl ▸ Finset.mem_union_left _ hx
    rcases Finset.mem_insert.mp htot with rfl | hh
    · simp
    · exact False.elim (hd (by simpa using hx) (by simpa using hc hh))
  have he : off.labels = {a} := by
    obtain ⟨x,hx⟩ := labels_nonempty off
    have hxa : x = a := Finset.mem_singleton.mp (hsmall hx)
    exact Finset.Subset.antisymm hsmall (Finset.singleton_subset_iff.mpr (hxa ▸ hx))
  have hal : a ∈ off.labels := by simp [he]
  have hlarge : main.labels ⊆ C := by
    intro x hx
    have htot : x ∈ insert a C := hl ▸ Finset.mem_union_right _ hx
    rcases Finset.mem_insert.mp htot with rfl | hh
    · exact False.elim (hd (by simpa using hal) (by simpa using hx))
    · exact hh
  exact ⟨labels_of_singleton off a hn he,Finset.Subset.antisymm hlarge hc⟩

private theorem clade_excludes_head {α : Type} [DecidableEq α] (main : Tree α)
    {a : α} {C : Finset α} (ha : a ∉ C) :
    (hasClade C (.fork (.leaf a) main) → hasClade C main) ∧
      (hasClade C (.fork main (.leaf a)) → hasClade C main) := by
  have hsingle : ¬ hasClade C (.leaf a) := by
    intro hh
    exact ha ((show C = {a} from hh).symm ▸ Finset.mem_singleton_self a)
  constructor
  · rintro (h | h | h)
    · have ht : a ∈ (Tree.fork (.leaf a) main).labels := by simp
      exact False.elim (ha (h.symm ▸ ht))
    · exact False.elim (hsingle h)
    · exact h
  · rintro (h | h | h)
    · have ht : a ∈ (Tree.fork main (.leaf a)).labels := by simp
      exact False.elim (ha (h.symm ▸ ht))
    · exact h
    · exact False.elim (hsingle h)

private theorem clades_spine {α : Type} [DecidableEq α] (B : Finset α) (ws : List α)
    (t : Tree α) (hv : t.validOn (B ∪ ws.toFinset)) (_ht : B.Nonempty)
    (hn : ws.Nodup) (hw : ∀ a ∈ ws, a ∉ B)
    (hs : SpineClades B ws t) : displaysSpine B ws t := by
  induction ws generalizing t with
  | nil => simpa [displaysSpine] using hv.2
  | cons a ws ih =>
    have ha : a ∉ B ∪ ws.toFinset := by
      simp [hw a (by simp),(List.nodup_cons.mp hn).1]
    have hw' : ∀ x ∈ ws, x ∉ B := fun x hx => hw x (List.mem_cons_of_mem a hx)
    have hfirst : hasClade (B ∪ ws.toFinset) t := by simpa using hs 1 (by omega) (by simp)
    have htot : t.labels = insert a (B ∪ ws.toFinset) := by simpa using hv.2
    have htip : a ∈ t.labels := by simp [htot]
    cases t with
    | leaf x =>
      have he : B ∪ ws.toFinset = {x} := hfirst
      have ex : a = x := by simpa using htip
      exact False.elim (ha (by simp [he,ex]))
    | fork l r =>
      have hn' := (nodup_fork l r).mp hv.1
      have hL : l.labels ∪ r.labels = insert a (B ∪ ws.toFinset) := by simpa only [labels_fork] using htot
      have hcr (main : Tree α)
          (hsplit : Tree.fork l r = .fork (.leaf a) main ∨ Tree.fork l r = .fork main (.leaf a)) :
          SpineClades B ws main := by
        intro j hj hj'
        have hparent := hs (j+1) (by omega) (by simp; omega)
        have hmissing : a ∉ B ∪ (ws.drop j).toFinset := by
          intro hh
          exact ha ((Finset.mem_union.mp hh).elim (Finset.mem_union_left _)
            (fun hh => Finset.mem_union_right _ (by simpa using List.mem_of_mem_drop (List.mem_toFinset.mp hh))))
        have hc : hasClade (B ∪ (ws.drop j).toFinset) (.fork l r) := by simpa using hparent
        rcases hsplit with he | he
        · exact (clade_excludes_head main hmissing).1 (he ▸ hc)
        · exact (clade_excludes_head main hmissing).2 (he ▸ hc)
      rcases hfirst with he | h | h
      · exact False.elim (ha (he ▸ htip))
      · obtain ⟨hside,hmain⟩ := fork_complement r l ha (by rw [Finset.union_comm]; exact hL)
          hn'.2.1 hn'.2.2.symm (clade_subset_labels h)
        exact Or.inr ⟨hside,ih l ⟨hn'.1,hmain⟩ hn.of_cons hw' (hcr l (Or.inr (by rw [hside])))⟩
      · obtain ⟨hside,hmain⟩ := fork_complement l r ha hL hn'.1 hn'.2.2 (clade_subset_labels h)
        exact Or.inl ⟨hside,ih r ⟨hn'.2.1,hmain⟩ hn.of_cons hw' (hcr r (Or.inl (by rw [hside])))⟩

private theorem complement_take {α : Type} [DecidableEq α] (B : Finset α) (ws : List α) (j : ℕ)
    (hn : ws.Nodup) (hw : ∀ a ∈ ws, a ∉ B) :
    (B ∪ ws.toFinset) \ (B ∪ (ws.drop j).toFinset) = (ws.take j).toFinset := by
  have hnd : ((ws.take j) ++ (ws.drop j)).Nodup := by simpa using hn
  have hsep := (List.nodup_append.mp hnd).2.2
  ext a
  simp only [Finset.mem_sdiff,Finset.mem_union,List.mem_toFinset]
  constructor
  · rintro ⟨hb | hall,hn⟩
    · exact False.elim (hn (Or.inl hb))
    · have hboth : a ∈ ws.take j ++ ws.drop j := by simpa using hall
      exact (List.mem_append.mp hboth).resolve_right (fun h => hn (Or.inr h))
  · intro ha
    have hw' : a ∈ ws := List.mem_of_mem_take ha
    exact ⟨Or.inr hw',fun h => h.elim (hw a hw') (fun hh => hsep a ha a hh rfl)⟩

theorem backbone_iff_splits {α : Type} [DecidableEq α]
    (X B : Finset α) (t : Tree α) (o : α) (d : ℕ) (witnesses : List α)
    (hValid : t.validOn X) (_hSize : 2 ≤ X.card) (hTarget : B.Nonempty)
    (hSubset : B ⊆ X) (hOutgroup : o ∉ X)
    (hWitnesses : witnesses ∈ witnessLists d (X \ B)) :
    displaysBackbone B witnesses t ↔ displaysSpineSplits B o witnesses t := by
  obtain ⟨_,hn,hw⟩ := (witness_lists_eq _ _ _).mp hWitnesses
  have hw' : ∀ a ∈ witnesses, a ∉ B := fun a ha => (Finset.mem_sdiff.mp (hw a ha)).2
  have hsub : B ∪ witnesses.toFinset ⊆ X := Finset.union_subset hSubset
    (fun a ha => (Finset.mem_sdiff.mp (hw a (List.mem_toFinset.mp ha))).1)
  have hV (u : Tree α) (hu : restrictTree (B ∪ witnesses.toFinset) t = some u) :
      u.validOn (B ∪ witnesses.toFinset) := by
    have hv := restrict_valid hValid.1 hu
    rwa [show t.labels = X from hValid.2, Finset.inter_eq_right.mpr hsub] at hv
  constructor
  · rintro ⟨u,hu,hs⟩
    have hv := hV u hu
    refine ⟨u,hu,fun j h1 h2 => ⟨?_,spine_clades B witnesses u hs j h1 h2,?_⟩⟩
    · intro ho
      apply hOutgroup
      apply hsub
      rw [← hv.2]
      simpa using ho
    · rw [hv.2, complement_take B witnesses j hn hw']
  · rintro ⟨u,hu,hs⟩
    exact ⟨u,hu,clades_spine B witnesses u (hV u hu) hTarget hn hw' (fun j h1 h2 => (hs j h1 h2).2.1)⟩

end AfricanRootBackbones
