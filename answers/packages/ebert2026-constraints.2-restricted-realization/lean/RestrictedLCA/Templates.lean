module

public import RestrictedLCA.TemplateDefs
public import RestrictedLCA.Level

@[expose] public noncomputable section

open RestrictedLCA
open scoped Classical

namespace RestrictedLCAProof

variable {X J : Type} {code : X → Option J} {A B : Set X}

lemma fan_touch (ha : A ∈ fan code) (hb : B ∈ fan code) (ht : Touch A B) :
    ∃ j, A = petals code j := by
  rcases ha with rfl | ⟨x,rfl⟩ | rfl | h
  · exact (ht.2.2 (Set.subset_univ _)).elim
  · obtain ⟨y,hy,hy'⟩ := ht.1
    obtain rfl := Set.mem_singleton_iff.mp hy
    exact (ht.2.1 (Set.singleton_subset_iff.mpr hy')).elim
  · rcases hb with rfl | ⟨x,rfl⟩ | rfl | ⟨j,rfl⟩
    · exact (ht.2.1 (Set.subset_univ _)).elim
    · obtain ⟨y,hy,hy'⟩ := ht.1
      obtain rfl := Set.mem_singleton_iff.mp hy'
      exact (ht.2.2 (Set.singleton_subset_iff.mpr hy)).elim
    · exact (ht.2.1 Set.Subset.rfl).elim
    · exact (ht.2.1 (fun _ h => Or.inl h)).elim
  · exact h

lemma fan_kernel (ha : A ∈ fan code) (hb : B ∈ fan code) (ht : Touch A B) :
    A ∩ B = {x | code x = none} := by
  obtain ⟨j,rfl⟩ := fan_touch ha hb ht
  obtain ⟨k,rfl⟩ := fan_touch hb ha (touch_swap ht)
  have hjk : j ≠ k := fun h => ht.2.1 (h ▸ Set.Subset.rfl)
  ext x
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, petals]
  grind

theorem fan_level {X J : Type} (code : X → Option J) : LevelLaw (fan code) := by
  intro A ha B hb D hd hab had
  exact (fan_kernel ha hb hab).trans (fan_kernel ha hd had).symm

theorem fan_gall {X : Type} (code : X → Option Bool) : GallLaw (fan code) := by
  intro A ha B hb D hd hab had hbd
  obtain ⟨i,rfl⟩ := fan_touch ha hb hab
  obtain ⟨j,rfl⟩ := fan_touch hb hd hbd
  obtain ⟨k,rfl⟩ := fan_touch hd ha (touch_swap had)
  have h1 := hab.2.1
  have h2 := had.2.1
  have h3 := hbd.2.1
  cases i <;> cases j <;> cases k <;> simp_all

theorem fan_join {X J : Type} (code : X → Option J) (x y : X) (hne : x ≠ y)
    (i : J) (hx : code x = some i) :
    ClusterJoin (fan code) x y (if code y = none ∨ code y = some i then
      petals code i else Set.univ) := by
  have h (D : Set X) (hd : D ∈ fan code) (hxd : x ∈ D) (hyd : y ∈ D) :
      D = Set.univ ∨ D = petals code i := by
    rcases hd with rfl | ⟨z,rfl⟩ | rfl | ⟨j,rfl⟩
    · exact .inl rfl
    · exact (hne ((Set.mem_singleton_iff.mp hxd).trans (Set.mem_singleton_iff.mp hyd).symm)).elim
    · simp [hx] at hxd
    · simp [petals, hx] at hxd
      exact .inr (by rw [hxd])
  split
  · next hy =>
    refine ⟨Or.inr (Or.inr (Or.inr ⟨i,rfl⟩)), Set.singleton_subset_iff.mpr (Or.inr hx),
      Set.singleton_subset_iff.mpr hy, ?_⟩
    intro D hd hxd hyd
    rcases h D hd (Set.singleton_subset_iff.mp hxd) (Set.singleton_subset_iff.mp hyd) with rfl | rfl
    · exact Set.subset_univ _
    · exact le_rfl
  · next hy =>
    refine ⟨Or.inl rfl, Set.subset_univ _,Set.subset_univ _, ?_⟩
    intro D hd hxd hyd
    rcases h D hd (Set.singleton_subset_iff.mp hxd) (Set.singleton_subset_iff.mp hyd) with rfl | rfl
    · exact le_rfl
    exact (hy (Set.singleton_subset_iff.mp hyd)).elim

theorem normal_private {I : Type} (f : I → Bool) : Private (normalFamily f) := by
  intro A ha
  rcases ha with rfl | ⟨x,rfl⟩ | rfl | ⟨b,rfl⟩ | ⟨i,rfl⟩
  · exact ⟨.anchor false,Set.mem_univ _,fun _ _ _ => Or.inr (Set.subset_univ _)⟩
  · exact ⟨x,Set.mem_singleton _,fun _ _ hx => Or.inl (Set.singleton_subset_iff.mpr hx)⟩
  · refine ⟨.anchor false,by simp [inside],?_⟩
    rintro D (rfl | ⟨y,rfl⟩ | rfl | ⟨b,rfl⟩ | ⟨i,rfl⟩) h
    · exact Or.inl (Set.subset_univ _)
    · simp [inside] at h ⊢
      simp [← h]
    · exact Or.inl le_rfl
    · exact Or.inr (fun _ hx => hx.imp (fun h => ⟨b,h⟩)
        (fun ⟨i,h,_⟩ => ⟨i,h⟩))
    · simp [marker] at h
  · refine ⟨.anchor b,by simp [wing],?_⟩
    rintro D (rfl | ⟨y,rfl⟩ | rfl | ⟨c,rfl⟩ | ⟨i,rfl⟩) h
    · exact Or.inl (Set.subset_univ _)
    · have := (Set.mem_singleton_iff.mp h)
      subst y
      right
      simp [wing]
    · exact Or.inl (fun _ hx => hx.imp (fun h => ⟨b,h⟩)
        (fun ⟨i,h,_⟩ => ⟨i,h⟩))
    · simp [wing] at h
      rw [h]
      exact Or.inl le_rfl
    · simp [marker] at h
  · refine ⟨.out i,by simp [marker],?_⟩
    rintro D (rfl | ⟨y,rfl⟩ | rfl | ⟨b,rfl⟩ | ⟨j,rfl⟩) h
    · exact Or.inl (Set.subset_univ _)
    · have := (Set.mem_singleton_iff.mp h)
      subst y
      right
      simp [marker]
    · simp [inside] at h
    · simp [wing] at h
    · simp [marker] at h
      rw [h]
      exact Or.inl le_rfl

theorem normal_join {I : Type} (f : I → Bool) (i j : I) (hne : i ≠ j) :
    ClusterJoin (normalFamily f) (.copy i) (.copy j)
      (if f i = f j then wing f (f i) else inside) := by
  have data (D : Set (Mark I)) (hd : D ∈ normalFamily f)
      (hi : Mark.copy i ∈ D) (hj : Mark.copy j ∈ D) :
      D = Set.univ ∨ D = inside ∨ f i = f j ∧ D = wing f (f i) := by
    rcases hd with rfl | ⟨x,rfl⟩ | rfl | ⟨b,rfl⟩ | ⟨k,rfl⟩
    · exact Or.inl rfl
    · have h := (Set.mem_singleton_iff.mp hi).trans (Set.mem_singleton_iff.mp hj).symm
      exact (hne (Mark.copy.inj h)).elim
    · exact Or.inr (Or.inl rfl)
    · simp [wing] at hi hj
      exact Or.inr (Or.inr ⟨hi.trans hj.symm, by rw [hi]⟩)
    · simp [marker] at hi hj
      exact (hne (hi.trans hj.symm)).elim
  split
  · next e =>
    refine ⟨Or.inr (Or.inr (Or.inr (Or.inl ⟨_,rfl⟩))),
      Set.singleton_subset_iff.mpr (by simp [wing]),
      Set.singleton_subset_iff.mpr (by simp [wing,e]),?_⟩
    intro D hd hi hj
    rcases data _ hd (Set.singleton_subset_iff.mp hi) (Set.singleton_subset_iff.mp hj) with
      rfl | rfl | ⟨_,rfl⟩
    · exact Set.subset_univ _
    · exact fun _ hx => hx.imp (fun h => ⟨_,h⟩) (fun ⟨k,h,_⟩ => ⟨k,h⟩)
    · exact le_rfl
  · next e =>
    refine ⟨Or.inr (Or.inr (Or.inl rfl)),Set.singleton_subset_iff.mpr (by simp [inside]),
      Set.singleton_subset_iff.mpr (by simp [inside]),?_⟩
    intro D hd hi hj
    rcases data _ hd (Set.singleton_subset_iff.mp hi) (Set.singleton_subset_iff.mp hj) with
      rfl | rfl | ⟨h,_⟩
    · exact Set.subset_univ _
    · exact le_rfl
    · exact (e h).elim

theorem normal_outside {I : Type} (f : I → Bool) (i : I) (x : Mark I) (hx : x ∈ inside) :
    ClusterJoin (normalFamily f) x (.out i)
      (if x = .copy i then marker i else Set.univ) := by
  have hn : x ≠ .out i := by intro h; simp [h,inside] at hx
  have data (D : Set (Mark I)) (hd : D ∈ normalFamily f)
      (hi : x ∈ D) (hj : Mark.out i ∈ D) :
      D = Set.univ ∨ x = .copy i ∧ D = marker i := by
    rcases hd with rfl | ⟨x,rfl⟩ | rfl | ⟨b,rfl⟩ | ⟨k,rfl⟩
    · exact Or.inl rfl
    · exact (hn ((Set.mem_singleton_iff.mp hi).trans (Set.mem_singleton_iff.mp hj).symm)).elim
    · simp [inside] at hj
    · simp [wing] at hj
    · simp [marker] at hj
      subst k
      exact Or.inr ⟨by simpa [marker,hn] using hi,rfl⟩
  split
  · next e =>
    refine ⟨Or.inr (Or.inr (Or.inr (Or.inr ⟨_,rfl⟩))),
      Set.singleton_subset_iff.mpr (by simp [marker,e]),
      Set.singleton_subset_iff.mpr (by simp [marker]),?_⟩
    intro D hd hi hj
    rcases data _ hd (Set.singleton_subset_iff.mp hi) (Set.singleton_subset_iff.mp hj) with
      rfl | ⟨_,rfl⟩
    · exact Set.subset_univ _
    · exact le_rfl
  · next e =>
    refine ⟨Or.inl rfl, Set.subset_univ _,Set.subset_univ _,?_⟩
    intro D hd hi hj
    rcases data _ hd (Set.singleton_subset_iff.mp hi) (Set.singleton_subset_iff.mp hj) with
      rfl | ⟨h,_⟩
    · exact le_rfl
    · exact (e h).elim

end RestrictedLCAProof
