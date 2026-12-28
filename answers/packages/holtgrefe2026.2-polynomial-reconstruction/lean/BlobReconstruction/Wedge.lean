module

public import BlobReconstruction.PathDefs

@[expose] public section

open BlobReconstruction

namespace BlobReconstructionProof

variable {V : Type*} {E : V → V → Prop} {a b c r z : V}
  {A B T Z : Set V} {F G H J : Set (V × V)}

lemma concatenate (p : Leg E a b A F) (q : Leg E b c B G) :
    Leg E a c (A ∪ B) (F ∪ G) := by
  induction q with
  | stop => simpa
  | step _ e ih =>
    rw [Set.union_insert, Set.union_insert]
    exact ih.step e

lemma split_leg (p : Leg E a b A F) (hc : c = a ∨ c ∈ A) :
    ∃ U W K L, Leg E a c U K ∧ Leg E c b W L ∧ A = U ∪ W ∧ F = K ∪ L := by
  induction p with
  | stop =>
    obtain rfl : c = a := hc.resolve_right (by simp)
    exact ⟨_,_,_,_,.stop _,.stop _,by simp,by simp⟩
  | @step v w U K path e ih =>
    by_cases h : c = w
    · subst c
      exact ⟨_,_,_,_,path.step e,.stop _,by simp,by simp⟩
    obtain ⟨_,_,_,_,p,q,rfl,rfl⟩ := ih (hc.imp_right (fun t => (Set.mem_insert_iff.mp t).resolve_left h))
    exact ⟨_,_,_,_,p,q.step e,by rw [Set.union_insert],by rw [Set.union_insert]⟩

lemma last_contact (C : Set V) (p : Leg E r z Z J) (hr : r ∈ C) :
    ∃ c ∈ C, (c = r ∨ c ∈ Z) ∧ ∃ D K, Leg E c z D K ∧ Disjoint C D := by
  induction p with
  | stop => exact ⟨_,hr,.inl rfl,_,_,.stop _,by simp⟩
  | @step v w U K _ e ih =>
    by_cases h : w ∈ C
    · exact ⟨w,h,.inr (Set.mem_insert ..),_,_,.stop _,by simp⟩
    obtain ⟨c,hc,he,D,L,q,hd⟩ := ih
    refine ⟨c,hc,he.imp_right (Set.mem_insert_of_mem _),_,_,q.step e,Set.disjoint_left.mpr ?_⟩
    intro x hx hw
    rcases Set.mem_insert_iff.mp hw with rfl | h'
    · exact h hx
    · exact Set.disjoint_left.mp hd hx h'

lemma leg_order (num : V → ℕ) (inc : ∀ u v, E u v → num u < num v)
    (p : Leg E a b A F) : num a ≤ num b ∧ ∀ x ∈ A, num x ≤ num b := by
  induction p with
  | stop => exact ⟨le_rfl,by simp⟩
  | step _ e ih =>
    refine ⟨ih.1.trans (inc _ _ e).le, fun x hx => ?_⟩
    rcases Set.mem_insert_iff.mp hx with rfl | h
    · exact le_rfl
    · exact (ih.2 x h).trans (inc _ _ e).le

lemma contact_arm (num : V → ℕ) (inc : ∀ u v, E u v → num u < num v)
    (p : Leg E a b A F) (q : Leg E a b B G)
    (sep : ∀ x ∈ A, x ∈ B → x = b)
    (hc : c ∈ A) (hne : c ≠ b) (exitPath : Leg E c z Z J)
    (hd : Disjoint (A ∪ B) Z) : F ∪ G ⊆ wedges E b z := by
  obtain ⟨U,W,K,L,p₁,p₂,rfl,rfl⟩ := split_leg p (.inr hc)
  have lt : num c < num b := by
    have hlt : ∀ {u v : V} {D H}, Leg E u v D H → u ≠ v → num u < num v := by
      intro u v D H path
      cases path with
      | stop => exact fun hn => (hn rfl).elim
      | step prev e => exact fun _ => (leg_order num inc prev).1.trans_lt (inc _ _ e)
    exact hlt p₂ hne
  have ht : Disjoint B (U ∪ Z) := by
    refine Set.disjoint_left.mpr ?_
    rintro x hx (hu | hz)
    · have he := sep x (.inl hu) hx
      subst x
      exact lt.not_ge ((leg_order num inc p₁).2 _ hu)
    · exact Set.disjoint_left.mp hd (.inr hx) hz
  have hw : Disjoint W Z := Set.disjoint_left.mpr fun _ hx =>
    Set.disjoint_left.mp hd (.inl (.inr hx))
  rintro e ((hk | hl) | hg)
  · exact ⟨_,_,_,_,_,q,concatenate p₁ exitPath,ht,.inr (.inl hk)⟩
  · exact ⟨_,_,_,_,_,p₂,exitPath,hw,.inl hl⟩
  · exact ⟨_,_,_,_,_,q,concatenate p₁ exitPath,ht,.inl hg⟩

theorem excellent_paths {V : Type*} (E : V → V → Prop)
    (num : V → ℕ) (inc : ∀ u v, E u v → num u < num v)
    (r a b z : V) (T A B Z : Set V) (H F G J : Set (V × V))
    (trunk : Leg E r a T H) (p : Leg E a b A F) (q : Leg E a b B G)
    (sep : ∀ x ∈ A, x ∈ B → x = b)
    (other : Leg E r z Z J) (away : b ≠ r ∧ b ∉ Z) :
    F ∪ G ⊆ wedges E b z := by
  let C := insert r (T ∪ (A ∪ B))
  obtain ⟨c,hc,hz,D,K,out,hd⟩ := last_contact C other (Set.mem_insert ..)
  have hn : c ≠ b := by
    rintro rfl
    exact hz.elim away.1 away.2
  have hd' : Disjoint (T ∪ (A ∪ B)) D := hd.mono_left (Set.subset_insert ..)
  have hd'' : Disjoint (A ∪ B) D := hd'.mono_left Set.subset_union_right
  by_cases ht : c = r ∨ c ∈ T
  · obtain ⟨U,W,L,M,_,tail,rfl,_⟩ := split_leg trunk ht
    rintro e (hf | hg)
    · exact ⟨_,_,_,_,_,concatenate tail p,out,
        hd'.mono_left (Set.union_subset_union Set.subset_union_right Set.subset_union_left),
        .inl (.inr hf)⟩
    · exact ⟨_,_,_,_,_,concatenate tail q,out,
        hd'.mono_left (Set.union_subset_union Set.subset_union_right Set.subset_union_right),
        .inl (.inr hg)⟩
  rcases Set.mem_insert_iff.mp hc with he | he | he | he
  · exact (ht (.inl he)).elim
  · exact (ht (.inr he)).elim
  · exact contact_arm num inc p q sep he hn out hd''
  rw [Set.union_comm]
  exact contact_arm num inc q p (fun x hx hy => sep x hy hx) he hn out
    (by rw [Set.union_comm]; exact hd'')

end BlobReconstructionProof
