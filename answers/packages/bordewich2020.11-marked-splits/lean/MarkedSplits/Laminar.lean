module

public import MarkedSplits.Model

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace MarkedSplits

variable {P Q : Profile} {H J : Coloured} {X Y : Finset ℕ} {G : Graph}
  {A B : Finset Arc} {a b c d u v w : V} {e : Arc}
variable {F F' : Forest} {S T R : Finset V} {x : V}

theorem laminar.projected (h : laminar F) (R : Finset V) : laminar (project F R) := by
  intro S hS T hT
  obtain ⟨U,hU,rfl⟩ := mem_image.mp hS
  obtain ⟨V',hV',rfl⟩ := mem_image.mp hT
  rcases h U hU V' hV' with h'|h'|h'
  · exact .inl (Disjoint.mono inter_subset_left inter_subset_left h')
  · exact .inr (.inl (inter_subset_inter h' (Subset.refl R)))
  · exact .inr (.inr (inter_subset_inter h' (Subset.refl R)))

private theorem doubleton_sub (h : laminar F) (hS : S ∈ F)
    (hT' : T.erase x ∈ F) (hx : x ∈ S) (hn : S ≠ {x}) (hs : S ⊆ T) :
    T ⊆ S := by
  have hST : ¬ Disjoint S (T.erase x) := by
    intro hd
    apply hn
    refine Subset.antisymm ?_ (singleton_subset_iff.mpr hx)
    intro y hy
    by_contra hne
    exact disjoint_left.mp hd hy (mem_erase.mpr ⟨mt mem_singleton.mpr hne, hs hy⟩)
  rcases (h S hS _ hT').resolve_left hST with he|he
  · exact ((mem_erase.mp (he hx)).1 rfl).elim
  intro y hy
  by_cases heq : y = x
  · rwa [heq]
  exact he (mem_erase.mpr ⟨heq,hy⟩)

private theorem collision_bound (h : laminar F) (x : V) :
    (F.filter fun S => x ∈ S ∧ S.erase x ∈ F).card ≤ 2 := by
  let K := F.filter fun S => x ∈ S ∧ S.erase x ∈ F
  have hone : (K.erase {x}).card ≤ 1 := by
    refine card_le_one_iff.mpr ?_
    intro S T hS hT
    obtain ⟨hneS,hS⟩ := mem_erase.mp hS
    obtain ⟨hneT,hT⟩ := mem_erase.mp hT
    obtain ⟨hS,hx,hS'⟩ := mem_filter.mp hS
    obtain ⟨hT,hy,hT'⟩ := mem_filter.mp hT
    rcases h S hS T hT with hd|hs|ht
    · exact (disjoint_left.mp hd hx hy).elim
    · exact Subset.antisymm hs (doubleton_sub h hS hT' hx hneS hs)
    · exact Subset.antisymm (doubleton_sub h hT hS' hy hneT ht) ht
  change K.card ≤ 2
  by_cases hx : {x} ∈ K
  · have := card_erase_add_one hx
    omega
  rw [erase_eq_of_notMem hx] at hone
  omega

private theorem proj_step (h : laminar F) (x : V) (hx : x ∉ R) :
    (project F (insert x R)).card ≤ (project F R).card + 2 := by
  let J := project F (insert x R)
  let K := J.filter fun S => x ∈ S ∧ S.erase x ∈ J
  have hK : K.card ≤ 2 := collision_bound (h.projected _) x
  have hcount : (J \ K).card + K.card = J.card :=
    card_sdiff_add_card_eq_card (filter_subset _ _)
  have sub (S : Finset V) (hS : S ∈ J) : S.erase x ∈ project F R := by
    obtain ⟨U,hU,rfl⟩ := mem_image.mp hS
    refine mem_image.mpr ⟨U,hU,?_⟩
    ext v
    by_cases hv : v = x <;> simp [hv,hx]
  have hinj (S T : Finset V) (hS : S ∈ J \ K) (hT : T ∈ J)
      (he : S.erase x = T.erase x) : S ⊆ T := by
    intro y hy
    by_cases hyx : y = x
    · subst y
      by_contra hnt
      have : S.erase x ∈ J := by rwa [he, erase_eq_of_notMem hnt]
      exact (mem_sdiff.mp hS).2 (mem_filter.mpr ⟨(mem_sdiff.mp hS).1,hy,this⟩)
    have h' : y ∈ S.erase x := mem_erase.mpr ⟨hyx,hy⟩
    rw [he] at h'
    exact (mem_erase.mp h').2
  have hcard : (J \ K).card ≤ (project F R).card :=
    card_le_card_of_injOn (·.erase x) (fun S hS => sub S (mem_sdiff.mp hS).1) fun S hS T hT he =>
      Subset.antisymm (hinj S T hS (mem_sdiff.mp hT).1 he)
        (hinj T S hT (mem_sdiff.mp hS).1 he.symm)
  change J.card ≤ _
  omega

theorem projection_bound (F : Forest) (R : Finset V) (h : laminar F) :
    (project F R).card ≤ 2*R.card + 1 := by
  induction R using Finset.induction_on with
  | empty =>
    have hsub : project F ∅ ⊆ {∅} := by
      intro S hS
      obtain ⟨U,_,rfl⟩ := mem_image.mp hS
      simp
    simpa using card_le_card hsub
  | @insert x R hx ih =>
    have := proj_step h x hx
    rw [card_insert_of_notMem hx]
    omega

@[simp] theorem tip_iff {x : ℕ} : (Sum.inl x : V) ∈ tips X ↔ x ∈ X := by
  simp [tips]

theorem tips_subset (h : X ⊆ Y) : tips X ⊆ tips Y := image_mono _ h

theorem test_shape (hq : good Q) (h : S ∈ tests Q) :
    S ⊆ tips Q.taxa ∧ (S.card ≤ 1 ∨ S = tips Q.taxa ∨ ∃ A ∈ Q.rows 0, tips A = S) := by
  rcases mem_insert.mp h with rfl|h
  · exact ⟨empty_subset _,.inl (by simp)⟩
  rcases mem_insert.mp h with rfl|h
  · exact ⟨Subset.refl _, .inr (.inl rfl)⟩
  rcases mem_union.mp h with h|h
  · obtain ⟨A,hA,rfl⟩ := mem_image.mp h
    exact ⟨tips_subset (((hq.2 0).2.1 A hA).1),.inr (.inr ⟨A,hA,rfl⟩)⟩
  obtain ⟨a,ha,rfl⟩ := mem_image.mp h
  exact ⟨singleton_subset_iff.mpr ha, .inl (by simp)⟩

theorem tests_laminar (hq : good Q) : laminar (tests Q) := by
  intro S hS T hT
  by_cases hd : Disjoint S T
  · exact .inl hd
  obtain ⟨x,hx,hy⟩ := not_disjoint_iff.mp hd
  refine .inr ?_
  obtain ⟨hs,h₁|rfl|⟨A,hA,rfl⟩⟩ := test_shape hq hS
  · exact .inl fun _ hz => (card_le_one_iff.mp h₁ hx hz) ▸ hy
  · exact .inr (test_shape hq hT).1
  obtain ⟨ht,h₂|rfl|⟨B,hB,rfl⟩⟩ := test_shape hq hT
  · exact .inr fun _ hz => (card_le_one_iff.mp h₂ hy hz) ▸ hx
  · exact .inl hs
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
  rcases (hq.2 0).2.2 A hA B hB with hd'|hs|ht
  · exact (disjoint_left.mp hd' ha (tip_iff.mp hy)).elim
  · exact .inl (tips_subset hs)
  · exact .inr (tips_subset ht)

theorem candidates_bound (P Q : Profile) (F : Forest) (hq : good Q) :
    (candidates P Q F).card ≤ 2 ^ (2*(F.card+(Q.taxa \ P.taxa).card)+1) := by
  have hcard : (reps P Q F).card ≤ F.card+(Q.taxa \ P.taxa).card :=
    (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)
  refine card_image_le.trans ?_
  rw [card_powerset]
  apply Nat.pow_le_pow_right (by decide)
  have := projection_bound _ (reps P Q F) (tests_laminar hq)
  omega

end MarkedSplits
