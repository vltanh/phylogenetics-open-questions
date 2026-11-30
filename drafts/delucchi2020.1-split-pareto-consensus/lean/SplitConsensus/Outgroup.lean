import SplitConsensus.Core

set_option autoImplicit false

namespace SplitConsensus

variable {α : Type*} [Fintype α] [DecidableEq α]

@[simp] theorem mem_pullCluster {β : Type*} [Fintype β] [DecidableEq β]
    (e : α ↪ β) (B : Finset β) (a : α) :
    a ∈ pullCluster e B ↔ e a ∈ B := by simp [pullCluster]

@[simp] theorem some_mem_liftCluster (A : Finset α) (a : α) :
    some a ∈ liftCluster A ↔ a ∈ A := by
  simp [liftCluster, someEmbedding, Finset.mem_map]

@[simp] theorem none_not_mem_liftCluster (A : Finset α) :
    (none : Option α) ∉ liftCluster A := by
  simp [liftCluster, someEmbedding, Finset.mem_map]

@[simp] theorem liftCluster_empty : liftCluster (∅ : Finset α) = ∅ := by
  simp [liftCluster]

@[simp] theorem liftCluster_singleton (a : α) :
    liftCluster {a} = {some a} := by simp [liftCluster, someEmbedding]

theorem liftCluster_injective : Function.Injective (liftCluster (α := α)) := by
  intro A B h
  apply Finset.ext
  intro a
  have he := congrArg (fun C : Finset (Option α) => some a ∈ C) h
  simpa only [some_mem_liftCluster] using he.to_iff

@[simp] theorem liftCluster_nonempty (A : Finset α) :
    (liftCluster A).Nonempty ↔ A.Nonempty := by
  constructor
  · rintro ⟨a, ha⟩
    cases a with
    | none => exact False.elim (none_not_mem_liftCluster A ha)
    | some a => exact ⟨a, (some_mem_liftCluster A a).mp ha⟩
  · rintro ⟨a, ha⟩
    exact ⟨some a, (some_mem_liftCluster A a).mpr ha⟩

@[simp] theorem liftCluster_full_compl :
    (liftCluster (Finset.univ : Finset α))ᶜ = {none} := by
  ext a
  cases a <;> simp

theorem liftCluster_not_full (A : Finset α) :
    liftCluster A ≠ Finset.univ := by
  intro h
  exact none_not_mem_liftCluster A (h.symm ▸ Finset.mem_univ none)

theorem liftCluster_not_none (A : Finset α) : liftCluster A ≠ {none} := by
  intro h
  exact none_not_mem_liftCluster A (h.symm ▸ Finset.mem_singleton_self none)

theorem liftCluster_compl_nonempty (A : Finset α) : (liftCluster A)ᶜ.Nonempty :=
  ⟨none, Finset.mem_compl.mpr (none_not_mem_liftCluster A)⟩

@[simp] theorem pullCluster_empty {β : Type*} [Fintype β] [DecidableEq β]
    (e : α ↪ β) : pullCluster e ∅ = ∅ := by ext a; simp

@[simp] theorem pullCluster_full {β : Type*} [Fintype β] [DecidableEq β]
    (e : α ↪ β) : pullCluster e Finset.univ = Finset.univ := by ext a; simp

@[simp] theorem pullCluster_compl {β : Type*} [Fintype β] [DecidableEq β]
    (e : α ↪ β) (B : Finset β) : pullCluster e Bᶜ = (pullCluster e B)ᶜ := by
  ext a
  simp

@[simp] theorem optionEmbedding_none {β : Type*} (e : α ↪ β) :
    optionEmbedding e none = none := rfl

@[simp] theorem optionEmbedding_some {β : Type*} (e : α ↪ β) (a : α) :
    optionEmbedding e (some a) = some (e a) := rfl

@[simp] theorem pullCluster_option_none {β : Type*} [Fintype β] [DecidableEq β]
    (e : α ↪ β) : pullCluster (optionEmbedding e) {none} = {none} := by
  ext a
  cases a <;> simp

@[simp] theorem pullCluster_option_lift {β : Type*} [Fintype β] [DecidableEq β]
    (e : α ↪ β) (B : Finset β) :
    pullCluster (optionEmbedding e) (liftCluster B) = liftCluster (pullCluster e B) := by
  ext a
  cases a <;> simp

@[simp] theorem pullCluster_some_lift (A : Finset α) :
    pullCluster someEmbedding (liftCluster A) = A := by
  ext a
  simp [someEmbedding]

theorem liftCluster_pullCluster_some {B : Finset (Option α)} (h : none ∉ B) :
    liftCluster (pullCluster someEmbedding B) = B := by
  ext a
  cases a <;> simp [someEmbedding, h]

theorem pullCluster_some_option {β : Type*} [Fintype β] [DecidableEq β]
    (e : α ↪ β) (B : Finset (Option β)) :
    pullCluster e (pullCluster someEmbedding B) =
      pullCluster someEmbedding (pullCluster (optionEmbedding e) B) := by
  ext a
  simp [someEmbedding]

theorem pullCluster_nonempty_of_image {β : Type*} [Fintype β] [DecidableEq β]
    (e : α ↪ β) (B : Finset β) (h : (pullCluster e B).Nonempty) : B.Nonempty := by
  obtain ⟨a, ha⟩ := h
  exact ⟨e a, (mem_pullCluster e B a).mp ha⟩

theorem laminar_lift {A B : Finset α} (h : Laminar A B) :
    Laminar (liftCluster A) (liftCluster B) := by
  rcases h with hd | hab | hba
  · left
    apply Finset.disjoint_left.mpr
    intro x hx hy
    cases x with
    | none => exact none_not_mem_liftCluster A hx
    | some a =>
      exact Finset.disjoint_left.mp hd ((some_mem_liftCluster A a).mp hx)
        ((some_mem_liftCluster B a).mp hy)
  · right; left
    intro x hx
    cases x with
    | none => exact False.elim (none_not_mem_liftCluster A hx)
    | some a => simpa using hab ((some_mem_liftCluster A a).mp hx)
  · right; right
    intro x hx
    cases x with
    | none => exact False.elim (none_not_mem_liftCluster B hx)
    | some a => simpa using hba ((some_mem_liftCluster B a).mp hx)

theorem laminar_of_lift {A B : Finset α}
    (h : Laminar (liftCluster A) (liftCluster B)) : Laminar A B := by
  rcases h with hd | hab | hba
  · left
    apply Finset.disjoint_left.mpr
    intro a ha hb
    exact Finset.disjoint_left.mp hd
      ((some_mem_liftCluster A a).mpr ha) ((some_mem_liftCluster B a).mpr hb)
  · right; left
    intro a ha
    exact (some_mem_liftCluster B a).mp (hab ((some_mem_liftCluster A a).mpr ha))
  · right; right
    intro a ha
    exact (some_mem_liftCluster A a).mp (hba ((some_mem_liftCluster B a).mpr ha))

theorem laminar_pull {β : Type*} [Fintype β] [DecidableEq β]
    (e : α ↪ β) {A B : Finset β} (h : Laminar A B) :
    Laminar (pullCluster e A) (pullCluster e B) := by
  rcases h with hd | hab | hba
  · left
    apply Finset.disjoint_left.mpr
    intro a ha hb
    exact Finset.disjoint_left.mp hd ((mem_pullCluster e A a).mp ha)
      ((mem_pullCluster e B a).mp hb)
  · right; left
    intro a ha
    exact (mem_pullCluster e B a).mpr (hab ((mem_pullCluster e A a).mp ha))
  · right; right
    intro a ha
    exact (mem_pullCluster e A a).mpr (hba ((mem_pullCluster e B a).mp ha))

theorem restrictTree_is_tree {β : Type*} [Fintype β] [DecidableEq β]
    [Nonempty α] (e : α ↪ β) {H : Family β} (hH : IsTree H) :
    IsTree (restrictTree e H) := by
  constructor
  · intro h
    exact Finset.not_nonempty_empty h.1
  · exact ⟨Finset.univ_nonempty, Finset.univ, hH.full_present, pullCluster_full e⟩
  · intro a
    refine ⟨Finset.singleton_nonempty a, {e a}, hH.singleton_present (e a), ?_⟩
    ext b
    simp [e.injective.eq_iff]
  · rintro A ⟨_, C, hC, rfl⟩ B ⟨_, D, hD, rfl⟩
    exact laminar_pull e (hH.laminar C hC D hD)

theorem addOutgroup_is_tree {H : Family α} (hH : IsTree H) : IsTree (addOutgroup H) := by
  constructor
  · intro h
    rcases h with h | h | ⟨A, hA, h⟩
    · have hn : (none : Option α) ∈ (∅ : Finset (Option α)) :=
        h.symm ▸ Finset.mem_univ none
      simpa using hn
    · have hn : (none : Option α) ∈ (∅ : Finset (Option α)) :=
        h.symm ▸ Finset.mem_singleton_self none
      simpa using hn
    · have hz : A = ∅ := liftCluster_injective (h.symm.trans liftCluster_empty.symm)
      exact hH.empty_absent (hz ▸ hA)
  · exact Or.inl rfl
  · intro x
    cases x with
    | none => exact Or.inr (Or.inl rfl)
    | some a => exact Or.inr (Or.inr ⟨{a}, hH.singleton_present a,
        (liftCluster_singleton a).symm⟩)
  · intro A hA B hB
    rcases hA with rfl | rfl | ⟨C, hC, rfl⟩
    · exact Or.inr (Or.inr (Finset.subset_univ B))
    · rcases hB with rfl | rfl | ⟨D, hD, rfl⟩
      · exact Or.inr (Or.inl (Finset.subset_univ _))
      · exact Or.inr (Or.inl (fun _ h => h))
      · left
        simpa using none_not_mem_liftCluster D
    · rcases hB with rfl | rfl | ⟨D, hD, rfl⟩
      · exact Or.inr (Or.inl (Finset.subset_univ _))
      · left
        simpa using none_not_mem_liftCluster C
      · exact laminar_lift (hH.laminar C hC D hD)

theorem rootAtOutgroup_is_tree [Nonempty α] {H : Family (Option α)}
    (hH : IsTree H) : IsTree (rootAtOutgroup H) := by
  constructor
  · intro h
    exact Finset.not_nonempty_empty h.1
  · refine ⟨Finset.univ_nonempty, Or.inr ?_⟩
    simpa using hH.singleton_present none
  · intro a
    refine ⟨Finset.singleton_nonempty a, Or.inl ?_⟩
    simpa using hH.singleton_present (some a)
  · intro A hA B hB
    rcases tree_splits_compatible hH hA.2 hB.2 with hl | hu
    · exact laminar_of_lift hl
    · have hn : (none : Option α) ∈ liftCluster A ∪ liftCluster B :=
        hu.symm ▸ Finset.mem_univ none
      exact False.elim (by simpa using hn)

theorem rootAtOutgroup_addOutgroup {H : Family α} (hH : IsTree H) :
    rootAtOutgroup (addOutgroup H) = H := by
  apply Set.ext
  intro A
  constructor
  · rintro ⟨hA, hcut⟩
    rcases hcut with h | h
    · rcases h with h | h | ⟨B, hB, he⟩
      · exact False.elim (liftCluster_not_full A h)
      · exact False.elim (liftCluster_not_none A h)
      · exact (liftCluster_injective he).symm ▸ hB
    · rcases h with h | h | ⟨B, hB, he⟩
      · obtain ⟨a, ha⟩ := hA
        have hm : some a ∈ (liftCluster A)ᶜ := h.symm ▸ Finset.mem_univ (some a)
        exact False.elim ((Finset.mem_compl.mp hm) ((some_mem_liftCluster A a).mpr ha))
      · have hall : A = Finset.univ := by
          apply Finset.eq_univ_of_forall
          intro a
          by_contra ha
          have hm : some a ∈ (liftCluster A)ᶜ := by simpa using ha
          rw [h] at hm
          simpa using hm
        exact hall.symm ▸ hH.full_present
      · have hn : (none : Option α) ∈ liftCluster B :=
          he ▸ Finset.mem_compl.mpr (none_not_mem_liftCluster A)
        exact False.elim (none_not_mem_liftCluster B hn)
  · intro hA
    have hn : A.Nonempty := Finset.nonempty_iff_ne_empty.mpr (by
      intro he; exact hH.empty_absent (he ▸ hA))
    exact ⟨hn, Or.inl (Or.inr (Or.inr ⟨A, hA, rfl⟩))⟩

/-- Adding the distinguished leaf commutes with every literal restriction retaining it. -/
theorem addOutgroup_restrict {β : Type*} [Fintype β] [DecidableEq β]
    (e : α ↪ β) (H : Family β) :
    restrictTree (optionEmbedding e) (addOutgroup H) =
      addOutgroup (restrictTree e H) := by
  apply Set.ext
  intro A
  constructor
  · rintro ⟨hA, B, hB, hBA⟩
    rcases hB with rfl | rfl | ⟨C, hC, rfl⟩
    · exact Or.inl (by simpa using hBA.symm)
    · exact Or.inr (Or.inl (by simpa using hBA.symm))
    · have he : A = liftCluster (pullCluster e C) := by simpa using hBA.symm
      refine Or.inr (Or.inr ⟨pullCluster e C, ?_, he⟩)
      refine ⟨?_, C, hC, rfl⟩
      exact (liftCluster_nonempty _).mp (he ▸ hA)
  · intro h
    rcases h with rfl | rfl | ⟨B, ⟨hB, C, hC, he⟩, rfl⟩
    · exact ⟨Finset.univ_nonempty, Finset.univ, Or.inl rfl, pullCluster_full _⟩
    · exact ⟨Finset.singleton_nonempty none, {none}, Or.inr (Or.inl rfl),
        pullCluster_option_none e⟩
    · refine ⟨(liftCluster_nonempty B).mpr hB, liftCluster C,
        Or.inr (Or.inr ⟨C, hC, rfl⟩), ?_⟩
      rw [pullCluster_option_lift, he]

/-- An oriented split in a restriction lifts to an oriented split in the original tree. -/
theorem rootAtOutgroup_restrict {β : Type*} [Fintype β] [DecidableEq β]
    (e : α ↪ β) (H : Family (Option β)) :
    restrictTree e (rootAtOutgroup H) =
      rootAtOutgroup (restrictTree (optionEmbedding e) H) := by
  apply Set.ext
  intro A
  constructor
  · rintro ⟨hA, B, ⟨_, hB⟩, he⟩
    refine ⟨hA, ?_⟩
    rcases hB with hB | hB
    · left
      refine ⟨(liftCluster_nonempty A).mpr hA, liftCluster B, hB, ?_⟩
      rw [pullCluster_option_lift, he]
    · right
      refine ⟨liftCluster_compl_nonempty A, (liftCluster B)ᶜ, hB, ?_⟩
      rw [pullCluster_compl, pullCluster_option_lift, he]
  · rintro ⟨hA, hcut⟩
    rcases hcut with ⟨_, C, hC, he⟩ | ⟨_, C, hC, he⟩
    · have ho : none ∉ C := by
        intro hn
        have hm : (none : Option α) ∈ pullCluster (optionEmbedding e) C := by simpa using hn
        rw [he] at hm
        exact none_not_mem_liftCluster A hm
      let B := pullCluster someEmbedding C
      have hBC : liftCluster B = C := liftCluster_pullCluster_some ho
      have hBA : pullCluster e B = A := by
        rw [pullCluster_some_option, he, pullCluster_some_lift]
      refine ⟨hA, B, ⟨?_, Or.inl ?_⟩, hBA⟩
      · exact pullCluster_nonempty_of_image e B (hBA.symm ▸ hA)
      · simpa [hBC] using hC
    · have ho : none ∈ C := by
        have hm : (none : Option α) ∈ pullCluster (optionEmbedding e) C :=
          he.symm ▸ Finset.mem_compl.mpr (none_not_mem_liftCluster A)
        simpa using hm
      let B := pullCluster someEmbedding Cᶜ
      have hBC : liftCluster B = Cᶜ :=
        liftCluster_pullCluster_some (by simpa using ho)
      have hBA : pullCluster e B = A := by
        rw [pullCluster_some_option, pullCluster_compl, he]
        simp
      refine ⟨hA, B, ⟨?_, Or.inr ?_⟩, hBA⟩
      · exact pullCluster_nonempty_of_image e B (hBA.symm ▸ hA)
      · simpa [hBC] using hC

/-- Ordinary edge splits become exactly the clusters oriented away from the outgroup. -/
theorem rootAtOutgroup_cluster_iff_split (H : Family (Option α)) (A : Finset α) :
    A ∈ rootAtOutgroup H ↔ HasSplit H (liftCluster A) := by
  constructor
  · rintro ⟨hA, hcut⟩
    exact ⟨(liftCluster_nonempty A).mpr hA, liftCluster_compl_nonempty A, hcut⟩
  · rintro ⟨hA, _, hcut⟩
    exact ⟨(liftCluster_nonempty A).mp hA, hcut⟩

/-- Split refinement transports to full rooted refinement after fixing the outgroup. -/
theorem rootAtOutgroup_refines {H K : Family (Option α)}
    (h : ∀ A, HasSplit H A → HasSplit K A) :
    Refines (rootAtOutgroup H) (rootAtOutgroup K) := by
  intro A hA
  exact (rootAtOutgroup_cluster_iff_split K A).mpr
    (h (liftCluster A) ((rootAtOutgroup_cluster_iff_split H A).mp hA))

@[simp] theorem optionEquiv_toEmbedding {β : Type*} (e : α ≃ β) :
    (optionEquiv e).toEmbedding = optionEmbedding e.toEmbedding := rfl

/-- The derived method preserves the complete regularity axioms. -/
theorem outgroupMethod_regular {k : ℕ} (F : ProfileMethod k) (hF : IsRegularMethod F) :
    IsRegularMethod (outgroupMethod F) := by
  constructor
  · intro α _ _ _ P hP
    exact rootAtOutgroup_is_tree (hF.tree _ (fun i => addOutgroup_is_tree (hP i)))
  · intro α _ _ _ H hH
    change rootAtOutgroup (F (Option α) (fun _ => addOutgroup H)) = H
    rw [hF.unanimous _ (addOutgroup_is_tree hH), rootAtOutgroup_addOutgroup hH]
  · intro α _ _ _ P hP s
    change rootAtOutgroup (F (Option α) (fun i => addOutgroup (P (s i)))) = _
    exact congrArg rootAtOutgroup (hF.anonymous (fun i => addOutgroup (P i))
      (fun i => addOutgroup_is_tree (hP i)) s)
  · intro α β _ _ _ _ _ _ e P hP
    change rootAtOutgroup
      (F (Option α) (fun i => addOutgroup (restrictTree e.toEmbedding (P i)))) =
        restrictTree e.toEmbedding
          (rootAtOutgroup (F (Option β) (fun i => addOutgroup (P i))))
    simp_rw [← addOutgroup_restrict]
    have hn := hF.neutral (optionEquiv e) (fun i => addOutgroup (P i))
      (fun i => addOutgroup_is_tree (hP i))
    rw [optionEquiv_toEmbedding] at hn
    rw [hn, rootAtOutgroup_restrict]

/-- The stability implication is unconditional: it uses genuine restriction and split maps. -/
theorem outgroupMethod_extension {k : ℕ} (F : ProfileMethod k)
    (hF : SplitExtensionStable F) : RootExtensionStable (outgroupMethod F) := by
  intro α β _ _ _ _ _ _ e P hP A hA
  change A ∈ rootAtOutgroup
    (F (Option α) (fun i => addOutgroup (restrictTree e (P i)))) at hA
  simp_rw [← addOutgroup_restrict] at hA
  have hs := (rootAtOutgroup_cluster_iff_split _ A).mp hA
  have ht := hF (optionEmbedding e) (fun i => addOutgroup (P i))
    (fun i => addOutgroup_is_tree (hP i)) (liftCluster A) hs
  have hr := (rootAtOutgroup_cluster_iff_split _ A).mpr ht
  rw [← rootAtOutgroup_restrict] at hr
  exact hr

/-- Transfer of an independently established ROOTED obstruction. DHP Theorem 2.4 supplies
the premise externally for positive even k. No axiom asserting a split obstruction is added. -/
theorem extension_obstruction_transfer {k : ℕ}
    (hroot : ¬ ∃ F : ProfileMethod k, IsRegularMethod F ∧ RootExtensionStable F) :
    ¬ ∃ F : ProfileMethod k, IsRegularMethod F ∧ SplitExtensionStable F := by
  rintro ⟨F, hreg, hstable⟩
  exact hroot ⟨outgroupMethod F, outgroupMethod_regular F hreg,
    outgroupMethod_extension F hstable⟩

end SplitConsensus
