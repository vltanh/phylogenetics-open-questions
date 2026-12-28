import MaximumKernel.Trees

set_option autoImplicit false

namespace MaximumKernel
open Finset
open scoped BigOperators

variable {α I : Type*} [DecidableEq α] [Fintype I]

theorem common_anchor (A : Finset α) (D : I → Finset α) (h : loss D < A.card) :
    ∃ a ∈ A, ∀ i, a ∉ D i := by
  classical
  by_contra hn
  have hc : A ⊆ Finset.univ.biUnion D := by
    intro a ha
    have he : ∃ i, a ∈ D i := by
      by_contra he
      apply hn
      exact ⟨a, ha, fun i hi => he ⟨i, hi⟩⟩
    obtain ⟨i, hi⟩ := he
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hi⟩
  have hb : (Finset.univ.biUnion D).card ≤ loss D := by
    simpa [loss] using (Finset.card_biUnion_le (s := Finset.univ) (t := D))
  exact (Nat.not_le_of_lt h) ((Finset.card_le_card hc).trans hb)

theorem projected_loss_le (X : Finset α) (D : I → Finset α) :
    loss (fun i => D i ∩ X) ≤ loss D := by
  apply Finset.sum_le_sum
  intro i hi
  exact Finset.card_le_card Finset.inter_subset_left

theorem pad_feasible {X A : Finset α} {P : I → Family α} {K : Family α}
    (hP : ∀ i, Hierarchy X (P i)) (hK : Hierarchy A K) (hd : Disjoint X A)
    {q : ℕ} (hq : q ≤ A.card) {D : I → Finset α} (hD : RootFeasible X P D) :
    KernelFeasible (X ∪ A) (fun i => join (X ∪ A) (P i) K) q D := by
  rcases hD with ⟨hDX, H, hH, hagree⟩
  have mask (i : I) : (X ∪ A) \ D i = (X \ D i) ∪ A := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_union]
    constructor
    · rintro ⟨hx | ha, hn⟩
      · exact Or.inl ⟨hx, hn⟩
      · exact Or.inr ha
    · rintro (⟨hx, hn⟩ | ha)
      · exact ⟨Or.inl hx, hn⟩
      · exact ⟨Or.inr ha, fun hh => Finset.disjoint_left.mp hd (hDX i hh) ha⟩
  refine ⟨fun i => (hDX i).trans Finset.subset_union_left, ?_,
    join (X ∪ A) H K, hierarchy_join hH hK hd, ?_⟩
  · intro i
    rw [mask i]
    exact hq.trans (Finset.card_le_card Finset.subset_union_right)
  · intro i
    rw [mask i]
    apply cutTrace_of_trace
    · exact Finset.union_subset_union Finset.sdiff_subset (Finset.Subset.refl _)
    · exact join_trace_congr hH (hP i) hK hd Finset.sdiff_subset (hagree i)

/-- Decode a padded solution below the anchor budget using a genuinely retained leaf. -/
theorem decode_feasible {X A : Finset α} {P : I → Family α} {K : Family α}
    (hP : ∀ i, Hierarchy X (P i)) (hK : Hierarchy A K) (hd : Disjoint X A)
    {q : ℕ} {D : I → Finset α}
    (hD : KernelFeasible (X ∪ A) (fun i => join (X ∪ A) (P i) K) q D)
    (hb : loss D < A.card) :
    RootFeasible X P (fun i => D i ∩ X) ∧ loss (fun i => D i ∩ X) ≤ loss D := by
  obtain ⟨a, ha, hai⟩ := common_anchor A D hb
  rcases hD with ⟨hDU, hq, H, hH, hagree⟩
  have hanX : a ∉ X := fun hx => Finset.disjoint_left.mp hd hx ha
  have haU : a ∈ X ∪ A := Finset.mem_union_right _ ha
  refine ⟨⟨fun i => Finset.inter_subset_right, rootOn (X ∪ A) H a X,
    hierarchy_rootOn hH Finset.subset_union_left haU hanX, ?_⟩,
    projected_loss_le X D⟩
  intro i
  let V := X \ (D i ∩ X)
  have hvX : V ⊆ X := Finset.sdiff_subset
  have hvS : V ⊆ (X ∪ A) \ D i := by
    intro x hx
    rcases Finset.mem_sdiff.mp hx with ⟨hxX, hxD⟩
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ hxX,
      fun hx => hxD (Finset.mem_inter.mpr ⟨hx, hxX⟩)⟩
  have haS : a ∈ (X ∪ A) \ D i := Finset.mem_sdiff.mpr ⟨haU, hai i⟩
  change trace (rootOn (X ∪ A) H a X) V = trace (P i) V
  rw [trace_rootOn _ _ _ _ hvX]
  rw [rootOn_of_cutTrace haS hvS (hagree i)]
  exact rootOn_join (hP i) hK hd hvX ha

theorem budget_equivalence {X A : Finset α} {P : I → Family α} {K : Family α}
    (hP : ∀ i, Hierarchy X (P i)) (hK : Hierarchy A K) (hd : Disjoint X A)
    {q b : ℕ} (hq : q ≤ A.card) (hb : b < A.card) :
    KernelBudget (X ∪ A) (fun i => join (X ∪ A) (P i) K) q b ↔ RootBudget X P b := by
  constructor
  · rintro ⟨D, hD, hDb⟩
    obtain ⟨hroot, hcost⟩ := decode_feasible hP hK hd hD (hDb.trans_lt hb)
    exact ⟨fun i => D i ∩ X, hroot, hcost.trans hDb⟩
  · rintro ⟨D, hD, hDb⟩
    exact ⟨D, pad_feasible hP hK hd hq hD, hDb⟩

theorem optimum_preserved {X A : Finset α} {P : I → Family α} {K : Family α}
    (hP : ∀ i, Hierarchy X (P i)) (hK : Hierarchy A K) (hd : Disjoint X A)
    {q m : ℕ} (hq : q ≤ A.card) (hm : m < A.card) (ho : RootOptimum X P m) :
    KernelOptimum (X ∪ A) (fun i => join (X ∪ A) (P i) K) q m := by
  refine ⟨(budget_equivalence hP hK hd hq hm).mpr ho.1, ?_⟩
  intro b hb
  by_cases hba : b < A.card
  · exact ho.2 b ((budget_equivalence hP hK hd hq hba).mp hb)
  · omega

theorem optimal_projection_exact {X A : Finset α} {P : I → Family α} {K : Family α}
    (hP : ∀ i, Hierarchy X (P i)) (hK : Hierarchy A K) (hd : Disjoint X A)
    {q m : ℕ} (hm : m < A.card) (ho : RootOptimum X P m) {D : I → Finset α}
    (hD : KernelFeasible (X ∪ A) (fun i => join (X ∪ A) (P i) K) q D)
    (hcost : loss D = m) :
    RootFeasible X P (fun i => D i ∩ X) ∧ loss (fun i => D i ∩ X) = m := by
  have hbelow : loss D < A.card := by simpa only [hcost] using hm
  obtain ⟨hf, hl⟩ := decode_feasible hP hK hd hD hbelow
  refine ⟨hf, Nat.le_antisymm (hcost ▸ hl) ?_⟩
  exact ho.2 _ ⟨_, hf, le_rfl⟩

theorem retained_plus_loss {U : Finset α} {D : I → Finset α}
    (hD : ∀ i, D i ⊆ U) :
    (∑ i, (U \ D i).card) + loss D = Fintype.card I * U.card := by
  unfold loss
  rw [← Finset.sum_add_distrib]
  have hi (i : I) : (U \ D i).card + (D i).card = U.card :=
    Finset.card_sdiff_add_card_eq_card (hD i)
  simp only [hi]
  simp

theorem trace_empty {H : Family α} (he : (∅ : Finset α) ∈ H) :
    trace H ∅ = ({∅} : Set (Finset α)) := by
  ext C
  constructor
  · rintro ⟨B, hB, hBC⟩
    have hc : C = ∅ := by simpa using hBC.symm
    exact hc
  · intro hc
    change C = ∅ at hc
    subst C
    exact ⟨∅, he, by simp⟩

theorem universal_root_bound [Nonempty I] {X : Finset α} {P : I → Family α}
    (hP : ∀ i, Hierarchy X (P i)) : RootBudget X P (Fintype.card I * X.card) := by
  classical
  let i₀ : I := Classical.choice inferInstance
  refine ⟨fun _ => X, ⟨fun _ => Finset.Subset.refl _, P i₀, hP i₀, ?_⟩, ?_⟩
  · intro i
    simp only [Finset.sdiff_self, trace_empty (hP i₀).empty_mem, trace_empty (hP i).empty_mem]
  · simp [loss]

theorem singleton_trace_eq {U : Finset α} {H K : Family α}
    (hH : Hierarchy U H) (hK : Hierarchy U K) {a : α} (ha : a ∈ U) :
    trace H {a} = trace K {a} := by
  have one {H K : Family α} (hh : Hierarchy U H) (hk : Hierarchy U K) :
      trace H {a} ⊆ trace K {a} := by
    rintro C ⟨B, hB, hBC⟩
    by_cases hab : a ∈ B
    · have hi : B ∩ {a} = {a} := by ext x; simp; aesop
      exact hBC ▸ (hi.symm ▸ (show ({a} : Finset α) ∈ trace K {a} from
        ⟨{a}, hk.singleton_mem a ha, by simp⟩))
    · have hi : B ∩ {a} = ∅ := by ext x; simp; aesop
      exact hBC ▸ (hi.symm ▸ (show (∅ : Finset α) ∈ trace K {a} from
        ⟨∅, hk.empty_mem, by simp⟩))
  exact Set.Subset.antisymm (one hH hK) (one hK hH)

/-- Literal reduction to rooted instances when the deletion budget leaves a
common outgroup and makes the retention floor automatic. -/
theorem common_root_budget [Nonempty I] {U : Finset α} {P : I → Family α}
    (hP : ∀ i, Hierarchy U (P i)) {q b : ℕ}
    (hb : b < U.card) (hq : q + b ≤ U.card) :
    KernelBudget U P q b ↔
      ∃ a ∈ U, RootBudget (U \ {a}) (rootedAtProfile U P a) b := by
  classical
  constructor
  · rintro ⟨D, ⟨hDU, hfloor, H, hH, hagree⟩, hDb⟩
    obtain ⟨a, ha, hai⟩ := common_anchor U D (hDb.trans_lt hb)
    have hDX (i : I) : D i ⊆ U \ {a} := by
      intro x hx
      exact Finset.mem_sdiff.mpr ⟨hDU i hx, by
        intro he
        exact hai i ((Finset.mem_singleton.mp he) ▸ hx)⟩
    refine ⟨a, ha, D, ⟨hDX, rootOn U H a (U \ {a}),
      hierarchy_rootOn hH Finset.sdiff_subset ha (by simp), ?_⟩, hDb⟩
    intro i
    have has : a ∈ U \ D i := Finset.mem_sdiff.mpr ⟨ha, hai i⟩
    have he := (cutTrace_eq_iff_trace_rootOn hH (hP i)
      Finset.sdiff_subset has).mp (hagree i)
    have hm : (U \ {a}) \ D i = (U \ D i) \ {a} := by
      ext x
      simp only [Finset.mem_sdiff]
      tauto
    simpa only [rootedAtProfile, hm] using he
  · rintro ⟨a, ha, D, ⟨hDX, H, hH, hagree⟩, hDb⟩
    let X := U \ {a}
    let i₀ : I := Classical.choice inferInstance
    let K := trace (P i₀) {a}
    have hsingle : ({a} : Finset α) ⊆ U := Finset.singleton_subset_iff.mpr ha
    have hK : Hierarchy ({a} : Finset α) K := hierarchy_trace (hP i₀) hsingle
    have hU : X ∪ {a} = U := Finset.sdiff_union_of_subset hsingle
    have hd : Disjoint X ({a} : Finset α) := by
      apply Finset.disjoint_left.mpr
      intro x hx hxa
      exact (Finset.mem_sdiff.mp hx).2 hxa
    have hRoot (i : I) : Hierarchy X (rootedAtProfile U P a i) :=
      hierarchy_rootOn (hP i) Finset.sdiff_subset ha (by simp)
    have hpad := pad_feasible hRoot hK hd (q := 0) (Nat.zero_le _)
      (show RootFeasible X (rootedAtProfile U P a) D from ⟨hDX, H, hH, hagree⟩)
    rw [hU] at hpad
    rcases hpad with ⟨hDU, _, J, hJ, hJagree⟩
    have has (i : I) : a ∈ U \ D i := by
      refine Finset.mem_sdiff.mpr ⟨ha, ?_⟩
      intro hai
      exact (Finset.mem_sdiff.mp (hDX i hai)).2 (by simp)
    refine ⟨D, ⟨hDU, ?_, J, hJ, ?_⟩, hDb⟩
    · intro i
      have hle : (D i).card ≤ loss D := by
        unfold loss
        exact Finset.single_le_sum (f := fun j => (D j).card)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      have hc := Finset.card_sdiff_add_card_eq_card (hDU i)
      omega
    · intro i
      refine (hJagree i).trans ?_
      have hk : K = trace (P i) {a} := singleton_trace_eq (hP i₀) (hP i) ha
      rw [hk]
      exact outgroup_roundtrip (hP i) Finset.sdiff_subset (has i)

end MaximumKernel
