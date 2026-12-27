module

public import NearAnchor.Defs

@[expose] public section
namespace NearAnchor
open Finset

namespace Tree

theorem leaves_nonempty (t : Tree) : t.leaves.Nonempty := by
  induction t with
  | leaf x => simp [leaves]
  | fork l r ih _ => exact ih.mono (subset_union_left ..)

theorem clusters_subset (t : Tree) {C : Finset ℕ} (h : C ∈ t.clusters) :
    C ⊆ t.leaves := by
  induction t with
  | leaf x =>
    simp only [clusters,mem_singleton] at h
    subst C
    exact subset_rfl
  | fork l r il ir =>
    simp only [clusters,mem_insert,mem_union] at h
    rcases h with rfl | h | h
    · exact subset_rfl
    · exact (il h).trans subset_union_left
    · exact (ir h).trans subset_union_right

theorem clusters_laminar (t : Tree) (ht : t.Legal) : Laminar t.clusters := by
  induction t with
  | leaf x =>
    intro A ha B hb
    simp only [clusters,mem_singleton] at ha hb
    subst A; subst B
    exact Or.inl subset_rfl
  | fork l r il ir =>
    intro A ha B hb
    simp only [clusters,mem_insert,mem_union] at ha hb
    rcases ha with rfl | ha | ha
    · exact Or.inr (Or.inl (clusters_subset (.fork l r) (by simpa [clusters] using hb)))
    · rcases hb with rfl | hb | hb
      · exact Or.inl ((clusters_subset l ha).trans subset_union_left)
      · exact il ht.1 A ha B hb
      · exact Or.inr (Or.inr (ht.2.2.mono (clusters_subset l ha) (clusters_subset r hb)))
    · rcases hb with rfl | hb | hb
      · exact Or.inl ((clusters_subset r ha).trans subset_union_right)
      · exact Or.inr (Or.inr (ht.2.2.symm.mono (clusters_subset r ha) (clusters_subset l hb)))
      · exact ir ht.2.1 A ha B hb

end Tree

/-- The same paired taxa in two rooted triples may use different clusters.
Laminarity lets us select the smaller cluster, which excludes both outgroups. -/
theorem pairCut_iff_two_triples (H : Finset (Finset ℕ)) (lam : Laminar H)
    (a b c d : ℕ) :
    PairCut H a b c d ↔ Trip H ⟨a,b,c⟩ ∧ Trip H ⟨a,b,d⟩ := by
  constructor
  · rintro ⟨C,hC,ha,hb,hc,hd⟩
    exact ⟨⟨C,hC,ha,hb,hc⟩,⟨C,hC,ha,hb,hd⟩⟩
  · rintro ⟨⟨C,hC,ha,hb,hc⟩,⟨D,hD,ha',hb',hd⟩⟩
    rcases lam C hC D hD with sub | sub | dj
    · exact ⟨C,hC,ha,hb,hc,fun h => hd (sub h)⟩
    · exact ⟨D,hD,ha',hb',fun h => hc (sub h),hd⟩
    · exact (disjoint_left.mp dj ha ha').elim

/-- The two-case rooted reduction is valid on actual legal binary trees. -/
theorem quartet_iff_two_branches (t : Tree) (ht : t.Legal) (q : Quartet) :
    t.displaysQuartet q ↔
      (t.displaysTriple ⟨q.a,q.b,q.c⟩ ∧ t.displaysTriple ⟨q.a,q.b,q.d⟩) ∨
      (t.displaysTriple ⟨q.c,q.d,q.a⟩ ∧ t.displaysTriple ⟨q.c,q.d,q.b⟩) := by
  exact or_congr (pairCut_iff_two_triples t.clusters (t.clusters_laminar ht) ..)
    (pairCut_iff_two_triples t.clusters (t.clusters_laminar ht) ..)

/-- Reattaching the distinguished anchor above the root converts ab|c
exactly into ab|c-anchor. The statement is about literal descendant clusters. -/
theorem anchor_reduction (t : Tree) (anchor a b c : ℕ)
    (fresh : anchor ∉ t.leaves) (ha : a ∈ t.leaves) (hc : c ∈ t.leaves) :
    (Tree.fork (.leaf anchor) t).displaysQuartet ⟨a,b,c,anchor⟩ ↔
      t.displaysTriple ⟨a,b,c⟩ := by
  constructor
  · rintro (⟨C,hC,hA,hB,hc',hr⟩ | ⟨C,hC,hC',hR,hna,hnb⟩)
    · simp only [Tree.clusters,Tree.leaves,mem_insert,mem_union,mem_singleton] at hC
      rcases hC with rfl | rfl | hC
      · exact (hr (mem_union_left _ (mem_singleton_self anchor))).elim
      · have eq : a = anchor := mem_singleton.mp hA
        exact (fresh (eq ▸ ha)).elim
      · exact ⟨C,hC,hA,hB,hc'⟩
    · simp only [Tree.clusters,Tree.leaves,mem_insert,mem_union,mem_singleton] at hC
      rcases hC with rfl | rfl | hC
      · exact (hna (mem_union_right _ ha)).elim
      · have eq : c = anchor := mem_singleton.mp hC'
        exact (fresh (eq ▸ hc)).elim
      · exact (fresh (Tree.clusters_subset t hC hR)).elim
  · rintro ⟨C,hC,hA,hB,hc'⟩
    apply Or.inl
    refine ⟨C,?_,hA,hB,hc',?_⟩
    · simp [Tree.clusters,hC]
    · exact fun hr => fresh (Tree.clusters_subset t hC hr)

theorem displays_branch_iff {k : ℕ} (R : Finset Triple) (E : Fin k → Quartet)
    (choice : Fin k → Bool) (t : Tree) :
    (∀ r ∈ Branch R E choice, t.displaysTriple r) ↔
    (∀ r ∈ R, t.displaysTriple r) ∧
    ∀ i, if choice i then
      (t.displaysTriple ⟨(E i).c,(E i).d,(E i).a⟩ ∧
       t.displaysTriple ⟨(E i).c,(E i).d,(E i).b⟩)
    else (t.displaysTriple ⟨(E i).a,(E i).b,(E i).c⟩ ∧
       t.displaysTriple ⟨(E i).a,(E i).b,(E i).d⟩) := by
  classical
  simp only [Branch,mem_union,mem_biUnion,mem_univ,true_and]
  constructor
  · intro h
    refine ⟨fun r hr => h r (Or.inl hr), fun i => ?_⟩
    cases hi : choice i <;> simp only [hi,Bool.false_eq_true,↓reduceIte]
    · exact ⟨h _ (Or.inr ⟨i,by simp [hi]⟩), h _ (Or.inr ⟨i,by simp [hi]⟩)⟩
    · exact ⟨h _ (Or.inr ⟨i,by simp [hi]⟩), h _ (Or.inr ⟨i,by simp [hi]⟩)⟩
  · rintro ⟨hR,hE⟩ r (hr | ⟨i,hi⟩)
    · exact hR r hr
    · have h := hE i
      cases hc : choice i <;> simp [hc] at hi h <;> rcases hi with rfl | rfl <;> tauto

theorem satisfies_iff_branch {k : ℕ} (R : Finset Triple) (E : Fin k → Quartet)
    (t : Tree) (ht : t.Legal) :
    Satisfies R E t ↔ ∃ choice : Fin k → Bool,
      ∀ r ∈ Branch R E choice, t.displaysTriple r := by
  classical
  constructor
  · rintro ⟨hR,hE⟩
    let choice : Fin k → Bool := fun i =>
      decide ¬ (t.displaysTriple ⟨(E i).a,(E i).b,(E i).c⟩ ∧
                 t.displaysTriple ⟨(E i).a,(E i).b,(E i).d⟩)
    refine ⟨choice,(displays_branch_iff R E choice t).mpr ⟨hR,fun i => ?_⟩⟩
    have h := (quartet_iff_two_branches t ht (E i)).mp (hE i)
    by_cases left : t.displaysTriple ⟨(E i).a,(E i).b,(E i).c⟩ ∧
      t.displaysTriple ⟨(E i).a,(E i).b,(E i).d⟩
    · simpa [choice,left] using left
    · have chooseRight : choice i = true := by
        simpa only [choice, decide_eq_true_eq] using left
      simpa only [chooseRight, ite_true] using h.resolve_left left
  · rintro ⟨choice,h⟩
    obtain ⟨hR,hE⟩ := (displays_branch_iff R E choice t).mp h
    refine ⟨hR,fun i => (quartet_iff_two_branches t ht (E i)).mpr ?_⟩
    have hi := hE i
    cases hc : choice i <;> simp [hc] at hi
    · exact Or.inl hi
    · exact Or.inr hi

theorem feasible_iff_branch {k : ℕ} (X : Finset ℕ) (R : Finset Triple)
    (E : Fin k → Quartet) :
    MixedFeasible X R E ↔ ∃ choice : Fin k → Bool, RootFeasible X (Branch R E choice) := by
  constructor
  · rintro ⟨t,ht,h⟩
    obtain ⟨choice,hc⟩ := (satisfies_iff_branch R E t ht.1).mp h
    exact ⟨choice,t,ht,hc⟩
  · rintro ⟨choice,t,ht,hc⟩
    exact ⟨t,ht,(satisfies_iff_branch R E t ht.1).mpr ⟨choice,hc⟩⟩

theorem branch_proper {k : ℕ} (X : Finset ℕ) (R : Finset Triple)
    (E : Fin k → Quartet) (choice : Fin k → Bool)
    (hr : ∀ r ∈ R, r.Proper X) (hq : ∀ i, (E i).Proper X) :
    ∀ r ∈ Branch R E choice, r.Proper X := by
  classical
  intro r h
  simp only [Branch,mem_union,mem_biUnion,mem_univ,true_and] at h
  rcases h with h | ⟨i,hi⟩
  · exact hr r h
  · have hp := hq i
    cases hc : choice i <;> simp [hc] at hi <;>
      rcases hi with rfl | rfl <;>
      simp only [Quartet.Proper,Triple.Proper,List.nodup_cons,List.mem_cons,
        List.mem_singleton,List.not_mem_nil,List.nodup_nil,not_or] at hp ⊢ <;> grind

theorem branch_oracle_correct {k : ℕ} (oracle : Finset Triple → Bool)
    (X : Finset ℕ) (correct : CorrectRootOracle oracle X)
    (R : Finset Triple) (E : Fin k → Quartet)
    (hr : ∀ r ∈ R, r.Proper X) (hq : ∀ i, (E i).Proper X) :
    branchOracle oracle R E = true ↔ MixedFeasible X R E := by
  classical
  simp only [branchOracle,decide_eq_true_eq]
  rw [feasible_iff_branch]
  exact exists_congr (fun choice => correct (Branch R E choice)
    (branch_proper X R E choice hr hq))

theorem branch_count (k : ℕ) : Fintype.card (Fin k → Bool) = 2^k := by
  simp

/-- Repeated requests are harmless: a branch adds at most two triples per exception. -/
theorem branch_size {k : ℕ} (R : Finset Triple) (E : Fin k → Quartet)
    (choice : Fin k → Bool) : (Branch R E choice).card ≤ R.card + 2*k := by
  classical
  calc
    (Branch R E choice).card ≤ R.card +
      (Finset.univ.biUnion (fun i => let q := E i
        if choice i then {Triple.mk q.c q.d q.a, Triple.mk q.c q.d q.b}
        else {Triple.mk q.a q.b q.c, Triple.mk q.a q.b q.d})).card := card_union_le ..
    _ ≤ R.card + ∑ i : Fin k, 2 := by
      gcongr
      apply (card_biUnion_le).trans
      apply sum_le_sum
      intro i hi
      cases choice i <;> simp only [Bool.false_eq_true,↓reduceIte]
      all_goals exact (card_insert_le ..).trans (by simp)
    _ = R.card + 2*k := by simp [Nat.mul_comm]

end NearAnchor
