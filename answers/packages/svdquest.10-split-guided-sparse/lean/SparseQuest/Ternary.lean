module
public import SparseQuest.Posterior
import SparseQuest.Active

@[expose] public noncomputable section
namespace SparseQuest

private lemma equal_outside {α : Type*} [DecidableEq α] {V : Finset α} {r : α}
    (inV : r ∈ V) (enough : 4 ≤ V.card) (S R T : Finset (Split α))
    (sTree : BinarySystem V r S) (rTree : BinarySystem V r R)
    (tTree : BinarySystem V r T) (eq : S \ T = R \ T) : S = R := by
  have inside (A : Split α) (ha : A ∈ S ∪ R) (out : A ∉ T) : A ∈ S ∧ A ∈ R := by
    rcases Finset.mem_union.mp ha with hs | hr
    · exact ⟨hs, (Finset.mem_sdiff.mp (eq ▸ Finset.mem_sdiff.mpr ⟨hs, out⟩ : A ∈ R \ T)).1⟩
    · exact ⟨(Finset.mem_sdiff.mp
        (eq.symm ▸ Finset.mem_sdiff.mpr ⟨hr, out⟩ : A ∈ S \ T)).1, hr⟩
  have comp : CompatibleSet (S ∪ R) := by
    intro A ha B hb
    by_cases atree : A ∈ T
    · by_cases btree : B ∈ T
      · exact tTree.2.1 A atree B btree
      obtain ⟨bs, br⟩ := inside B hb btree
      exact (Finset.mem_union.mp ha).elim (fun a => sTree.2.1 A a B bs)
        (fun a => rTree.2.1 A a B br)
    · obtain ⟨as, ar⟩ := inside A ha atree
      exact (Finset.mem_union.mp hb).elim (fun b => sTree.2.1 A as B b)
        (fun b => rTree.2.1 A ar B b)
  have val (A : Split α) (ha : A ∈ S ∪ R) : ValidSplit V r A :=
    (Finset.mem_union.mp ha).elim (sTree.1 A) (rTree.1 A)
  exact (binaryMaximal V r S _ inV enough sTree Finset.subset_union_left comp val).symm.trans
    (binaryMaximal V r R _ inV enough rTree Finset.subset_union_right comp val)

theorem feasibleBound {α : Type*} [DecidableEq α] (V : Finset α) (r : α)
    (X : Finset (Split α)) (F : Finset (Finset (Split α)))
    (inV : r ∈ V) (enough : 4 ≤ V.card) (nonempty : F.Nonempty)
    (feasible : ∀ T ∈ F, BinarySystem V r T ∧ T ⊆ X) :
    F.card ≤ 2 ^ (X.card - (V.card - 3)) := by
  obtain ⟨T, ht⟩ := nonempty
  have bound : F.card ≤ (X \ T).powerset.card := by
    apply Finset.card_le_card_of_injOn (fun S => S \ T)
    · intro S hs
      exact Finset.mem_powerset.mpr
        (Finset.sdiff_subset_sdiff (feasible S hs).2 (Finset.Subset.refl _))
    · intro S hs R hr eq
      exact equal_outside inV enough S R T (feasible S hs).1 (feasible R hr).1
        (feasible T ht).1 eq
  rwa [Finset.card_powerset, Finset.card_sdiff_of_subset (feasible T ht).2,
    (feasible T ht).1.2.2] at bound

private lemma common_bound {α : Type*} [DecidableEq α] {V : Finset α} {r : α}
    (inV : r ∈ V) (enough : 4 ≤ V.card) (F : Finset (Finset (Split α)))
    (binary : ∀ T ∈ F, BinarySystem V r T) (T A : Finset (Split α)) (ht : T ∈ F) :
    ∃ K ⊆ T, (T \ K).card ≤ A.card ∧ ∀ S ∈ F, S ⊆ T ∪ A → K ⊆ S := by
  let allowed := F.filter fun S => S ⊆ T ∪ A
  have base : T ∈ allowed := Finset.mem_filter.mpr ⟨ht, Finset.subset_union_left⟩
  have feas (S : Finset (Split α)) (hs : S ∈ allowed) : BinarySystem V r S ∧ S ⊆ T ∪ A :=
    ⟨binary S (Finset.mem_filter.mp hs).1, (Finset.mem_filter.mp hs).2⟩
  let K := (T ∪ A).filter fun B => ∀ S ∈ allowed, B ∈ S
  let U := allowed.biUnion id
  have lower : K.card + U.card ≥ 2 * (V.card - 3) :=
    (activeBound V r (T ∪ A) allowed inV enough ⟨T, base⟩ feas).1
  have bound : U.card ≤ (T ∪ A).card :=
    Finset.card_le_card (Finset.biUnion_subset.mpr fun S hs => (feas S hs).2)
  have sub : K ⊆ T := fun B hb => (Finset.mem_filter.mp hb).2 T base
  refine ⟨K, sub, ?_, fun S hs ok B hb =>
    (Finset.mem_filter.mp hb).2 S (Finset.mem_filter.mpr ⟨hs, ok⟩)⟩
  rw [Finset.card_sdiff_of_subset sub]
  have size := (binary T ht).2.2
  have upper := Finset.card_union_add_card_inter T A
  omega

private lemma fixed_outside {α : Type*} [DecidableEq α] {V : Finset α} {r : α}
    (inV : r ∈ V) (enough : 4 ≤ V.card) (F : Finset (Finset (Split α)))
    (binary : ∀ T ∈ F, BinarySystem V r T) (T A : Finset (Split α)) (ht : T ∈ F)
    (P : Finset (Finset (Finset (Split α)))) (nonempty : ∀ G ∈ P, G.Nonempty)
    (closed : ∀ G ∈ P, ∀ S, S ∈ G ↔ S ∈ F ∧ S ⊆ G.biUnion id) :
    (P.filter fun G => G.biUnion id \ T = A).card ≤ 2 ^ A.card := by
  obtain ⟨K, sub, size, common⟩ := common_bound inV enough F binary T A ht
  let fiber := P.filter fun G => G.biUnion id \ T = A
  have rebuild (G : Finset (Finset (Split α))) (hg : G ∈ fiber) :
      A ∪ ((G.biUnion id ∩ T) \ K ∪ K) = G.biUnion id := by
    obtain ⟨member, eq⟩ := Finset.mem_filter.mp hg
    obtain ⟨S, hs⟩ := nonempty G member
    obtain ⟨feas, incl⟩ := (closed G member S).mp hs
    have allow : S ⊆ T ∪ A := by
      intro B hb
      by_cases h : B ∈ T
      · exact Finset.mem_union_left _ h
      · exact Finset.mem_union_right _ (eq ▸ Finset.mem_sdiff.mpr ⟨incl hb, h⟩)
    have fixed : K ⊆ G.biUnion id ∩ T :=
      Finset.subset_inter ((common S feas allow).trans incl) sub
    rw [Finset.sdiff_union_of_subset fixed, ← eq, Finset.sdiff_union_inter]
  have bound : fiber.card ≤ (T \ K).powerset.card := by
    apply Finset.card_le_card_of_injOn (fun G => (G.biUnion id ∩ T) \ K)
    · intro G _
      exact Finset.mem_powerset.mpr
        (Finset.sdiff_subset_sdiff Finset.inter_subset_right (Finset.Subset.refl _))
    · intro G hg H hh eq
      have same := (rebuild G hg).symm.trans
        ((congrArg (fun C => A ∪ (C ∪ K)) eq).trans (rebuild H hh))
      ext S
      rw [closed G (Finset.mem_filter.mp hg).1 S, closed H (Finset.mem_filter.mp hh).1 S, same]
  rw [Finset.card_powerset] at bound
  exact bound.trans (Nat.pow_le_pow_right (by decide) size)

theorem ternaryBound {α : Type*} [DecidableEq α] (V : Finset α) (r : α)
    (X : Finset (Split α)) (F : Finset (Finset (Split α)))
    (inV : r ∈ V) (enough : 4 ≤ V.card) (nonempty : F.Nonempty)
    (feasible : ∀ T ∈ F, BinarySystem V r T ∧ T ⊆ X) :
    ∃ P : Finset (Finset (Finset (Split α))),
      (∀ G, G ∈ P ↔ G.Nonempty ∧ ∃ qs : List (Query α),
        (∀ o ∈ qs, o.1 ⊆ V ∧ o.1.card = 4) ∧ G = survivors F qs) ∧
      P.card ≤ 3 ^ (X.card - (V.card - 3)) := by
  obtain ⟨P, description, _⟩ := posteriorBound V r X F inV enough nonempty feasible
  refine ⟨P, description, ?_⟩
  obtain ⟨T, ht⟩ := nonempty
  have binary (S : Finset (Split α)) (hs : S ∈ F) := (feasible S hs).1
  have closed (G : Finset (Finset (Split α))) (hg : G ∈ P) (S : Finset (Split α)) :
      S ∈ G ↔ S ∈ F ∧ S ⊆ G.biUnion id := by
    obtain ⟨qs, valid, rfl⟩ := ((description G).mp hg).2
    exact posteriorMembership V r F inV binary qs valid S
  have maps : Set.MapsTo (fun G : Finset (Finset (Split α)) => G.biUnion id \ T)
      ↑P ↑(X \ T).powerset := by
    intro G hg
    apply Finset.mem_powerset.mpr
    apply Finset.sdiff_subset_sdiff _ (Finset.Subset.refl _)
    exact Finset.biUnion_subset.mpr fun S hs => (feasible S ((closed G hg S).mp hs).1).2
  rw [Finset.card_eq_sum_card_fiberwise maps]
  calc
    _ ≤ ∑ A ∈ (X \ T).powerset, 2 ^ A.card := by
      apply Finset.sum_le_sum
      intro A _
      exact fixed_outside inV enough F binary T A ht P
        (fun G hg => ((description G).mp hg).1) closed
    _ = 3 ^ (X.card - (V.card - 3)) := by
      simpa [Finset.card_sdiff_of_subset (feasible T ht).2, (binary T ht).2.2] using
        (Finset.prod_one_add (f := fun _ => (2 : ℕ)) (X \ T)).symm

end SparseQuest
