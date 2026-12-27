module

public import TemporalRefinement.Defs
import all TemporalRefinement.Defs

public noncomputable section
namespace TemporalRefinement

open scoped BigOperators

private theorem polytomy_has_two {X : Finset ℕ} {t : Row} {C : Finset ℕ}
    (hc : C ∈ polytomies X t) : 2 ≤ C.card := by
  classical
  have hdegree : 3 ≤ (children X t C).card := (Finset.mem_filter.mp hc).2
  by_contra! hC
  have hsub : children X t C ⊆ {∅} := by
    intro D hD
    have h := Finset.card_lt_card (Finset.mem_filter.mp hD).2.1
    have hz : D.card=0 := by omega
    exact Finset.mem_singleton.mpr (Finset.card_eq_zero.mp hz)
  have hb := Finset.card_le_card hsub
  simp only [Finset.card_singleton] at hb
  omega

/-- A minimum nonsingleton subcluster is a bottom vertex. -/
theorem bottom_below {X : Finset ℕ} {t : Row} {C : Finset ℕ}
    (hX : X.Nonempty) (ht : ∀ D ∈ t, 2 ≤ D.card)
    (hc : C ∈ hierarchy X t) (hsize : 2 ≤ C.card) :
    ∃ B ∈ bottoms X t, B ⊆ C := by
  classical
  let candidates := (hierarchy X t).filter (fun B => B ⊆ C ∧ 2 ≤ B.card)
  have hne : candidates.Nonempty := ⟨C, Finset.mem_filter.mpr ⟨hc, Finset.Subset.rfl, hsize⟩⟩
  obtain ⟨B, hB, hmin⟩ := Finset.exists_min_image candidates Finset.card hne
  have hb := Finset.mem_filter.mp hB
  refine ⟨B, Finset.mem_filter.mpr ⟨hb.1, hb.2.2, ?_⟩, hb.2.1⟩
  intro D hD
  have hd := Finset.mem_filter.mp hD
  have hpos : 0 < D.card := by
    have h := Finset.mem_insert.mp hd.1
    rcases h with h | h
    · subst D
      exact Finset.card_pos.mpr hX
    · rcases Finset.mem_union.mp h with h | h
      · exact lt_of_lt_of_le (by decide) (ht D h)
      · obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp h
        simp
  have hlt := Finset.card_lt_card hd.2.1
  by_contra h
  have hD2 : 2 ≤ D.card := by omega
  have hDx : D ∈ candidates :=
    Finset.mem_filter.mpr ⟨hd.1, hd.2.1.subset.trans hb.2.1, hD2⟩
  exact (not_le_of_gt hlt) (hmin D hDx)

theorem polytomy_cap {X : Finset ℕ} {t : Row} (hp : good ⟨X,{t}⟩) :
    (polytomies X t).card ≤ (bottoms X t).card * depth X t := by
  classical
  have hp' := hp.2.2 t (Finset.mem_singleton_self t)
  have hsize : ∀ D ∈ t, 2 ≤ D.card := fun D hD => (hp'.1 D hD).2.1
  have hin : ∀ B ∈ hierarchy X t, B ⊆ X := by
    intro B hB
    rcases Finset.mem_insert.mp hB with rfl | hB
    · exact Finset.Subset.rfl
    · rcases Finset.mem_union.mp hB with hB | hB
      · exact (hp'.1 B hB).1
      · obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hB
        exact Finset.singleton_subset_iff.mpr hx
  let above := fun B : Finset ℕ => (polytomies X t).filter (B ⊆ ·)
  have hcover : polytomies X t ⊆ (bottoms X t).biUnion above := by
    intro C hc
    obtain ⟨B, hB, hsub⟩ := bottom_below hp.1 hsize (Finset.mem_filter.mp hc).1 (polytomy_has_two hc)
    exact Finset.mem_biUnion.mpr ⟨B,hB,Finset.mem_filter.mpr ⟨hc,hsub⟩⟩
  have hcap (B : Finset ℕ) (hB : B ∈ bottoms X t) : (above B).card ≤ depth X t := by
    have hb := Finset.mem_filter.mp hB
    obtain ⟨x,hx⟩ := Finset.card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) hb.2.1)
    apply le_trans (Finset.card_le_card (t := (polytomies X t).filter (fun C => x ∈ C)) ?_)
      (Finset.le_sup (f := fun y => ((polytomies X t).filter (fun C => y ∈ C)).card) (hin B hb.1 hx))
    intro C hC
    have hc := Finset.mem_filter.mp hC
    exact Finset.mem_filter.mpr ⟨hc.1,hc.2 hx⟩
  exact (Finset.card_le_card hcover).trans (Finset.card_biUnion_le_card_mul _ _ _ hcap)

theorem depth_bound_from_bottom_cap {X : Finset ℕ} {t : Row} {k : ℕ}
    (hp : good ⟨X,{t}⟩) (hb : (bottoms X t).card ≤ 2*k) :
    (polytomies X t).card ≤ 2*k*depth X t :=
  (polytomy_cap hp).trans (Nat.mul_le_mul_right _ hb)

end TemporalRefinement
