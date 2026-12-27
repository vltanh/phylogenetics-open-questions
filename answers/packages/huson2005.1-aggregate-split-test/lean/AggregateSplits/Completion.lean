module

public import AggregateSplits.Polygon
public import AggregateSplits.Envelope

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Finset
open scoped BigOperators Classical ENNReal NNReal Topology
noncomputable section

namespace AggregateSplits

variable {E : Type*} [Fintype E] [DecidableEq E] {family : CompletionFamily E}

theorem completion (i j : ℕ) (S : Finset (ℕ × ℕ)) (hl : i < j)
    (bound : ∀ a ∈ S, i ≤ a.1 ∧ a.1 + 1 < a.2 ∧ a.2 ≤ j)
    (free : ∀ a ∈ S, ∀ b ∈ S, ¬(a.1 < b.1 ∧ b.1 < a.2 ∧ a.2 < b.2)) :
    ∃ T, IntervalTriangulation i j T ∧ S ⊆ T := by
  suffices h : ∀ d i j (S : Finset (ℕ × ℕ)), j-i = d → i < j →
      (∀ a ∈ S, i ≤ a.1 ∧ a.1 + 1 < a.2 ∧ a.2 ≤ j) →
      (∀ a ∈ S, ∀ b ∈ S, ¬(a.1 < b.1 ∧ b.1 < a.2 ∧ a.2 < b.2)) →
      ∃ T, IntervalTriangulation i j T ∧ S ⊆ T from h _ _ _ S rfl hl bound free
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro i j S hd hi hb hf
    by_cases he : j = i + 1
    · subst j
      refine ⟨_, .side i, fun a ha => ?_⟩
      have := hb a ha
      omega
    let K := (range j).filter fun k => k = i+1 ∨ (i,k) ∈ S
    have hk0 : i+1 ∈ K := mem_filter.mpr ⟨mem_range.mpr (by omega), Or.inl rfl⟩
    obtain ⟨k, hk, hm⟩ := exists_max_image K id ⟨_, hk0⟩
    have hik : i < k := hm _ hk0
    have hkj := mem_range.mp (mem_filter.mp hk).1
    let L := S.filter fun a => a.2 ≤ k
    let R := S.filter fun a => k ≤ a.1
    have hL : L ⊆ S := filter_subset _ _
    have hR : R ⊆ S := filter_subset _ _
    have hcov : S ⊆ insert (i,j) (L ∪ R) := by
      intro a ha
      have h := hb _ ha
      by_cases hal : a.2 ≤ k
      · exact mem_insert_of_mem (mem_union_left _ (mem_filter.mpr ⟨ha, hal⟩))
      by_cases har : k ≤ a.1
      · exact mem_insert_of_mem (mem_union_right _ (mem_filter.mpr ⟨ha, har⟩))
      by_cases hia : i = a.1
      · have he : a.2 = j := by
          by_contra hne
          have hs : (i, a.2) ∈ S := by simpa [hia] using ha
          have hK : a.2 ∈ K := mem_filter.mpr ⟨mem_range.mpr (by omega), Or.inr hs⟩
          exact hal (hm _ hK)
        exact mem_insert.mpr (Or.inl (Prod.ext hia.symm he))
      have h' : (i,k) ∈ S := (mem_filter.mp hk).2.resolve_left (by omega)
      exact False.elim (hf (i,k) h' a ha ⟨by simp; omega, by simp; omega, by simp; omega⟩)
    obtain ⟨U, hu, hsu⟩ := ih (k-i) (by omega) i k L rfl hik
      (fun a ha => ⟨(hb a (hL ha)).1, (hb a (hL ha)).2.1, (mem_filter.mp ha).2⟩)
      (fun a ha b h => hf a (hL ha) b (hL h))
    obtain ⟨V, hv, hsv⟩ := ih (j-k) (by omega) k j R rfl hkj
      (fun a ha => ⟨(mem_filter.mp ha).2, (hb a (hR ha)).2⟩)
      (fun a ha b h => hf a (hR ha) b (hR h))
    exact ⟨_, .split hik hkj hu hv, hcov.trans (insert_subset_insert _ (union_subset_union hsu hsv))⟩

omit [Fintype E] in
theorem uniform_distinct (F : CompletionFamily E) (s : ℕ) (hu : UniformCard F s) :
    DistinctCompletions F :=
  fun A ha B hb hs => eq_of_subset_of_card_le hs ((hu B hb).trans (hu A ha).symm).le

omit [Fintype E] in
theorem completed_size (n : ℕ) (hn : 4 ≤ n) (D : E ↪ ℕ × ℕ)
    (hd : ∀ e, D e ≠ (0,n-1)) (F : CompletionFamily E)
    (hc : ∀ S ∈ F, IntervalTriangulation 0 (n-1) (insert (0,n-1) (S.map D))) :
    UniformCard F (n-3) ∧ F.card ≤ 4^(n-2) := by
  let f := fun S : Finset E => insert (0,n-1) (S.map D)
  have h0 (S : Finset E) : (0,n-1) ∉ S.map D := by
    intro he
    obtain ⟨e, _, h⟩ := mem_map.mp he
    exact hd _ h
  have hi : Function.Injective f := by
    intro S T h
    ext e
    have hm := congrArg (fun U : Finset (ℕ × ℕ) => D e ∈ U) h
    simpa [f, hd] using hm
  constructor
  · intro S hs
    have he := triangle_card _ _ _ (hc S hs)
    rw [card_insert_of_notMem (h0 S), card_map] at he
    omega
  · rw [← card_image_of_injective F hi, show n-2 = (n-1)-0-1 by omega]
    refine triangle_count _ _ _ ?_
    intro U hu
    obtain ⟨S, hs, rfl⟩ := mem_image.mp hu
    exact hc S hs

theorem confidence_nonempty {E : Type*} [Fintype E] [DecidableEq E]
    (family : CompletionFamily E) (hne : family.Nonempty) (y : E → ℝ) (t c : ℝ)
    (hc : 0 ≤ c) :
    (∃ μ, ContainsTree family t c y μ) ↔ aggregate family y ≤ t := by
  constructor
  · rintro ⟨μ, S, hs, hq, _⟩
    exact (aggregate_le _ hs).trans hq
  intro h
  obtain ⟨S, hs, hm, _⟩ := aggregate_min hne y
  refine ⟨fun e => if e ∈ S then max 0 (y e - c) else 0, S, hs, hm.symm.trans_le h,
    fun e he => ite_eq_right he, ?_⟩
  intro e he
  simp only [clipped, ite_eq_left he, Set.mem_Icc]
  exact ⟨le_rfl, max_le_max le_rfl (by linarith)⟩

end AggregateSplits
