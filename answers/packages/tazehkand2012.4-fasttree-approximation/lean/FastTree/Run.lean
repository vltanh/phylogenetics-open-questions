module

public import FastTree.Order

@[expose] public section

namespace FastTree

open Finset
open scoped BigOperators

variable {V : Type*} [Fintype V] [LinearOrder V]
variable {r : Ranking V} {s t : ℕ} {x y z : V}

theorem step_symm (h : Step r t x y) : Step r t y x :=
  ⟨h.1.symm, by simpa [time_symm r y x] using h.2⟩

theorem reach_symm (h : Reach r t x y) : Reach r t y x := by
  induction h with
  | refl => exact .refl
  | tail hxy hyz ih => exact Relation.ReflTransGen.head (step_symm hyz) ih

theorem reach_mono (hst : s ≤ t) (h : Reach r s x y) : Reach r t x y := by
  induction h with
  | refl => exact .refl
  | tail hxy hyz ih => exact .tail ih ⟨hyz.1, lt_of_lt_of_le hyz.2 hst⟩

theorem reach_first (h : Reach r t x y) (hne : x ≠ y) : ∃ u, Step r t x u := by
  revert hne
  induction h with
  | refl => intro hne; exact False.elim (hne rfl)
  | @tail b c hxb hbc ih =>
      intro hne
      by_cases h : x = b
      · subst b; exact ⟨c, hbc⟩
      · exact ih h

theorem reach_stays {C : Finset V} (hx : x ∈ C)
    (closed : ∀ u ∈ C, ∀ v, Step r t u v → v ∈ C)
    (h : Reach r t x y) : y ∈ C := by
  induction h with
  | refl => exact hx
  | tail hxy hyz ih => exact closed _ ih _ hyz

/-- At each rank exactly one unordered edge is added. This is the literal
single-edge union step in source Algorithm 1, including edges skipped by UF. -/
theorem step_succ (r : Ranking V) (e : Edge V) (t : ℕ) (he : (r e).val = t)
    (x y : V) : Step r (t+1) x y ↔ Step r t x y ∨
      (x = e.val.1 ∧ y = e.val.2) ∨ (x = e.val.2 ∧ y = e.val.1) := by
  constructor
  · intro h
    by_cases hlt : time r x y < t
    · exact Or.inl ⟨h.1, hlt⟩
    · have htime := h.2
      have ht : time r x y = t := by omega
      have hp : pair x y h.1 = e := by
        apply r.injective
        apply Fin.ext
        simpa [time, h.1, he] using ht
      exact Or.inr ((pair_endpoints h.1 e).mp hp)
  · rintro (h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨h.1, Nat.lt_succ_of_lt h.2⟩
    · exact ⟨ne_of_lt e.property, by rw [time_edge, he]; omega⟩
    · refine ⟨(ne_of_lt e.property).symm, ?_⟩
      rw [time_symm, time_edge, he]
      omega

@[simp] theorem mem_component (r : Ranking V) (t : ℕ) (x y : V) :
    y ∈ component r t x ↔ Reach r t x y := by
  classical
  simp [component]

theorem component_zero (r : Ranking V) (x : V) : component r 0 x = {x} := by
  classical
  ext y
  rw [mem_component, mem_singleton]
  constructor
  · intro h
    by_contra hne
    obtain ⟨u, hu⟩ := reach_first h (Ne.symm hne)
    exact Nat.not_lt_zero _ hu.2
  · intro h; subst y; exact .refl

theorem output_singletons (r : Ranking V) (x : V) : {x} ∈ output r := by
  exact ⟨⟨0, by omega⟩, x, (component_zero r x).symm⟩

theorem component_laminar (r : Ranking V) (s t : ℕ) (x y : V) :
    component r s x ⊆ component r t y ∨ component r t y ⊆ component r s x ∨
      Disjoint (component r s x) (component r t y) := by
  classical
  by_cases hd : Disjoint (component r s x) (component r t y)
  · exact Or.inr (Or.inr hd)
  · obtain ⟨z, hz, hz'⟩ := not_disjoint_iff.mp hd
    have hxz := (mem_component r s x z).mp hz
    have hyz := (mem_component r t y z).mp hz'
    rcases le_total s t with hst | hts
    · left
      intro u hu
      apply (mem_component r t y u).mpr
      exact hyz.trans ((reach_symm (reach_mono hst hxz)).trans
        (reach_mono hst ((mem_component r s x u).mp hu)))
    · right; left
      intro u hu
      apply (mem_component r s x u).mpr
      exact hxz.trans ((reach_symm (reach_mono hts hyz)).trans
        (reach_mono hts ((mem_component r t y u).mp hu)))

/-- Prefix components are precisely the component states maintained by union-find:
the partition after t pairs consists of reachability classes of those pairs.
The resulting nonempty cluster family is a rooted hierarchy. -/
theorem output_isTree (r : Ranking V) [Nonempty V] : IsTree (output r) := by
  classical
  let x : V := Classical.choice inferInstance
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨⟨Fintype.card (Edge V), Nat.lt_succ_self _⟩, x, ?_⟩
    ext y
    simp only [mem_univ, mem_component, true_iff]
    by_cases h : x = y
    · subst y; exact .refl
    · exact .single ⟨h, time_lt r h⟩
  · rintro C ⟨t, x, rfl⟩
    exact ⟨x, (mem_component r t.val x x).mpr .refl⟩
  · rintro C ⟨s, x, rfl⟩ D ⟨t, y, rfl⟩
    exact component_laminar r s.val t.val x y

/-- Display by the actual output has an exact prefix-connectivity test. -/
theorem output_displays_iff (r : Ranking V) (x y z : V) :
    Displays (output r) x y z ↔
      ∃ t : Fin (Fintype.card (Edge V) + 1), Reach r t.val x y ∧ ¬Reach r t.val x z := by
  constructor
  · rintro ⟨C, ⟨t, u, rfl⟩, hx, hy, hz⟩
    have hux := (mem_component r t.val u x).mp hx
    have huy := (mem_component r t.val u y).mp hy
    refine ⟨t, (reach_symm hux).trans huy, ?_⟩
    intro hxz
    exact hz ((mem_component r t.val u z).mpr (hux.trans hxz))
  · rintro ⟨t, hxy, hxz⟩
    exact ⟨component r t.val x, ⟨t, x, rfl⟩,
      (mem_component r t.val x x).mpr .refl,
      (mem_component r t.val x y).mpr hxy,
      fun h => hxz ((mem_component r t.val x z).mp h)⟩

omit [LinearOrder V] in
theorem levels_isTree (L : V → ℕ) [Nonempty V] : IsTree (levels L) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨univ.sup L, ?_, univ_nonempty⟩
    ext x
    simp only [mem_univ, mem_filter, true_and, true_iff]
    exact le_sup (mem_univ x)
  · rintro C ⟨t, rfl, h⟩; exact h
  · rintro C ⟨s, rfl, hs⟩ D ⟨t, rfl, ht⟩
    rcases le_total s t with h | h
    · left; intro x hx
      simpa using le_trans (mem_filter.mp hx).2 h
    · right; left; intro x hx
      simpa using le_trans (mem_filter.mp hx).2 h

omit [LinearOrder V] in
theorem levels_displays (L : V → ℕ) (x y z : V) (t : ℕ)
    (hx : L x ≤ t) (hy : L y ≤ t) (hz : t < L z) : Displays (levels L) x y z := by
  classical
  let C := univ.filter (fun u => L u ≤ t)
  have hxc : x ∈ C := by simp [C, hx]
  refine ⟨C, ⟨t, rfl, ⟨x, hxc⟩⟩, hxc, ?_, ?_⟩
  · simp [C, hy]
  · simp [C, not_le.mpr hz]

end FastTree
