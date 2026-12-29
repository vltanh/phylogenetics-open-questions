module

public import HaplotypeCuts.TableDefs
public import HaplotypeCuts.Graph

@[expose] public section

namespace HaplotypeCuts

open Finset

variable {J : Type*} [Fintype J] {V X Y : Vertices J} {E : Edges J} {W : Tables J}
  {v : Haplotype J}

theorem charge_tabulate (X N : Vertices J) (f : Vertices J → ℕ) :
    charge X (tabulate N f) = f (X ∩ N) := by
  unfold charge tabulate
  dsimp only
  rw [sum_image (fun _ _ _ _ h => congrArg Prod.fst h)]
  rw [sum_eq_single_of_mem (X ∩ N) (mem_powerset.mpr inter_subset_right)]
  · simp
  intro b _ h
  simp [h]

/-- `lem:dp` A scope of size at most two uses at most four table entries. -/
theorem tabulate_size (N : Vertices J) (f : Vertices J → ℕ) (hn : N.card ≤ 2) :
    (tabulate N f).data.card ≤ 4 := by
  apply card_image_le.trans
  rw [card_powerset]
  exact Nat.pow_le_pow_right (by decide) hn

theorem total_congr (agree : ∀ t ∈ W, ∀ x ∈ t.scope, x ∈ X ↔ x ∈ Y) :
    total W X = total W Y := by
  apply congrArg Multiset.sum
  apply Multiset.map_congr rfl
  intro t ht
  have eq : X ∩ t.scope = Y ∩ t.scope := by
    ext x
    by_cases h : x ∈ t.scope
    · simp [h, agree _ ht _ h]
    simp [h]
  simp only [charge, eq]

theorem touching_scope (fits : Fits V E W) (v : Haplotype J)
    (t : Table J) (ht : t ∈ touching W v) (x : Haplotype J) (hx : x ∈ t.scope)
    (ne : x ≠ v) : x ∈ neighbors E v := by
  obtain ⟨ht, hv⟩ := Multiset.mem_filter.mp ht
  rcases (fits t ht).2 with h | h
  · exact (ne (card_le_one.mp h x hx v hv)).elim
  exact mem_biUnion.mpr ⟨t.scope, mem_filter.mpr ⟨h, hv⟩, mem_erase.mpr ⟨ne, hx⟩⟩

/-- `lem:dp` Contracted scopes fit the filled graph. -/
theorem contract_fits (graph : Narrow V E) (fits : Fits V E W)
    (hv : v ∈ fringe V E) :
    Fits (V.erase v) (fill E v) (contract E W v) := by
  intro t ht
  rcases Multiset.mem_cons.mp ht with rfl | ht
  · refine ⟨neighbors_subset graph v, ?_⟩
    change (neighbors E v).card ≤ 1 ∨ neighbors E v ∈ fill E v
    have hn := (small_step graph hv).1
    by_cases h : (neighbors E v).card = 2
    · exact Or.inr (by simp [fill, h])
    exact Or.inl (by omega)
  obtain ⟨ht, free⟩ := Multiset.mem_filter.mp ht
  obtain ⟨sub, scope⟩ := fits t ht
  exact ⟨fun x hx => mem_erase.mpr ⟨fun h => free (h ▸ hx), sub hx⟩,
    scope.imp_right (fun he => fill_away E v (mem_filter.mpr ⟨he, free⟩))⟩

theorem total_split (W : Tables J) (v : Haplotype J) (X : Vertices J) :
    total W X = total (touching W v) X + total (separate W v) X := by
  rw [total, total, total, ← Multiset.sum_add, ← Multiset.map_add]
  simp only [touching, separate, Multiset.filter_add_not]

/-- `lem:dp` Local elimination preserves the pointwise minimum. -/
theorem contract_total (graph : Narrow V E) (fits : Fits V E W) (v : Haplotype J)
    (X : Vertices J) : total (contract E W v) X =
      min (total W (X.erase v)) (total W (insert v X)) := by
  let N := neighbors E v
  let U := touching W v
  let R := separate W v
  have t₀ : total U (X ∩ N) = total U (X.erase v) := by
    apply total_congr
    intro t ht x hx
    by_cases ne : x = v
    · subst x
      have out : v ∉ N := fun h => (mem_erase.mp (neighbors_subset graph v h)).1 rfl
      simp [out]
    simp [ne, show x ∈ N from touching_scope fits v t ht x hx ne]
  have t₁ : total U (insert v (X ∩ N)) = total U (insert v X) := by
    apply total_congr
    intro t ht x hx
    by_cases ne : x = v
    · simp [ne]
    simp [ne, show x ∈ N from touching_scope fits v t ht x hx ne]
  have tr : total R (X.erase v) = total R X ∧ total R (insert v X) = total R X := by
    constructor <;> apply total_congr <;> intro t ht x hx <;>
      have ne : x ≠ v := fun h => (Multiset.mem_filter.mp ht).2 (h ▸ hx)
    all_goals simp [ne]
  rw [total_split W v (X.erase v), total_split W v (insert v X), tr.1, tr.2]
  unfold contract
  dsimp only
  rw [total, Multiset.map_cons, Multiset.sum_cons, charge_tabulate, t₀, t₁]
  exact (min_add_add_right ..).symm

/-- `lem:dp` Elimination and reconstruction return a minimizing subset. -/
theorem minimize_correct (pick : Pick (Haplotype J)) (graph : Narrow V E) (fits : Fits V E W) :
    minimize pick V E W ⊆ V ∧
      ∀ Y, total W (minimize pick V E W) ≤ total W Y := by
  induction V using Finset.strongInduction generalizing E W with
  | H V ih =>
    rw [minimize]
    split
    · rename_i h
      let v := (pick (fringe V E) h).val
      have hv : v ∈ fringe V E := (pick (fringe V E) h).property
      have hvV := (mem_filter.mp hv).1
      let X := minimize pick (V.erase v) (fill E v) (contract E W v)
      obtain ⟨hx, opt⟩ := ih _ (erase_ssubset hvV) (fill_narrow graph v)
        (contract_fits graph fits hv)
      have sub : X ⊆ V := hx.trans (erase_subset v V)
      have out : v ∉ X := fun h => (mem_erase.mp (hx h)).1 rfl
      have best (Y : Vertices J) : min (total W X) (total W (insert v X)) ≤ total W Y := by
        have better := opt Y
        rw [contract_total graph fits, contract_total graph fits,
          erase_eq_of_notMem out] at better
        apply better.trans
        by_cases hy : v ∈ Y
        · exact (min_le_right ..).trans (by rw [insert_eq_of_mem hy])
        exact (min_le_left ..).trans (by rw [erase_eq_of_notMem hy])
      dsimp only
      split
      · rename_i h₀
        exact ⟨sub, fun Y => (min_eq_left h₀).symm.le.trans (best Y)⟩
      rename_i h₁
      exact ⟨insert_subset hvV sub, fun Y =>
        (min_eq_right (le_of_not_ge h₁)).symm.le.trans (best Y)⟩
    rename_i hempty
    have none : ¬ V.Nonempty := fun h => hempty (fringe_nonempty graph h)
    refine ⟨empty_subset _, fun Y => le_of_eq (total_congr ?_)⟩
    intro t ht x hx
    exact (none ⟨x, (fits t ht).1 hx⟩).elim

end HaplotypeCuts
