module

public import HaplotypeCuts.Residual

@[expose] public section

namespace HaplotypeCuts

open Finset Function

variable {J : Type*} [Fintype J] {S : Finset (Genotype J)} {d : Genotype J → Bool}
  {g : Genotype J} {i : J} {c : Bool}

theorem no_options : ¬ (options S).Nonempty ↔ Reduced S := by
  constructor
  · intro hn g i c h
    exact hn ⟨(g, i, c), mem_filter.mpr ⟨by simp [h.1], h⟩⟩
  · rintro red ⟨t, ht⟩
    exact red _ _ _ (mem_filter.mp ht).2

variable [LinearOrder J]

/-- `thm:exact` Expansion reconstructs a valid plan within the transferred budget. -/
theorem expand_valid (pick : Pick (Haplotype J)) (pend : Pendant S g i c)
    {A : Plan J} (ok : Valid (strip S g i c) (relax S d g) A) :
    Valid S d (expand pick d g i c A) ∧
      (expand pick d g i c A).paid.card ≤ A.paid.card + (d g).toNat := by
  let f := update g i (fixed c)
  let U := A.pool.filter fun u => u ∈ A.paid ∧ ∃ v ∈ A.pool, blend u v = f
  have someU : U.Nonempty := by
    obtain ⟨a, ha, b, hb, hab, am, _⟩ := ok.2 f (mem_insert_self ..)
    exact ⟨a, mem_filter.mpr ⟨ha, am, b, hb, hab⟩⟩
  obtain ⟨ha, am, b, hb, hab⟩ := mem_filter.mp (pick U someU).property
  unfold expand
  dsimp only
  rw [dite_eq_left someU, mate_unique hab]
  exact lift_from pend ok ha am hb hab

theorem expand_exact (pick : Pick (Haplotype J)) (pend : Pendant S g i c)
    {R : Option (Plan J)} (ok : Exact (strip S g i c) (relax S d g) R) :
    Exact S d (R.map (expand pick d g i c)) := by
  cases R with
  | none =>
    intro H pay
    obtain ⟨K, okK, _⟩ := pend.project pay
    exact ok K okK
  | some A =>
    obtain ⟨valid, bound⟩ := expand_valid pick pend ok.1
    refine ⟨valid, ?_⟩
    intro H pay
    obtain ⟨K, okK, h⟩ := pend.project pay
    exact bound.trans ((Nat.add_le_add_right (ok.2 K okK) _).trans h)

/-- `thm:exact` Recursion produces an exact weighted solution or certifies infeasibility. -/
theorem solve_exact (pick : Pick (Haplotype J)) (step : Pick (Peel J))
    (S : Finset (Genotype J)) (d : Genotype J → Bool) (sp : Sparse S 2)
    (n : ℕ) (fuel : (activeSites S).card ≤ n) :
    Exact S d (solve pick step n S d) := by
  induction n generalizing S d with
  | zero =>
    rw [solve]
    apply finish_exact pick sp
    intro g i c h
    have lt := (strip_progress h sp).2
    omega
  | succ n ih =>
    rw [solve]
    split
    · rename_i h
      let t := (step (options S) h).val
      have pend : Pendant S t.1 t.2.1 t.2.2 :=
        (mem_filter.mp (step (options S) h).property).2
      obtain ⟨sp', lt⟩ := strip_progress pend sp
      exact expand_exact pick pend (ih _ _ sp' (by omega))
    rename_i h
    exact finish_exact pick sp (no_options.mp h) d

/-- `thm:exact` The returned perfect family is optimal over all resolutions. -/
theorem mpph_optimal (pick : Pick (Haplotype J)) (step : Pick (Peel J))
    (S : Finset (Genotype J)) (sp : Sparse S 2) :
    Optimal S (mpph pick step S) := by
  have ok := solve_exact pick step S (fun _ => true) sp _ le_rfl
  unfold mpph
  cases h : solve pick step (activeSites S).card S (fun _ => true) with
  | none =>
    rw [h] at ok
    intro p hp
    obtain ⟨H, pay, _⟩ := (mpph_iff _ _).mp hp
    exact ok H pay
  | some A =>
    rw [h] at ok
    refine ⟨ok.1.1.subset inter_subset_left, ?_, ?_⟩
    · intro g hg
      obtain ⟨u, hu, v, hv, res, up, vp⟩ := ok.1.2 g hg
      exact ⟨u, mem_inter.mpr ⟨hu, up⟩, v, mem_inter.mpr ⟨hv, vp rfl⟩, res⟩
    intro p hp
    obtain ⟨H, pay, le⟩ := (mpph_iff _ _).mp hp
    exact (card_le_card inter_subset_right).trans ((ok.2 H pay).trans le)

end HaplotypeCuts
