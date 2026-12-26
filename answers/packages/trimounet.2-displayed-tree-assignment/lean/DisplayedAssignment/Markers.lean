module

public import DisplayedAssignment.Defs

open scoped Classical Topology

@[expose] public noncomputable section

namespace DisplayedAssignment

open Finset Filter Matrix

theorem single_switch {B S : Type} (r : (B → Bool) → S)
    (stable : S → Prop) (localEdge : B → Bool → S → Prop)
    (hw : ∀ z t, r z = t ↔ stable t ∨ ∃ b, localEdge b (z b) t) :
    ∃ a : Profile B S, ∀ z, r z = resolution a z := by
  by_cases h : ∀ z, r z = r (fun _ => false)
  · exact ⟨.inl _, h⟩
  push Not at h
  obtain ⟨z, hz⟩ := h
  let y : B → Bool := fun _ => false
  obtain ⟨b, hb⟩ := ((hw z _).mp rfl).resolve_left
    (fun hs => hz ((hw y _).mpr (.inl hs)).symm)
  obtain ⟨c, hc⟩ := ((hw y _).mp rfl).resolve_left
    (fun hs => hz ((hw z _).mpr (.inl hs)))
  have hz' : ∀ x : B → Bool, x b = z b → r x = r z :=
    fun x hx => (hw x _).mpr (.inr ⟨b, hx.symm ▸ hb⟩)
  have hy' : ∀ x : B → Bool, x c = y c → r x = r y :=
    fun x hx => (hw x _).mpr (.inr ⟨c, hx.symm ▸ hc⟩)
  have hbc : c = b := by
    by_contra hne
    let u := fun a => if a = b then z b else y a
    exact hz ((hz' u (by simp [u])).symm.trans (hy' u (by simp [u, hne])))
  subst c
  have hdiff : z b ≠ y b := fun he => hz (hy' z he)
  refine ⟨.inr (b, fun x => if x = z b then r z else r y), fun u => ?_⟩
  change r u = if u b = z b then r z else r y
  split
  · exact hz' u ‹_›
  · apply hy'
    have hh : u b ≠ z b := ‹_›
    revert hdiff hh
    cases u b <;> cases z b <;> cases y b <;> simp

theorem marker_sum {B S Q : Type} [Fintype B] [Fintype Q] [DecidableEq B]
    (a : Q → Profile B S) (loss : Q → S → ℝ) (z : B → Bool) :
    ∑ q, loss q (resolution (a q) z) =
      score (∑ q, fixedCost (a q) (loss q)) (fun b x => ∑ q, gateCost (a q) (loss q) b x) z := by
  unfold score
  rw [sum_comm (s := (univ : Finset B)), ← sum_add_distrib]
  refine sum_congr rfl fun q _ => ?_
  cases a q with
  | inl t => simp [resolution, fixedCost, gateCost]
  | inr p => rcases p with ⟨b, f⟩; simp [resolution, fixedCost, gateCost]

private lemma min_bound (f : Bool → ℝ) (x : Bool) : min (f false) (f true) ≤ f x := by
  cases x <;> simp

theorem optimum_exists {B : Type} [Fintype B] (fixed : ℝ) (loss : B → Bool → ℝ) :
    (∃ z, score fixed loss z = optimalScore fixed loss) ∧
      ∀ z, optimalScore fixed loss ≤ score fixed loss z := by
  constructor
  · refine ⟨fun b => decide (loss b true ≤ loss b false), ?_⟩
    unfold score optimalScore
    congr 1
    refine sum_congr rfl fun b _ => ?_
    by_cases h : loss b true ≤ loss b false
    · simp [h]
    · simp [h, min_eq_left (le_of_not_ge h)]
  · exact fun z => add_le_add le_rfl (sum_le_sum fun b _ => min_bound (loss b) (z b))

theorem all_optima_are_products {B : Type} [Fintype B] (fixed : ℝ)
    (loss : B → Bool → ℝ) (z : B → Bool) :
    score fixed loss z = optimalScore fixed loss ↔
      ∀ b, loss b (z b) = min (loss b false) (loss b true) := by
  unfold score optimalScore
  rw [add_right_inj, eq_comm, sum_eq_sum_iff_of_le (fun b _ => min_bound (loss b) (z b))]
  simp [eq_comm]

theorem forcing_one_choice {B : Type} [Fintype B] (fixed : ℝ)
    (loss : B → Bool → ℝ) (b : B) (x : Bool) :
    (∃ z, z b = x ∧ score fixed loss z = optimalScore fixed loss + forcingCost loss b x) ∧
      ∀ z, z b = x → optimalScore fixed loss + forcingCost loss b x ≤ score fixed loss z := by
  obtain ⟨⟨y, hy⟩, hmin⟩ := optimum_exists fixed loss
  have hloc := (all_optima_are_products fixed loss y).mp hy
  have hcost : ∀ z : B → Bool, score fixed loss (Function.update z b x) =
      score fixed loss z + (loss b x - loss b (z b)) := by
    intro z
    unfold score
    rw [← sum_erase_add _ _ (mem_univ b), ← sum_erase_add _ (fun i => loss i (z i))
      (mem_univ b)]
    have hh : ∑ i ∈ univ.erase b, loss i (Function.update z b x i) =
        ∑ i ∈ univ.erase b, loss i (z i) := by
      refine sum_congr rfl fun i hi => ?_
      rw [Function.update_of_ne (mem_erase.mp hi).1]
    rw [hh, Function.update_self]
    ring
  constructor
  · refine ⟨Function.update y b x, Function.update_self _ _ _, ?_⟩
    rw [hcost, hy, hloc b]
    rfl
  · intro z hz
    have hm := hmin (Function.update z b (y b))
    have he := hcost (Function.update z b (y b))
    rw [Function.update_idem, Function.update_self, hloc b, ← hz, Function.update_eq_self] at he
    unfold forcingCost
    rw [← hz]
    exact he.symm ▸ add_le_add_left hm _

theorem intersection_union_size {Ω : Type} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) (A C : Set Ω) (α : ENNReal)
    (h : μ A ≤ α ∨ μ C ≤ α) : μ (A ∩ C) ≤ α := by
  rcases h with h | h
  · exact (MeasureTheory.measure_mono Set.inter_subset_left).trans h
  · exact (MeasureTheory.measure_mono Set.inter_subset_right).trans h

end DisplayedAssignment
