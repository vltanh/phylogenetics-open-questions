module

public import LikelihoodMST.Pair
public import LikelihoodMST.Tour

@[expose] public noncomputable section

namespace LikelihoodMST

/-- Connectivity after any deletion in the circular order. Paper `lem:delete`. -/
theorem broken_tour {I : Type} [Fintype I] [DecidableEq I]
    (m : ℕ) (order : Fin m ≃ I) (j : Fin m) :
    Links id id ((Finset.univ.erase j).image (around order)) (Finset.univ : Finset I) := by
  classical
  rintro f ⟨a, -, b, -, ha, hb⟩
  change f a at ha
  change ¬ f b at hb
  by_contra hmiss
  let c : Fin m → ℕ := fun z ↦ if f (order z) then 1 else 0
  have hstep (z : Fin m) (hz : z ∈ Finset.univ.erase j) : c (finRotate m z) = c z := by
    have hf : f (order z) ↔ f (order (finRotate m z)) := by
      by_contra hne
      exact hmiss ⟨around order z, Finset.mem_image_of_mem _ hz, hne⟩
    simp only [c, hf]
  have hrotate : c ∘ finRotate m = c := by
    funext z
    by_cases hz : z = j
    · subst z
      have hs := Equiv.sum_comp (finRotate m) c
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j),
        ← Finset.sum_erase_add _ c (Finset.mem_univ j),
        Finset.sum_congr rfl hstep] at hs
      exact add_left_cancel hs
    · exact hstep z (Finset.mem_erase.mpr ⟨hz, Finset.mem_univ z⟩)
  have : NeZero m := j.neZero
  have hconst (k : Fin m) : c k = c 0 := by
    have h := congrFun (Function.iterate_invariant hrotate k.val) 0
    rw [Function.comp_apply, ← finCycle_eq_finRotate_iterate, finCycle_apply, zero_add] at h
    exact h
  have heq := (hconst (order.symm a)).trans (hconst (order.symm b)).symm
  simp [c, ha, hb] at heq

private theorem fittedEntry_pos {I A J : Type} [Fintype J] [DecidableEq A]
    (r k : ℕ) (hr : 2 ≤ r) (hk : 0 < k) (X : J → I → A) (g : I × I) (j : J) :
    0 < fittedEntry r k X g j := by
  have hr' : (1 : ℝ) < r := by exact_mod_cast (show 1 < r from hr)
  have hrpos : (0 : ℝ) < r := zero_lt_one.trans hr'
  simp only [fittedEntry, fit]
  split
  · exact sub_pos.mpr ((min_le_right _ _).trans_lt (sub_lt_self _ (by positivity)))
  · rename_i hne
    have hd : 0 < mismatches X g :=
      Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩⟩
    have hu : 0 < cutoff r := sub_pos.mpr ((div_lt_one hrpos).mpr hr')
    exact div_pos (lt_min (div_pos (Nat.cast_pos.mpr hd) (Nat.cast_pos.mpr hk)) hu)
      (Nat.cast_pos.mpr (by omega))

private theorem fittedEntry_loss {I A J : Type} [Fintype J] [DecidableEq A]
    (r k : ℕ) (hkJ : k = Fintype.card J) (X : J → I → A) (g : I × I) :
    (∑ j, -Real.log (fittedEntry r k X g j)) = weight r k (mismatches X g) := by
  have hmatch : (Finset.univ.filter fun j ↦ X j g.1 = X j g.2).card =
      k - mismatches X g := by
    apply eq_tsub_of_add_eq
    rw [hkJ, ← Finset.card_univ]
    exact Finset.card_filter_add_card_filter_not (fun j ↦ X j g.1 = X j g.2)
  simp only [fittedEntry, apply_ite Real.log, neg_ite, Finset.sum_ite, Finset.sum_const,
    nsmul_eq_mul, hmatch, weight, pairCost]
  unfold mismatches
  ring

/-- Spanning tree comparison from the tour and path representations. Paper `ext:mst`. -/
theorem spanning_bound {I E F A J : Type} [Fintype I] [Fintype E] [Fintype A] [Fintype J]
    [DecidableEq I] [DecidableEq E] [DecidableEq A]
    (K : E → A → A → ℝ) (hK : Balanced K) (X : J → I → A) (i : I) (u : Tree I E)
    (h : ∀ j, 0 < mass K (X j) Finset.univ (.join (.here i) u))
    (m r k : ℕ) (hm : 2 ≤ m) (hr : 2 ≤ r) (hk : 0 < k)
    (_hrA : r = Fintype.card A) (hkJ : k = Fintype.card J)
    (order : Fin m ≃ I)
    (hload : ∀ e : E, (Finset.univ.filter fun z =>
      e ∈ spanEdges {(around order z).1, (around order z).2} (.join (.here i) u)).card ≤ 2)
    (hpair : ∀ g : I × I, ∃ p, 0 ≤ p ∧ p ≤ cutoff r ∧ (mismatches X g ≠ 0 → 0 < p) ∧
      loss K X {g.1, g.2} (.join (.here i) u) = pairCost r k (mismatches X g) p)
    (W : I × I → ℝ) (hw : ∀ g, W g = weight r k (mismatches X g))
    (D : Finset (I × I)) (hlinks : Links id id D (Finset.univ : Finset I))
    (hmin : ∀ H : Finset (I × I), Links id id H (Finset.univ : Finset I) →
        (∑ g ∈ D, W g) ≤ ∑ g ∈ H, W g)
    (t' : Tree I F) (K' : F → A → A → ℝ)
    (_hobs : observations t' = (Finset.univ : Finset I).val) (_hbal : Balanced K')
    (hlift : ∀ j, mass K' (X j) Finset.univ t' = ∏ g ∈ D, fittedEntry r k X g j)
    (root : ℝ) (hroot : 0 ≤ root) :
    Links id id D (Finset.univ : Finset I) ∧
    (∀ j, 0 < mass K' (X j) Finset.univ t') ∧
    loss K' X Finset.univ t' + root ≤
      factor m * (loss K X Finset.univ (.join (.here i) u) + root) := by
  have hcost (g : I × I) : W g ≤ loss K X {g.1, g.2} (.join (.here i) u) := by
    obtain ⟨p, hp, hu, hdp, hloss⟩ := hpair g
    have hd : mismatches X g ≤ k := by
      rw [hkJ, ← Finset.card_univ]
      exact Finset.card_filter_le _ _
    rw [hw, hloss]
    exact clipped_minimum r k _ hr hk hd p hp hu hdp
  have hpath (j : Fin m) :
      (∑ g ∈ D, W g) ≤ ∑ z ∈ Finset.univ.erase j, W (around order z) := by
    have hinj : Function.Injective (around order) :=
      fun _ _ hz ↦ order.injective (congrArg Prod.fst hz)
    exact (hmin _ (broken_tour m order j)).trans_eq (Finset.sum_image hinj.injOn)
  have hbound := tour_bound K hK X i u h m hm
    (fun z ↦ {(around order z).1, (around order z).2}) hload
    (fun z ↦ W (around order z)) (fun z ↦ hcost (around order z))
    (∑ g ∈ D, W g) root hroot hpath
  have hpos := fittedEntry_pos r k hr hk X
  refine ⟨hlinks, ?_, ?_⟩
  · intro j
    rw [hlift]
    exact Finset.prod_pos fun g _ ↦ hpos g j
  · have hout : loss K' X Finset.univ t' = ∑ g ∈ D, W g := by
      calc
        _ = ∑ j, ∑ g ∈ D, -Real.log (fittedEntry r k X g j) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [hlift, Real.log_prod (fun g _ ↦ (hpos g j).ne'), Finset.sum_neg_distrib]
        _ = ∑ g ∈ D, ∑ j, -Real.log (fittedEntry r k X g j) := Finset.sum_comm
        _ = ∑ g ∈ D, W g := Finset.sum_congr rfl fun g _ ↦
          (fittedEntry_loss r k hkJ X g).trans (hw g).symm
    rw [hout]
    exact hbound.2

end LikelihoodMST
