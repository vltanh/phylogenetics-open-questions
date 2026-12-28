import BalancedSTAR.Tree
import BalancedSTAR.Statistics

namespace BalancedSTAR

open scoped BigOperators

theorem ind_and (p q : Prop) : ind (p ∧ q) = ind p * ind q := by
  classical
  by_cases hp : p <;> by_cases hq : q <;> simp [ind, hp, hq]

theorem ind_not (p : Prop) : ind (¬p) = 1 - ind p := by
  classical
  by_cases hp : p <;> simp [ind, hp]

theorem prod_ind {ι : Type*} (s : Finset ι) (p : ι → Prop) :
    (∏ i ∈ s, ind (p i)) = ind (∀ i ∈ s, p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ind]
  | @insert a s ha ih =>
      simp only [Finset.prod_insert ha, ih, Finset.forall_mem_insert]
      exact (ind_and _ _).symm

section Selectors

variable {S : Type*} [Fintype S] [DecidableEq S]
variable {A : S → Type*} [∀ s, Fintype (A s)] [∀ s, DecidableEq (A s)]

theorem chosen_injective (x : ∀ s, A s) : Function.Injective (chosen x) := by
  intro a b h
  exact congrArg Sigma.fst h

theorem chosen_mem (x : ∀ s, A s) (a : S) : chosen x a ∈ sampleSet x := by
  exact Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩

theorem sampleSet_card (x : ∀ s, A s) : (sampleSet x).card = Fintype.card S := by
  rw [sampleSet, Finset.card_image_of_injective _ (chosen_injective x), Finset.card_univ]

theorem selectorMass_sum (w : ∀ s, A s → ℝ) (hw : ∀ s, ∑ u, w s u = 1) :
    ∑ x, selectorMass w x = 1 := by
  have h := (Fintype.prod_sum w).symm
  simpa only [selectorMass, hw, Finset.prod_const_one] using h

theorem selectorMass_nonneg (w : ∀ s, A s → ℝ) (hw : ∀ s u, 0 ≤ w s u)
    (x : ∀ s, A s) : 0 ≤ selectorMass w x :=
  Finset.prod_nonneg (fun s _ => hw s (x s))

theorem product_mean (w f : ∀ s, A s → ℝ) :
    mean (selectorMass w) (fun x => ∏ s, f s (x s)) =
      ∏ s, ∑ u, w s u * f s u := by
  unfold mean selectorMass
  simp only [← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun s u => w s u * f s u)).symm

theorem prod_split_two (a b : S) (hab : a ≠ b) (f : S → ℝ) :
    (∏ s, f s) = f a * f b * ∏ s ∈ others a b, f s := by
  rw [← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ a)]
  have hb : b ∈ (Finset.univ : Finset S).erase a := by simp [Ne.symm hab]
  rw [← Finset.mul_prod_erase (Finset.univ.erase a) f hb]
  simp only [others]
  ring

theorem mem_others (a b s : S) : s ∈ others a b ↔ s ≠ a ∧ s ≠ b := by
  simp [others, and_comm]

theorem prod_two (a b : S) (hab : a ≠ b) (f g : S → ℝ) :
    (∏ s, if s = a ∨ s = b then f s else g s) =
      f a * f b * ∏ s ∈ others a b, g s := by
  rw [prod_split_two a b hab]
  simp only [eq_self_iff_true, true_or, or_true, if_true]
  congr 1
  apply Finset.prod_congr rfl
  intro s hs
  have h := (mem_others a b s).mp hs
  simp [h.1, h.2]

theorem complement_mass (w : ∀ s, A s → ℝ) (hw : ∀ s, ∑ u, w s u = 1)
    (R : Finset (Sigma A)) (s : S) :
    (∑ u, w s u * (1 - ind (Sigma.mk s u ∈ R))) = 1 - cladeMass w R s := by
  simp only [mul_sub, mul_one, Finset.sum_sub_distrib, hw, cladeMass]

theorem restricted_product_mean (w : ∀ s, A s → ℝ)
    (hw : ∀ s, ∑ u, w s u = 1)
    (L R : Finset (Sigma A)) (a b : S) (hab : a ≠ b) :
    mean (selectorMass w) (fun x =>
      ind (chosen x a ∈ L) * ind (chosen x b ∈ L) *
        ∏ s ∈ others a b, (1 - ind (chosen x s ∈ R))) =
      cladeMass w L a * cladeMass w L b *
        ∏ s ∈ others a b, (1 - cladeMass w R s) := by
  let f : ∀ s, A s → ℝ := fun s u =>
    if s = a ∨ s = b then ind (Sigma.mk s u ∈ L)
    else 1 - ind (Sigma.mk s u ∈ R)
  have hx : ∀ x, (∏ s, f s (x s)) =
      ind (chosen x a ∈ L) * ind (chosen x b ∈ L) *
        ∏ s ∈ others a b, (1 - ind (chosen x s ∈ R)) := by
    intro x
    exact prod_two a b hab _ _
  rw [show (fun x => ind (chosen x a ∈ L) * ind (chosen x b ∈ L) *
      ∏ s ∈ others a b, (1 - ind (chosen x s ∈ R))) =
      (fun x => ∏ s, f s (x s)) from (funext hx).symm]
  rw [product_mean, prod_split_two a b hab]
  simp only [f, eq_self_iff_true, true_or, or_true, if_true, cladeMass]
  congr 1
  apply Finset.prod_congr rfl
  intro s hs
  have hn := (mem_others a b s).mp hs
  simpa only [hn.1, hn.2, false_or, if_false, cladeMass] using complement_mass w hw R s

theorem pair_mean (w : ∀ s, A s → ℝ) (hw : ∀ s, ∑ u, w s u = 1)
    (L : Finset (Sigma A)) (a b : S) (hab : a ≠ b) :
    mean (selectorMass w) (fun x =>
      ind (chosen x a ∈ L) * ind (chosen x b ∈ L)) =
      cladeMass w L a * cladeMass w L b := by
  simpa [ind, cladeMass] using restricted_product_mean w hw L ∅ a b hab

theorem branch_mean (w : ∀ s, A s → ℝ) (hw : ∀ s, ∑ u, w s u = 1)
    (L R : Finset (Sigma A)) (a b : S) (hab : a ≠ b) :
    mean (selectorMass w) (branchScore L R a b) = branchFormula w L R a b := by
  have hx : branchScore L R a b = (fun x =>
      ind (chosen x a ∈ L) * ind (chosen x b ∈ L) -
      ind (chosen x a ∈ L) * ind (chosen x b ∈ L) *
        ∏ s ∈ others a b, (1 - ind (chosen x s ∈ R))) := by
    funext x
    unfold branchScore
    ring
  rw [hx, mean_sub, pair_mean w hw L a b hab,
    restricted_product_mean w hw L R a b hab]
  unfold branchFormula
  ring

theorem branchScore_indicator (L R : Finset (Sigma A)) (a b : S) (x : ∀ s, A s) :
    branchScore L R a b x =
      ind (chosen x a ∈ L ∧ chosen x b ∈ L ∧
        ∃ s ∈ others a b, chosen x s ∈ R) := by
  classical
  have hprod : (∏ s ∈ others a b, (1 - ind (chosen x s ∈ R))) =
      ind (∀ s ∈ others a b, chosen x s ∉ R) := by
    simp_rw [← ind_not]
    exact prod_ind _ _
  unfold branchScore
  rw [hprod, ← ind_not, ← ind_and, ← ind_and]
  congr 1
  simp only [not_forall, Classical.not_not]
  apply propext
  constructor
  · rintro ⟨⟨ha, hb⟩, s, hs, hR⟩
    exact ⟨ha, hb, s, hs, hR⟩
  · rintro ⟨ha, hb, s, hs, hR⟩
    exact ⟨⟨ha, hb⟩, s, hs, hR⟩

/-- The local event is an occupied sister subtree, not a count of duplicated clades. -/
theorem branch_eq_cutCount (L R : Finset (Sigma A)) (hd : Disjoint L R)
    (a b : S) (x : ∀ s, A s) :
    branchScore L R a b x =
      (RTree.cutCount (fun u => u ∈ sampleSet x) L R (chosen x a) (chosen x b) : ℝ) := by
  classical
  rw [branchScore_indicator]
  have hka := chosen_mem x a
  have hkb := chosen_mem x b
  by_cases ha : chosen x a ∈ L
  · by_cases hb : chosen x b ∈ L
    · have har : chosen x a ∉ R := Finset.disjoint_left.mp hd ha
      have hbr : chosen x b ∉ R := Finset.disjoint_left.mp hd hb
      have he : (∃ u ∈ R, u ∈ sampleSet x) ↔
          ∃ s ∈ others a b, chosen x s ∈ R := by
        constructor
        · rintro ⟨u, hu, hs⟩
          obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hs
          have hsa : s ≠ a := by intro h; subst s; exact har hu
          have hsb : s ≠ b := by intro h; subst s; exact hbr hu
          exact ⟨s, (mem_others a b s).mpr ⟨hsa, hsb⟩, hu⟩
        · rintro ⟨s, hs, hr⟩
          exact ⟨chosen x s, hr, chosen_mem x s⟩
      simp [ind, RTree.cutCount, ha, hb, hka, hkb, he]
    · simp [ind, RTree.cutCount, hb]
  · simp [ind, RTree.cutCount, ha]

theorem keptDepth_mean (w : ∀ s, A s → ℝ) (hw : ∀ s, ∑ u, w s u = 1)
    (t : RTree (Sigma A)) (ht : t.WellFormed) (a b : S) (hab : a ≠ b) :
    mean (selectorMass w) (fun x =>
      (RTree.keptDepth (fun u => u ∈ sampleSet x) t (chosen x a) (chosen x b) : ℝ)) =
      depthFormula w t a b := by
  revert ht
  induction t with
  | leaf u => intro ht; simp [RTree.keptDepth, depthFormula, mean]
  | fork l r hl hr =>
      rintro ⟨hwl, hwr, hd⟩
      simp only [RTree.keptDepth, Nat.cast_add, mean_add, hl hwl, hr hwr, depthFormula]
      have hL : (fun x => (RTree.cutCount (fun u => u ∈ sampleSet x)
          l.leaves r.leaves (chosen x a) (chosen x b) : ℝ)) =
          branchScore l.leaves r.leaves a b :=
        funext (fun x => (branch_eq_cutCount _ _ hd a b x).symm)
      have hR : (fun x => (RTree.cutCount (fun u => u ∈ sampleSet x)
          r.leaves l.leaves (chosen x a) (chosen x b) : ℝ)) =
          branchScore r.leaves l.leaves a b :=
        funext (fun x => (branch_eq_cutCount _ _ hd.symm a b x).symm)
      rw [hL, hR, branch_mean w hw _ _ a b hab, branch_mean w hw _ _ a b hab]

/-- Exact formula for the average of all restricted and reranked gene trees. -/
theorem balanced_formula (w : ∀ s, A s → ℝ) (hw : ∀ s, ∑ u, w s u = 1)
    (t : RTree (Sigma A)) (ht : t.WellFormed) (a b : S) (hab : a ≠ b) :
    balancedDistance w t a b = distanceFormula w t a b := by
  unfold balancedDistance selectedDistance distanceFormula
  rw [mean_sub, mean_const _ (selectorMass_sum w hw), mean_smul]
  simp_rw [RTree.pruning_depth _ t ht]
  rw [keptDepth_mean w hw t ht a b hab]

theorem selected_distance_bounds (t : RTree (Sigma A)) (ht : t.WellFormed)
    (hfull : t.leaves = Finset.univ) (a b : S) (hab : a ≠ b) (x : ∀ s, A s) :
    4 ≤ selectedDistance t a b x ∧ selectedDistance t a b x ≤ 2 * Fintype.card S := by
  have hl : RTree.optLeaves (t.prune (fun u => u ∈ sampleSet x)) = sampleSet x := by
    ext u
    simp [RTree.mem_prune, hfull]
  have hn : t.prune (fun u => u ∈ sampleSet x) ≠ none := by
    rw [RTree.prune_ne_none]
    exact ⟨chosen x a, by simp [hfull], chosen_mem x a⟩
  have hab' : chosen x a ≠ chosen x b := fun h => hab (chosen_injective x h)
  cases he : t.prune (fun u => u ∈ sampleSet x) with
  | none => exact (hn he).elim
  | some u =>
      have hw := RTree.wellFormed_prune _ t ht u he
      have hul : u.leaves = sampleSet x := by simpa [he, RTree.optLeaves] using hl
      have hd := RTree.pair_depth_bound u hw (chosen x a) (chosen x b) hab'
        (by rw [hul]; exact chosen_mem x a) (by rw [hul]; exact chosen_mem x b)
      rw [hul, sampleSet_card] at hd
      have hdR : (u.pairDepth (chosen x a) (chosen x b) : ℝ) + 2 ≤ Fintype.card S := by
        exact_mod_cast hd
      have hz : (0 : ℝ) ≤ u.pairDepth (chosen x a) (chosen x b) := by positivity
      simp only [selectedDistance, he, RTree.optDepth]
      constructor <;> nlinarith

theorem balanced_distance_bounds (w : ∀ s, A s → ℝ)
    (hw0 : ∀ s u, 0 ≤ w s u) (hw1 : ∀ s, ∑ u, w s u = 1)
    (t : RTree (Sigma A)) (ht : t.WellFormed) (hfull : t.leaves = Finset.univ)
    (a b : S) (hab : a ≠ b) :
    4 ≤ balancedDistance w t a b ∧ balancedDistance w t a b ≤ 2 * Fintype.card S := by
  have h0 := selectorMass_nonneg w hw0
  have h1 := selectorMass_sum w hw1
  constructor
  · have hm := mean_mono (selectorMass w) (fun _ => 4) (selectedDistance t a b) h0
      (fun x => (selected_distance_bounds t ht hfull a b hab x).1)
    simpa [balancedDistance, mean_const _ h1] using hm
  · have hm := mean_mono (selectorMass w) (selectedDistance t a b)
      (fun _ => 2 * (Fintype.card S : ℝ)) h0
      (fun x => (selected_distance_bounds t ht hfull a b hab x).2)
    simpa [balancedDistance, mean_const _ h1] using hm

end Selectors

end BalancedSTAR
