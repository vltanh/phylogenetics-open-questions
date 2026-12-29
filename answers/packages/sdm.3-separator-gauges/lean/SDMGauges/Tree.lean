import SDMGauges.Anchors

namespace SDMGauges

open scoped BigOperators

theorem tree_leaf_count (r : ℕ) : (treeShape r).leafCount = 4 * r + 2 := by
  induction r with
  | zero => rfl
  | succ r ih =>
      simp only [treeShape, BinaryTree.leafCount, coreShape, cherryShape] at *
      omega

theorem bitPath_leaf (i : Fin 4) : false :: bitPath i ∈
    (BinaryTree.fork coreShape BinaryTree.leaf).words := by
  fin_cases i <;> decide

theorem corePath_leaf (p r : ℕ) (hpr : p < r) (i : Fin 4) :
    corePath p i ∈ (treeShape r).words := by
  induction r generalizing p with
  | zero => omega
  | succ r ih =>
      cases p with
      | zero =>
          have hb : bitPath i ∈ coreShape.words := by fin_cases i <;> decide
          simp only [treeShape, BinaryTree.words, corePath, List.replicate_zero,
            List.nil_append, Finset.mem_union]
          exact Or.inl (Finset.mem_image.mpr ⟨bitPath i, hb, rfl⟩)
      | succ p =>
          have hp : p < r := by omega
          have hm := ih p hp
          simp only [treeShape, BinaryTree.words, Finset.mem_union]
          apply Or.inr
          apply Finset.mem_image.mpr
          exact ⟨corePath p i, hm, by simp [corePath, List.replicate_succ]⟩

theorem satellitePath_leaf (r : ℕ) (b : Fin 2) :
    satellitePath r b ∈ (treeShape r).words := by
  induction r with
  | zero => fin_cases b <;> decide
  | succ r ih =>
      simp only [treeShape, BinaryTree.words, Finset.mem_union]
      apply Or.inr
      apply Finset.mem_image.mpr
      exact ⟨satellitePath r b, ih, by simp [satellitePath, List.replicate_succ]⟩

theorem labelled_paths_are_leaves {r : ℕ} (x : Taxon r) :
    leafPath x ∈ (treeShape r).words := by
  rcases x with ⟨p, i⟩ | b
  · exact corePath_leaf p.val r p.isLt i
  · exact satellitePath_leaf r b

theorem coreShape_words : coreShape.words = Finset.univ.image bitPath := by decide

theorem cherryShape_words : cherryShape.words =
    (Finset.univ : Finset (Fin 2)).image (fun b => [decide (b ≠ 0)]) := by decide

theorem every_leaf_is_labelled (r : ℕ) (w : List Bool) (hw : w ∈ (treeShape r).words) :
    ∃ x : Taxon r, leafPath x = w := by
  induction r generalizing w with
  | zero =>
      rw [treeShape, cherryShape_words] at hw
      obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hw
      exact ⟨Sum.inr b, rfl⟩
  | succ r ih =>
      rw [treeShape, BinaryTree.words, Finset.mem_union] at hw
      rcases hw with hc | hr
      · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hc
        rw [coreShape_words] at hv
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
        exact ⟨Sum.inl (0, i), rfl⟩
      · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hr
        obtain ⟨x, hx⟩ := ih v hv
        rcases x with ⟨p, i⟩ | b
        · refine ⟨Sum.inl (p.succ, i), ?_⟩
          rw [← hx]
          simp [leafPath, corePath, List.replicate_succ]
        · refine ⟨Sum.inr b, ?_⟩
          rw [← hx]
          simp [leafPath, satellitePath, List.replicate_succ]

/- The leaves are binary words.  At each backbone vertex the false child is a
four-leaf balanced core and the true child continues the backbone.  Its final
vertex has leaves x and y.  Thus this is a genuine full rooted binary tree;
suppressing its degree-two root gives a positive unrooted binary tree. -/

theorem pathDistance_prefix (w u v : List Bool) :
    pathDistance (w ++ u) (w ++ v) = pathDistance u v := by
  induction w with
  | nil => rfl
  | cons b w ih => simpa [pathDistance] using ih

theorem pathDistance_symm (u v : List Bool) :
    pathDistance u v = pathDistance v u := by
  induction u generalizing v with
  | nil => cases v <;> simp [pathDistance]
  | cons a u ih =>
      cases v with
      | nil => simp [pathDistance]
      | cons b v =>
          by_cases hab : a = b
          · subst b; simpa [pathDistance] using ih v
          · simp [pathDistance, hab, Ne.symm hab, Nat.add_comm]

theorem pathDistance_self (u : List Bool) : pathDistance u u = 0 := by
  induction u with
  | nil => rfl
  | cons b u ih => simpa [pathDistance] using ih

theorem bitPath_length (i : Fin 4) : (bitPath i).length = 2 := by
  fin_cases i <;> decide

theorem same_core_distance (p : ℕ) (i j : Fin 4) :
    pathDistance (corePath p i) (corePath p j) =
      pathDistance (bitPath i) (bitPath j) := by
  simp only [corePath, pathDistance_prefix, pathDistance, ite_true]

theorem cross_core_distance (p q : ℕ) (hpq : p < q) (i j : Fin 4) :
    pathDistance (corePath p i) (corePath q j) = q - p + 6 := by
  obtain ⟨k, hk⟩ : ∃ k, q = p + (k + 1) := ⟨q - p - 1, by omega⟩
  subst q
  simp only [corePath]
  rw [show List.replicate (p + (k + 1)) true =
    List.replicate p true ++ List.replicate (k + 1) true from List.replicate_add _ _ _]
  simp only [List.append_assoc]
  rw [pathDistance_prefix]
  change pathDistance (false :: bitPath i)
    (true :: (List.replicate k true ++ (false :: bitPath j))) = _
  simp only [pathDistance, Bool.false_eq_true, ite_false, List.length_append,
    List.length_cons, List.length_replicate, bitPath_length]
  omega

theorem core_satellite_distance (p r : ℕ) (hpr : p < r)
    (i : Fin 4) (b : Fin 2) :
    pathDistance (corePath p i) (satellitePath r b) = r - p + 4 := by
  obtain ⟨k, hk⟩ : ∃ k, r = p + (k + 1) := ⟨r - p - 1, by omega⟩
  subst r
  simp only [corePath, satellitePath]
  rw [show List.replicate (p + (k + 1)) true =
    List.replicate p true ++ List.replicate (k + 1) true from List.replicate_add _ _ _]
  simp only [List.append_assoc]
  rw [pathDistance_prefix]
  change pathDistance (false :: bitPath i)
    (true :: (List.replicate k true ++ [decide (b ≠ 0)])) = _
  simp only [pathDistance, Bool.false_eq_true, ite_false, List.length_append,
    List.length_cons, List.length_nil, List.length_replicate, bitPath_length]
  omega

theorem satellite_core_distance (p r : ℕ) (hpr : p < r)
    (i : Fin 4) (b : Fin 2) :
    pathDistance (satellitePath r b) (corePath p i) = r - p + 4 := by
  rw [pathDistance_symm, core_satellite_distance p r hpr i b]

theorem satellite_distance (r : ℕ) :
    pathDistance (satellitePath r 0) (satellitePath r 1) = 2 := by
  simp [satellitePath, pathDistance_prefix, pathDistance]

theorem leafPath_injective (r : ℕ) : Function.Injective (@leafPath r) := by
  intro x y hxy
  rcases x with ⟨p, i⟩ | b <;> rcases y with ⟨q, j⟩ | c
  · have hpq : p = q := by
      by_contra hn
      have hv : p.val ≠ q.val := fun h => hn (Fin.ext h)
      rcases lt_or_gt_of_ne hv with hpq | hqp
      · have hd := cross_core_distance p.val q.val hpq i j
        rw [show corePath p.val i = corePath q.val j from hxy, pathDistance_self] at hd
        omega
      · have hd := cross_core_distance q.val p.val hqp j i
        rw [show corePath q.val j = corePath p.val i from hxy.symm, pathDistance_self] at hd
        omega
    subst q
    have hb : bitPath i = bitPath j := by
      change List.replicate p.val true ++ (false :: bitPath i) =
        List.replicate p.val true ++ (false :: bitPath j) at hxy
      exact (List.cons.inj (List.append_cancel_left hxy)).2
    have hij : i = j := by
      fin_cases i <;> fin_cases j <;> (norm_num [bitPath] at hb <;> rfl)
    subst j
    rfl
  · have hd := core_satellite_distance p.val r p.isLt i c
    rw [show corePath p.val i = satellitePath r c from hxy, pathDistance_self] at hd
    omega
  · have hd := core_satellite_distance q.val r q.isLt j b
    rw [show corePath q.val j = satellitePath r b from hxy.symm, pathDistance_self] at hd
    omega
  · have hb : [decide (b ≠ 0)] = [decide (c ≠ 0)] := by
      exact List.append_cancel_left hxy
    have hbc : b = c := by
      fin_cases b <;> fin_cases c <;> (norm_num at hb <;> rfl)
    subst c
    rfl

theorem tree_cores_resolved (r : ℕ) : ResolvedCores (treeCore r) := by
  intro p
  norm_num [contrast, treeCore, treeDistance, leafPath, same_core_distance,
    bitPath, pathDistance]

theorem tree_cherry_sums {r : ℕ} (p q : Fin r) (hpq : p < q) :
    fourSums (@treeDistance r) p q =
      ((q.val : ℝ) - p.val + 8,
       2 * (r : ℝ) - p.val - q.val + 8,
       2 * (r : ℝ) - p.val - q.val + 8) := by
  have hp : p.val ≤ r := Nat.le_of_lt p.isLt
  have hq : q.val ≤ r := Nat.le_of_lt q.isLt
  have hpq' : p.val ≤ q.val := Nat.le_of_lt hpq
  simp only [fourSums, treeDistance, leafPath, satellite_distance,
    cross_core_distance _ _ hpq,
    satellite_core_distance _ _ p.isLt, satellite_core_distance _ _ q.isLt,
    Nat.cast_add, Nat.cast_ofNat, Nat.cast_sub hpq', Nat.cast_sub hp, Nat.cast_sub hq]
  apply Prod.ext
  · ring
  · apply Prod.ext <;> ring

theorem tree_cherry_gap {r : ℕ} (p q : Fin r) (hpq : p < q) :
    (fourSums (@treeDistance r) p q).1 < (fourSums (@treeDistance r) p q).2.1 ∧
      (fourSums (@treeDistance r) p q).2.1 =
        (fourSums (@treeDistance r) p q).2.2 := by
  rw [tree_cherry_sums p q hpq]
  have hq : (q.val : ℝ) < r := by exact_mod_cast q.isLt
  constructor
  · dsimp
    linarith
  · rfl

theorem perturbed_four_sums {r : ℕ} (D : Taxon r → Taxon r → ℝ)
    (c : ℝ) (t : Fin r → ℝ) (p q : Fin r) :
    fourSums (perturbed D c t) p q =
      (c * (fourSums D p q).1,
       c * (fourSums D p q).2.1 + (t p - t q),
       c * (fourSums D p q).2.2 - (t p - t q)) := by
  dsimp [fourSums, perturbed]
  apply Prod.ext
  · ring
  · apply Prod.ext <;> ring

theorem split_perturbation (A B δ : ℝ) (hAB : A < B) (hδ : δ ≠ 0) :
    ¬ FourPoint A (B + δ) (B - δ) := by
  rintro (⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩)
  · linarith
  · linarith
  · apply hδ
    linarith

theorem tree_output_nonadditive {r : ℕ} (c : ℝ) (hc : 0 < c)
    (t : Fin r → ℝ) (p q : Fin r) (hpq : p < q) (ht : t p ≠ t q) :
    let S := fourSums (perturbed (@treeDistance r) c t) p q
    ¬ FourPoint S.1 S.2.1 S.2.2 := by
  dsimp only
  rw [perturbed_four_sums]
  obtain ⟨hgap, heq⟩ := tree_cherry_gap p q hpq
  dsimp only
  rw [← heq]
  exact split_perturbation _ _ _ (mul_lt_mul_of_pos_left hgap hc) (sub_ne_zero.mpr ht)

theorem balanced_nonzero_has_ordered_pair {r : ℕ} (t : Fin r → ℝ)
    (ht : (∑ p, t p) = 0) (hn : t ≠ fun _ => 0) :
    ∃ p q, p < q ∧ t p ≠ t q := by
  by_contra h
  push_neg at h
  have he (p q : Fin r) : t p = t q := by
    rcases lt_trichotomy p q with hpq | hpq | hpq
    · exact h p q hpq
    · simpa [hpq]
    · exact (h q p hpq).symm
  apply hn
  funext p
  have hs : (r : ℝ) * t p = 0 := by
    calc
      (r : ℝ) * t p = ∑ q : Fin r, t p := by simp
      _ = ∑ q : Fin r, t q := Finset.sum_congr rfl fun q _ => he p q
      _ = 0 := ht
  have hr : (r : ℝ) ≠ 0 := by
    have hrn : 0 < r := lt_of_le_of_lt (Nat.zero_le p.val) p.isLt
    exact_mod_cast ne_of_gt hrn
  exact (mul_eq_zero.mp hs).resolve_left hr

theorem every_nonzero_gauge_violates_four_point {r : ℕ} (c : ℝ) (hc : 0 < c)
    (t : Fin r → ℝ) (ht : (∑ p, t p) = 0) (hn : t ≠ fun _ => 0) :
    ∃ p q, p < q ∧
      let S := fourSums (perturbed (@treeDistance r) c t) p q
      ¬ FourPoint S.1 S.2.1 S.2.2 := by
  obtain ⟨p, q, hpq, hneq⟩ := balanced_nonzero_has_ordered_pair t ht hn
  exact ⟨p, q, hpq, tree_output_nonadditive c hc t p q hpq hneq⟩

end SDMGauges
