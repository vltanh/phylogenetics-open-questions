module
public import ModelCov.Defs
import all ModelCov.Defs
public noncomputable section
open scoped BigOperators Classical
namespace ModelCov

/-- The enumeration indexed by the number of forks has a fixed number of leaves. -/
theorem leaves_eq_of_mem_trees {m : ℕ} {t : Tree} (ht : t ∈ trees m) :
    leaves t = m + 1 := by
  induction m using Nat.strong_induction_on generalizing t with
  | ind m ih =>
    cases m with
    | zero =>
      have : t = .leaf := by simpa [trees.eq_1] using ht
      subst t
      rfl
    | succ m =>
      rw [trees.eq_2, List.mem_flatMap] at ht
      obtain ⟨i, _, hi⟩ := ht
      rw [List.mem_flatMap] at hi
      obtain ⟨a, ha, hi⟩ := hi
      rw [List.mem_map] at hi
      obtain ⟨b, hb, rfl⟩ := hi
      have hlt := i.isLt
      simp only [leaves.eq_2, ih i.val (by omega) ha, ih (m-i.val) (by omega) hb]
      omega

private theorem sum_map_flatMap {α β : Type} (l : List α) (g : α → List β) (f : β → ℝ) :
    ((l.flatMap g).map f).sum = (l.map fun a => ((g a).map f).sum).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]

private theorem sum_of_forks (q : Law) (m : ℕ) (i : Fin (m+1)) :
    (((trees i.val).flatMap fun a =>
      (trees (m-i.val)).map (Tree.fork a)).map (prob q)).sum =
      q (m+2) (i.val+1) * ((trees i.val).map (prob q)).sum *
        ((trees (m-i.val)).map (prob q)).sum := by
  rw [sum_map_flatMap]
  have hlt := i.isLt
  have hsize : i.val + 1 + (m - i.val + 1) = m + 2 := by omega
  calc
    _ = ((trees i.val).map fun a =>
      ((trees (m-i.val)).map fun b => (q (m+2) (i.val+1) * prob q a) * prob q b).sum).sum := by
      congr 1
      apply List.map_congr_left
      intro a ha
      rw [List.map_map]
      congr 1
      apply List.map_congr_left
      intro b hb
      simp only [Function.comp_apply, prob.eq_2, leaves_eq_of_mem_trees ha, leaves_eq_of_mem_trees hb, hsize]
    _ = _ := by
      simp only [List.sum_map_mul_left]
      rw [List.sum_map_mul_right (trees i.val) (fun a => q (m+2) (i.val+1) * prob q a),
        List.sum_map_mul_left]

/-- The finite ordered-tree law has total weight one. -/
theorem probability_sum_eq_one (q : Law) (hq : valid q) (m : ℕ) :
    ((trees m).map (prob q)).sum = 1 := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    cases m with
    | zero => simp [trees.eq_1, prob.eq_1]
    | succ m =>
      rw [trees.eq_2, sum_map_flatMap]
      calc
        _ = ((List.finRange (m+1)).map fun i => q (m+2) (i.val+1)).sum := by
          congr 1
          apply List.map_congr_left
          intro i _
          have hlt := i.isLt
          rw [sum_of_forks, ih i.val (by omega), ih (m-i.val) (by omega), mul_one, mul_one]
        _ = ∑ i : Fin (m+1), q (m+2) (i.val+1) := by
          have ht : (List.finRange (m+1)).toFinset = Finset.univ := by
            ext i
            simp
          simpa [ht] using (List.sum_toFinset (fun i : Fin (m+1) => q (m+2) (i.val+1))
            (List.nodup_finRange (m+1))).symm
        _ = ∑ i ∈ Finset.Ico 1 (m+2), q (m+2) i := by
          rw [Fin.sum_univ_eq_sum_range (fun i => q (m+2) (i+1)) (m+1),
            Finset.sum_Ico_eq_sum_range]
          have hs : m + 2 - 1 = m + 1 := by omega
          rw [hs]
          apply Finset.sum_congr rfl
          intro i _
          rw [Nat.add_comm i 1]
        _ = 1 := hq.2.2 (m+2) (by omega)

/-- A daughter weight given by differences of a size potential telescopes at every fork. -/
theorem feature_size_potential (h : ℕ → ℝ) (h₁ : h 1 = 0) (t : Tree) :
    feature (fun p => h (p.1+p.2) - h p.1 - h p.2) t = h (leaves t) := by
  induction t with
  | leaf => simp [feature.eq_1, leaves.eq_1, h₁]
  | fork a b ia ib =>
    rw [feature.eq_2, ia, ib, leaves.eq_2]
    by_cases hab : leaves a ≤ leaves b
    · simp only [pair.eq_def, min_eq_left hab, max_eq_right hab]
      ring
    · have hba : leaves b ≤ leaves a := by omega
      simp only [pair.eq_def, min_eq_right hba, max_eq_left hba, Nat.add_comm (leaves b) (leaves a)]
      ring


private theorem probability_nonnegative (q : Law) (hq : valid q) (t : Tree) :
    0 ≤ prob q t := by
  induction t with
  | leaf => rw [prob.eq_1]; norm_num
  | fork a b ia ib => rw [prob.eq_2]; exact mul_nonneg (mul_nonneg (hq.1 _ _) ia) ib

private theorem leaves_positive (t : Tree) : 1 ≤ leaves t := by
  induction t with
  | leaf => rw [leaves.eq_1]
  | fork a b ia ib => rw [leaves.eq_2]; omega

private theorem clade_feature_nonnegative (k : ℕ) (t : Tree) :
    0 ≤ feature (sizeW k) t := by
  induction t with
  | leaf => rw [feature.eq_1]
  | fork a b ia ib =>
      rw [feature.eq_2]
      have hw : 0 ≤ sizeW k (pair (leaves a) (leaves b)) := by
        rw [sizeW]
        split <;> norm_num
      linarith

private theorem positive_clade_of_positive_tree (q : Law) (hq : valid q) (n k : ℕ)
    (t : Tree) (ht : t ∈ trees (n-1)) (hp : 0 < prob q t)
    (hk : 0 < feature (sizeW k) t) :
    0 < clades q n k := by
  rw [clades, mean, avg]
  have hm := List.mem_map_of_mem (f := fun u => prob q u * feature (sizeW k) u) ht
  apply lt_of_lt_of_le (mul_pos hp hk)
  apply List.single_le_sum _ _ hm
  intro x hx
  obtain ⟨u, _, rfl⟩ := List.mem_map.mp hx
  exact mul_nonneg (probability_nonnegative q hq u) (clade_feature_nonnegative k u)

private theorem feature_of_supported_potential (q : Law) (hq : valid q) (n : ℕ)
    (f : Weight) (h : ℕ → ℝ) (h₁ : h 1 = 0)
    (hf : ∀ a b, supported q n a b → f (a,b) = h (a+b) - h a - h b)
    (t : Tree) (hle : leaves t ≤ n) (hp : 0 < prob q t)
    (hk : ∀ k, 0 < feature (sizeW k) t → 0 < clades q n k) :
    feature f t = h (leaves t) := by
  induction t with
  | leaf => simp [feature.eq_1, leaves.eq_1, h₁]
  | fork a b ia ib =>
    let ka := leaves a
    let kb := leaves b
    have hle' : ka+kb ≤ n := hle
    have pa : 1 ≤ ka := leaves_positive a
    have pb : 1 ≤ kb := leaves_positive b
    have hpa := probability_nonnegative q hq a
    have hpb := probability_nonnegative q hq b
    have hq0 := hq.1 (ka+kb) ka
    have hp' : 0 < q (ka+kb) ka * prob q a * prob q b := by simpa only [prob.eq_2] using hp
    have positiveFactors : 0 < q (ka+kb) ka ∧ 0 < prob q a ∧ 0 < prob q b := by
      constructor
      · by_contra! h
        rw [le_antisymm h hq0, zero_mul, zero_mul] at hp'
        exact lt_irrefl _ hp'
      · constructor
        · by_contra! h
          rw [le_antisymm h hpa, mul_zero, zero_mul] at hp'
          exact lt_irrefl _ hp'
        · by_contra! h
          rw [le_antisymm h hpb, mul_zero] at hp'
          exact lt_irrefl _ hp'
    have hroot (k : ℕ) : 0 ≤ sizeW k (pair ka kb) := by
      rw [sizeW]
      split <;> norm_num
    have childA : feature f a = h ka := by
      apply ia (by omega) positiveFactors.2.1
      intro k hpos
      apply hk k
      rw [feature.eq_2]
      linarith [hroot k, clade_feature_nonnegative k b]
    have childB : feature f b = h kb := by
      apply ib (by omega) positiveFactors.2.2
      intro k hpos
      apply hk k
      rw [feature.eq_2]
      linarith [hroot k, clade_feature_nonnegative k a]
    have hs : min ka kb + max ka kb = ka + kb := by omega
    have hcl : 0 < clades q n (ka+kb) := by
      apply hk
      rw [feature.eq_2]
      change 0 < sizeW (ka+kb) (pair ka kb) +
        feature (sizeW (ka+kb)) a + feature (sizeW (ka+kb)) b
      have hcount : sizeW (ka+kb) (pair ka kb) = 1 := by simp [sizeW, pair, hs]
      linarith [clade_feature_nonnegative (ka+kb) a, clade_feature_nonnegative (ka+kb) b]
    have hqpos : 0 < unordered q (min ka kb) (max ka kb) := by
      by_cases hab : ka ≤ kb
      · simp only [min_eq_left hab, max_eq_right hab, unordered, ite_eq_left hab]
        split <;> linarith [positiveFactors.1, hq.1 (ka+kb) kb]
      · have hba : kb < ka := by omega
        simp only [min_eq_right hba.le, max_eq_left hba.le, unordered, ite_eq_left hba.le,
          ite_eq_left hba, Nat.add_comm kb ka]
        linarith [positiveFactors.1, hq.1 (ka+kb) kb]
    have hsupport : supported q n (min ka kb) (max ka kb) := by
      exact ⟨by omega, by omega, by omega, by rwa [hs], hqpos⟩
    have hfork := hf _ _ hsupport
    rw [feature.eq_2, childA, childB, leaves.eq_2]
    change f (min ka kb, max ka kb) + h ka + h kb = h (ka+kb)
    rw [hfork, hs]
    by_cases hab : ka ≤ kb
    · simp only [min_eq_left hab, max_eq_right hab]
      ring
    · have hba : kb ≤ ka := by omega
      simp only [min_eq_right hba, max_eq_left hba]
      ring

private theorem average_eq_of_positive_constant (q : Law) (hq : valid q) (n : ℕ)
    (f : Tree → ℝ) (r : ℝ) (hf : ∀ t ∈ trees (n-1), 0 < prob q t → f t = r) :
    avg q n f = r := by
  rw [avg]
  calc
    _ = ((trees (n-1)).map fun t => prob q t * r).sum := by
      congr 1
      apply List.map_congr_left
      intro t ht
      by_cases hp : 0 < prob q t
      · rw [hf t ht hp]
      · have hz := le_antisymm (le_of_not_gt hp) (probability_nonnegative q hq t)
        rw [hz, zero_mul, zero_mul]
    _ = r := by rw [List.sum_map_mul_right, probability_sum_eq_one q hq, one_mul]

/-- A size potential on supported daughter types has zero covariance with every split weight. -/
theorem covariance_of_supported_potential (q : Law) (hq : valid q) (n : ℕ) (hn : 1 ≤ n)
    (f g : Weight) (h : ℕ → ℝ) (h₁ : h 1 = 0)
    (hf : ∀ a b, supported q n a b → f (a,b) = h (a+b) - h a - h b) :
    cov q n f g = 0 := by
  have hfeature (t : Tree) (ht : t ∈ trees (n-1)) (hp : 0 < prob q t) :
      feature f t = h n := by
    have hleaves : leaves t = n := (leaves_eq_of_mem_trees ht).trans (Nat.sub_add_cancel hn)
    rw [← hleaves]
    exact feature_of_supported_potential q hq n f h h₁ hf t hleaves.le hp
      (fun k hk => positive_clade_of_positive_tree q hq n k t ht hp hk)
  have hcross : avg q n (fun t => feature f t * feature g t) = h n * mean q g n := by
    rw [avg, mean, avg, ← List.sum_map_mul_left]
    congr 1
    apply List.map_congr_left
    intro t ht
    by_cases hp : 0 < prob q t
    · rw [hfeature t ht hp]
      ring
    · have hz := le_antisymm (le_of_not_gt hp) (probability_nonnegative q hq t)
      rw [hz, zero_mul, zero_mul, mul_zero]
  have hmean : mean q f n = h n := average_eq_of_positive_constant q hq n _ (h n) hfeature
  rw [cov, hcross, hmean]
  exact sub_self _

/-- Every ordered full binary tree occurs at its leaf-count index. -/
theorem mem_trees_of_leaves (t : Tree) : t ∈ trees (leaves t - 1) := by
  induction t with
  | leaf => simp [leaves.eq_1, trees.eq_1]
  | fork a b ia ib =>
    have ha := leaves_positive a
    have hb := leaves_positive b
    let m := leaves a + leaves b - 2
    let i : Fin (m+1) := ⟨leaves a - 1, by dsimp [m]; omega⟩
    have hm : leaves (.fork a b) - 1 = m + 1 := by
      simp only [leaves.eq_2, m]
      omega
    have hi : m - i.val = leaves b - 1 := by dsimp [m, i]; omega
    rw [hm, trees.eq_2, List.mem_flatMap]
    refine ⟨i, List.mem_finRange i, List.mem_flatMap.mpr ?_⟩
    refine ⟨a, ia, List.mem_map.mpr ?_⟩
    exact ⟨b, hi ▸ ib, rfl⟩

/-- The plane enumeration has no repeated tree. -/
theorem trees_nodup (m : ℕ) : (trees m).Nodup := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    cases m with
    | zero => simp [trees.eq_1]
    | succ m =>
      rw [trees.eq_2, List.nodup_flatMap]
      constructor
      · intro i _
        have hit := i.isLt
        rw [List.nodup_flatMap]
        constructor
        · intro a _
          exact List.Nodup.map (fun b c h => Tree.fork.inj h |>.2)
            (ih (m-i.val) (by omega))
        · apply List.Pairwise.imp_of_mem _ (ih i.val (by omega))
          intro a _ b _ hneq
          apply List.disjoint_left.mpr
          intro t hta htb
          obtain ⟨ta, _, rfl⟩ := List.mem_map.mp hta
          obtain ⟨tb, _, heq⟩ := List.mem_map.mp htb
          exact hneq (Tree.fork.inj heq |>.1.symm)
      · apply List.Pairwise.imp_of_mem _ (List.nodup_finRange (m+1))
        intro i _ j _ hij
        apply List.disjoint_left.mpr
        intro t hti htj
        obtain ⟨a, ha, hta⟩ := List.mem_flatMap.mp hti
        obtain ⟨b, hb, htb⟩ := List.mem_flatMap.mp htj
        obtain ⟨ta, _, rfl⟩ := List.mem_map.mp hta
        obtain ⟨tb, _, heq⟩ := List.mem_map.mp htb
        have heq' := Tree.fork.inj heq |>.1
        have heleaves := congrArg leaves heq'
        rw [leaves_eq_of_mem_trees ha, leaves_eq_of_mem_trees hb] at heleaves
        exact hij (Fin.ext (by omega))

private theorem catalan_shapes_succ (n : ℕ) : catalanShapes (n+1) = catalan n := by
  simp [catalanShapes, catalan_eq_centralBinom_div, Nat.centralBinom, two_mul]

private theorem catalan_positive (n : ℕ) : 0 < catalan n := by
  induction n with
  | zero => simp [catalan_zero]
  | succ m ih =>
    rw [catalan_succ]
    have hs : catalan (0 : Fin (m+1)) * catalan (m - (0 : Fin (m+1)).val) ≤
        ∑ i : Fin (m+1), catalan i * catalan (m-i) :=
      Finset.single_le_sum (f := fun i : Fin (m+1) => catalan i * catalan (m-i))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ (0 : Fin (m+1)))
    exact ih.trans_le (by simpa [catalan_zero] using hs)

private theorem catalan_shapes_positive {n : ℕ} (hn : 1 ≤ n) : 0 < (catalanShapes n : ℝ) := by
  cases n with
  | zero => omega
  | succ n => exact_mod_cast (catalan_shapes_succ n).symm ▸ catalan_positive n

/-- The Catalan ordered split probabilities are a valid branching law. -/
theorem pda_valid : valid pda := by
  refine ⟨?_, ?_, ?_⟩
  · intro k i
    rw [pda]
    split <;> positivity
  · intro k i hi
    rw [pda]
    split <;> rename_i h
    · have := h.1
      have := h.2
      omega
    · rfl
  · intro k hk
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m + 2 := ⟨k-2, by omega⟩
    have hn : m+2-1 = m+1 := by omega
    rw [Finset.sum_Ico_eq_sum_range, hn]
    calc
      _ = ∑ i : Fin (m+1), pda (m+2) (i.val+1) := by
        rw [Fin.sum_univ_eq_sum_range (fun i => pda (m+2) (i+1)) (m+1)]
        exact Finset.sum_congr rfl (fun i _ => congrArg (pda (m+2)) (Nat.add_comm 1 i))
      _ = (∑ i : Fin (m+1), ((catalan i : ℕ) : ℝ) * (catalan (m-i) : ℝ)) /
          (catalan (m+1) : ℝ) := by
        rw [Finset.sum_div]
        apply Finset.sum_congr rfl
        intro i _
        have hi := i.isLt
        have he : m+2-(i.val+1) = (m-i.val)+1 := by omega
        rw [pda, ite_eq_left (show 1 ≤ i.val+1 ∧ i.val+1 < m+2 by omega), he]
        simp only [catalan_shapes_succ]
      _ = 1 := by
        have hsum : (catalan (m+1) : ℝ) =
            ∑ i : Fin (m+1), (catalan i : ℝ) * (catalan (m-i) : ℝ) := by
          rw [catalan_succ, Nat.cast_sum]
          simp only [Nat.cast_mul]
        rw [← hsum]
        exact div_self (by exact_mod_cast (catalan_positive (m+1)).ne')

/-- Each plane shape has the same probability under the Catalan split law. -/
theorem pda_probability (t : Tree) :
    prob pda t = (catalanShapes (leaves t) : ℝ)⁻¹ := by
  induction t with
  | leaf => simp [prob.eq_1, leaves.eq_1, catalanShapes]
  | fork a b ia ib =>
    have ha := leaves_positive a
    have hb := leaves_positive b
    have hb' : leaves a + leaves b - leaves a = leaves b := by omega
    rw [prob.eq_2, leaves.eq_2, ia, ib, pda,
      ite_eq_left (show 1 ≤ leaves a ∧ leaves a < leaves a + leaves b by omega), hb']
    field_simp [ (catalan_shapes_positive ha).ne', (catalan_shapes_positive hb).ne',
      (catalan_shapes_positive (show 1 ≤ leaves a + leaves b by omega)).ne']

/-- The number of plane trees of a fixed leaf size is the corresponding Catalan number. -/
theorem trees_length (m : ℕ) : (trees m).length = catalanShapes (m+1) := by
  have hsum := probability_sum_eq_one pda pda_valid m
  have hmap : (trees m).map (prob pda) =
      (trees m).map (fun _ => (catalanShapes (m+1) : ℝ)⁻¹) := by
    apply List.map_congr_left
    intro t ht
    rw [pda_probability, leaves_eq_of_mem_trees ht]
  rw [hmap] at hsum
  simp only [List.map_const', List.sum_replicate, nsmul_eq_mul] at hsum
  have hpos := catalan_shapes_positive (n := m+1) (by omega)
  rw [← div_eq_mul_inv] at hsum
  have heq := (div_eq_iff hpos.ne').mp hsum
  rw [one_mul] at heq
  exact_mod_cast heq

end ModelCov
