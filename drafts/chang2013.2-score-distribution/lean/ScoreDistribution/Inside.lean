import ScoreDistribution.Bridge

namespace ScoreDistribution
open scoped BigOperators

@[simp] theorem mem_splits (C A : Finset ℕ) :
    A ∈ splits C ↔ A ⊆ C ∧ A.Nonempty ∧ (C \ A).Nonempty ∧ A.min < (C \ A).min := by
  simp [splits]

theorem canonical_wellFormed (t : Tree) (ht : Canonical t) : WellFormed t := by
  induction t with
  | leaf a => trivial
  | fork l r ihl ihr => exact ⟨ihl ht.1, ihr ht.2.1, ht.2.2.1⟩

theorem canonical_height_lt (t : Tree) (ht : Canonical t) : height t < (leaves t).card := by
  induction t with
  | leaf a => simp [height, leaves]
  | fork l r ihl ihr =>
      have hL := ihl ht.1
      have hR := ihr ht.2.1
      have hcard := Finset.card_union_of_disjoint ht.2.2.1
      have hnL := Finset.card_pos.mpr (leaves_nonempty l)
      have hnR := Finset.card_pos.mpr (leaves_nonempty r)
      simp only [height, leaves, hcard]
      omega

/-- The finite construction contains only valid canonically oriented trees on C. -/
theorem trees_sound (k : ℕ) (C : Finset ℕ) (t : Tree) (ht : t ∈ trees k C) :
    Canonical t ∧ leaves t = C ∧ height t ≤ k := by
  induction k generalizing C t with
  | zero =>
      by_cases hC : C.card = 1
      · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hC
        have heq : t = .leaf a := by simpa [trees] using ht
        subst t
        simp [leaves, Canonical, height]
      · simp [trees, hC] at ht
  | succ k ih =>
      by_cases hC : C.card = 1
      · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hC
        have heq : t = .leaf a := by simpa [trees] using ht
        subst t
        simp [leaves, Canonical, height]
      · simp only [trees, if_neg hC, Finset.mem_biUnion] at ht
        obtain ⟨A, hA, ht⟩ := ht
        obtain ⟨⟨l, r⟩, hp, rfl⟩ := Finset.mem_image.mp ht
        obtain ⟨hl, hr⟩ := Finset.mem_product.mp hp
        obtain ⟨hcl, hll, hhl⟩ := ih A l hl
        obtain ⟨hcr, hlr, hhr⟩ := ih (C \ A) r hr
        obtain ⟨hAC, hAn, hBn, hm⟩ := (mem_splits C A).mp hA
        have hd : Disjoint A (C \ A) := by
          apply Finset.disjoint_left.mpr
          intro a ha hb
          exact (Finset.mem_sdiff.mp hb).2 ha
        have hu : A ∪ (C \ A) = C := Finset.union_sdiff_of_subset hAC
        refine ⟨?_, ?_, ?_⟩
        · exact ⟨hcl, hcr, by simpa [hll, hlr] using hd, by simpa [hll, hlr] using hm⟩
        · simpa [leaves, hll, hlr] using hu
        · simp only [height]
          omega

/-- Every canonical tree is generated once sufficient height fuel is supplied. -/
theorem trees_complete (t : Tree) (ht : Canonical t) (k : ℕ) (hk : height t ≤ k) :
    t ∈ trees k (leaves t) := by
  induction t generalizing k with
  | leaf a => cases k <;> simp [trees, leaves]
  | fork l r ihl ihr =>
      obtain ⟨hcl, hcr, hd, hm⟩ := ht
      cases k with
      | zero => simp [height] at hk
      | succ k =>
          have hL : height l ≤ k := by simp only [height] at hk; omega
          have hR : height r ≤ k := by simp only [height] at hk; omega
          have hcard : (leaves l ∪ leaves r).card ≠ 1 := by
            rw [Finset.card_union_of_disjoint hd]
            have hnL := Finset.card_pos.mpr (leaves_nonempty l)
            have hnR := Finset.card_pos.mpr (leaves_nonempty r)
            omega
          have hdiff : (leaves l ∪ leaves r) \ leaves l = leaves r := by
            ext a
            simp only [Finset.mem_sdiff, Finset.mem_union]
            have hx := Finset.disjoint_left.mp hd
            aesop
          have hsplit : leaves l ∈ splits (leaves l ∪ leaves r) := by
            rw [mem_splits, hdiff]
            exact ⟨Finset.subset_union_left, leaves_nonempty l, leaves_nonempty r, hm⟩
          change Tree.fork l r ∈ trees (k + 1) (leaves l ∪ leaves r)
          rw [trees, if_neg hcard, Finset.mem_biUnion]
          refine ⟨leaves l, hsplit, ?_⟩
          apply Finset.mem_image.mpr
          refine ⟨(l, r), ?_, rfl⟩
          apply Finset.mem_product.mpr
          exact ⟨ihl hcl k hL, by simpa [hdiff] using ihr hcr k hR⟩

/-- No arbitrary bound on taxon count: fuel |C| includes every tree on C. -/
theorem all_species_trees (C : Finset ℕ) (t : Tree) :
    t ∈ trees C.card C ↔ Canonical t ∧ leaves t = C := by
  constructor
  · intro h
    exact ⟨(trees_sound C.card C t h).1, (trees_sound C.card C t h).2.1⟩
  · rintro ⟨ht, rfl⟩
    exact trees_complete t ht (leaves t).card (Nat.le_of_lt (canonical_height_lt t ht))

/-- The height bound is only an implementation of a finite set, not a size restriction. -/
theorem trees_stable (C : Finset ℕ) (k : ℕ) (hk : C.card ≤ k) :
    trees k C = trees C.card C := by
  ext t
  rw [all_species_trees]
  constructor
  · intro ht
    exact ⟨(trees_sound k C t ht).1, (trees_sound k C t ht).2.1⟩
  · rintro ⟨ht, heq⟩
    have hh : height t ≤ k := by
      have hn := canonical_height_lt t ht
      rw [heq] at hn
      omega
    simpa [heq] using trees_complete t ht k hh

theorem branches_disjoint (k : ℕ) (C A B : Finset ℕ) (hAB : A ≠ B) :
    Disjoint
      (((trees k A).product (trees k (C \ A))).image fun p => Tree.fork p.1 p.2)
      (((trees k B).product (trees k (C \ B))).image fun p => Tree.fork p.1 p.2) := by
  apply Finset.disjoint_left.mpr
  intro t hA hB
  obtain ⟨p, hp, hpT⟩ := Finset.mem_image.mp hA
  obtain ⟨q, hq, hqT⟩ := Finset.mem_image.mp hB
  have hpL := (trees_sound k A p.1 (Finset.mem_product.mp hp).1).2.1
  have hqL := (trees_sound k B q.1 (Finset.mem_product.mp hq).1).2.1
  have heq : p.1 = q.1 := (Tree.fork.inj (hpT.trans hqT.symm)).1
  exact hAB (hpL.symm.trans ((congrArg leaves heq).trans hqL))

theorem sum_branch {R : Type*} [CommSemiring R] (tip : ℕ → R)
    (join : Finset ℕ → Finset ℕ → R) (k : ℕ) (A B : Finset ℕ) :
    (∑ t ∈ (((trees k A).product (trees k B)).image fun p => Tree.fork p.1 p.2),
      treeWeight tip join t) =
      join A B * (∑ l ∈ trees k A, treeWeight tip join l) *
        (∑ r ∈ trees k B, treeWeight tip join r) := by
  rw [Finset.sum_image]
  · rw [Finset.product_eq_sprod, Finset.sum_product]
    calc
      (∑ l ∈ trees k A, ∑ r ∈ trees k B, treeWeight tip join (.fork l r)) =
          ∑ l ∈ trees k A, ∑ r ∈ trees k B,
            join A B * treeWeight tip join l * treeWeight tip join r := by
              apply Finset.sum_congr rfl
              intro l hl
              apply Finset.sum_congr rfl
              intro r hr
              simp [treeWeight, (trees_sound k A l hl).2.1,
                (trees_sound k B r hr).2.1]
      _ = join A B * (∑ l ∈ trees k A, treeWeight tip join l) *
          (∑ r ∈ trees k B, treeWeight tip join r) := by
            simp_rw [Finset.mul_sum, Finset.sum_mul]
            rw [Finset.sum_comm]
  · intro p _ q _ hpq
    exact Prod.ext (Tree.fork.inj hpq).1 (Tree.fork.inj hpq).2

/-- The inside recurrence is the exact weighted sum over the finite tree family. -/
theorem inside_eq_sum {R : Type*} [CommSemiring R] (tip : ℕ → R)
    (join : Finset ℕ → Finset ℕ → R) (k : ℕ) (C : Finset ℕ) :
    inside tip join k C = ∑ t ∈ trees k C, treeWeight tip join t := by
  induction k generalizing C with
  | zero =>
      by_cases hC : C.card = 1
      · simp only [inside, trees, if_pos hC]
        rw [Finset.sum_image]
        · rfl
        · intro a _ b _ hab
          exact Tree.leaf.inj hab
      · simp [inside, trees, hC]
  | succ k ih =>
      by_cases hC : C.card = 1
      · simp only [inside, trees, if_pos hC]
        rw [Finset.sum_image]
        · rfl
        · intro a _ b _ hab
          exact Tree.leaf.inj hab
      · simp only [inside, trees, if_neg hC]
        rw [Finset.sum_biUnion]
        · apply Finset.sum_congr rfl
          intro A hA
          rw [sum_branch, ih A, ih (C \ A)]
        · intro A _ B _ hAB
          exact branches_disjoint k C A B hAB

theorem inside_stable {R : Type*} [CommSemiring R] (tip : ℕ → R)
    (join : Finset ℕ → Finset ℕ → R) (C : Finset ℕ) (k : ℕ) (hk : C.card ≤ k) :
    inside tip join k C = inside tip join C.card C := by
  rw [inside_eq_sum, inside_eq_sum, trees_stable C k hk]

/-- The memoized, fuel-free subset recurrence used in the executable algorithm. -/
theorem subset_recurrence {R : Type*} [CommSemiring R] (tip : ℕ → R)
    (join : Finset ℕ → Finset ℕ → R) (C : Finset ℕ) (hC : C.Nonempty)
    (hsize : C.card ≠ 1) :
    inside tip join C.card C =
      ∑ A ∈ splits C, join A (C \ A) * inside tip join A.card A *
        inside tip join (C \ A).card (C \ A) := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Finset.card_pos.mpr hC))
  conv_lhs => rw [hk]
  simp only [inside, if_neg hsize]
  apply Finset.sum_congr rfl
  intro A hA
  obtain ⟨hAC, hnA, hnB, _⟩ := (mem_splits C A).mp hA
  have hcount := Finset.card_sdiff_of_subset hAC
  have hle := Finset.card_le_card hAC
  have hposA := Finset.card_pos.mpr hnA
  have hposB := Finset.card_pos.mpr hnB
  have hkA : A.card ≤ k := by omega
  have hkB : (C \ A).card ≤ k := by omega
  rw [inside_stable tip join A k hkA, inside_stable tip join (C \ A) k hkB]

theorem weight_monomial {R : Type*} [CommSemiring R] (F : Profile) (x y : R) (t : Tree) :
    treeWeight (tipWeight F x) (joinWeight F x y) t = x ^ (score F t).1 * y ^ (score F t).2 := by
  induction t with
  | leaf a => simp [treeWeight, tipWeight, score]
  | fork l r ihl ihr =>
      simp [treeWeight, joinWeight, score, ihl, ihr, pow_add,
        mul_assoc, mul_left_comm, mul_comm]

/-- Evaluating at two polynomial variables gives the complete joint histogram. -/
theorem distribution_correct {R : Type*} [CommSemiring R] (F : Profile)
    (C : Finset ℕ) (x y : R) :
    inside (tipWeight F x) (joinWeight F x y) C.card C =
      ∑ t ∈ trees C.card C, x ^ (score F t).1 * y ^ (score F t).2 := by
  rw [inside_eq_sum]
  apply Finset.sum_congr rfl
  intro t ht
  exact weight_monomial F x y t

/-- Main theorem: the exponents are the standard LCA costs, not proxy scores. -/
theorem distribution_lca {R : Type*} [CommSemiring R] (F : Profile)
    (hF : ValidProfile F) (C : Finset ℕ) (hC : Present F C) (x y : R) :
    inside (tipWeight F x) (joinWeight F x y) C.card C =
      ∑ t ∈ trees C.card C,
        x ^ ((F.map (lcaDup t)).sum).toNat * y ^ ((F.map (lcaLoss t)).sum).toNat := by
  rw [distribution_correct]
  apply Finset.sum_congr rfl
  intro t ht
  obtain ⟨hcanon, hleaves, _⟩ := trees_sound C.card C t ht
  have hpresent : Present F (leaves t) := by simpa [hleaves] using hC
  obtain ⟨hd, hl⟩ := score_lca t (canonical_wellFormed t hcanon) F hF hpresent
  have hd' := congrArg Int.toNat hd
  have hl' := congrArg Int.toNat hl
  simpa only [Int.toNat_natCast] using congrArg₂ (fun a b => x ^ a * y ^ b) hd' hl'

/-- The main distribution identity specialized to actual multicopy gene forests. -/
theorem forest_distribution {R : Type*} [CommSemiring R] (genes : List Tree)
    (C : Finset ℕ) (h : ∀ g ∈ genes, leaves g ⊆ C) (x y : R) :
    inside (tipWeight (geneProfile genes) x) (joinWeight (geneProfile genes) x y) C.card C =
      ∑ t ∈ trees C.card C,
        x ^ (((geneProfile genes).map (lcaDup t)).sum).toNat *
        y ^ (((geneProfile genes).map (lcaLoss t)).sum).toNat := by
  exact distribution_lca (geneProfile genes) (geneProfile_valid genes) C
    (geneProfile_present genes C h) x y

end ScoreDistribution
