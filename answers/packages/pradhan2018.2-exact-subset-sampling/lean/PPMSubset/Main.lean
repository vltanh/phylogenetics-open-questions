import PPMSubset.Defs

open scoped BigOperators
open Classical

namespace PPMSubset
noncomputable section
variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

@[simp] theorem mem_children (p : α → β) (v : β) (x : α) :
    x ∈ children p v ↔ p x = v := by simp [children]

@[simp] theorem children_partition (p : α → β) : Partition (children p) := by
  intro x
  refine ⟨p x, by simp, ?_⟩
  intro v hv
  simpa [eq_comm] using hv

theorem parentOf_mem (C : Family α β) (h : Partition C) (x : α) :
    x ∈ C (parentOf C h x) := Classical.choose_spec (h x).exists

@[simp] theorem children_parentOf (C : Family α β) (h : Partition C) :
    children (parentOf C h) = C := by
  funext v
  ext x
  constructor
  · intro hx
    have hp := parentOf_mem C h x
    simp only [mem_children] at hx
    simpa [hx] using hp
  · intro hx
    rcases h x with ⟨w, hw, hu⟩
    apply (mem_children _ _ _).mpr
    exact (hu _ (parentOf_mem C h x)).trans (hu _ hx).symm

@[simp] theorem parentOf_children (p : α → β) :
    parentOf (children p) (children_partition p) = p := by
  funext x
  have h := parentOf_mem (children p) (children_partition p) x
  simpa [eq_comm] using h

/-- The child-set decomposition is a genuine bijection, including all side constraints. -/
noncomputable def parentFamilyEquiv (a : β → Finset α → Prop) :
    {p : α → β // FeasibleParent a p} ≃
    {C : Family α β // Admissible a C ∧ Partition C} where
  toFun p := ⟨children p.1, p.2, children_partition p.1⟩
  invFun C := ⟨parentOf C.1 C.2.2, by
    unfold FeasibleParent
    simpa only [children_parentOf] using C.2.1⟩
  left_inv p := by apply Subtype.ext; exact parentOf_children p.1
  right_inv C := by apply Subtype.ext; exact children_parentOf C.1 C.2.2

theorem parent_count_eq_families (a : β → Finset α → Prop) :
    (parentCount a : ℤ) = familyCount a := by
  classical
  unfold parentCount familyCount
  rw [Fintype.card_congr (parentFamilyEquiv a), Fintype.card_subtype]
  rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  simp only [Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]

@[simp] theorem mem_support (C : Family α β) (x : α) :
    x ∈ Support C ↔ ∃ v, x ∈ C v := by simp [Support]

theorem support_subset_iff (C : Family α β) (S : Finset α) :
    Support C ⊆ S ↔ ∀ v, C v ⊆ S := by
  simp only [Finset.subset_iff, mem_support]
  aesop

theorem rank_double_count (C : Family α β) :
    Rank C = ∑ x, (Owners C x).card := by
  classical
  calc
    Rank C = ∑ v : β, ∑ x : α, if x ∈ C v then 1 else 0 := by
      simp [Rank, Finset.sum_boole]
    _ = ∑ x : α, ∑ v : β, if x ∈ C v then 1 else 0 := Finset.sum_comm
    _ = ∑ x, (Owners C x).card := by simp [Owners, Finset.sum_boole]

theorem owner_card_one_iff (C : Family α β) (x : α) :
    (Owners C x).card = 1 ↔ ∃! v, x ∈ C v := by
  classical
  rw [Finset.card_eq_one]
  constructor
  · rintro ⟨v, hv⟩
    refine ⟨v, ?_, ?_⟩
    · have := Finset.mem_singleton_self v
      rw [← hv] at this
      simpa [Owners] using this
    · intro w hw
      have : w ∈ Owners C x := by simp [Owners, hw]
      rw [hv] at this
      simpa using this
  · rintro ⟨v, hv, hu⟩
    refine ⟨v, ?_⟩
    ext w
    simp only [Owners, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton]
    exact ⟨fun hw => hu w hw, fun hw => hw ▸ hv⟩

/-- Covering n labels with total rank n rules out every repeated owner. -/
theorem partition_iff_cover_rank (C : Family α β) :
    Partition C ↔ Support C = Finset.univ ∧ Rank C = Fintype.card α := by
  classical
  constructor
  · intro h
    constructor
    · ext x; simp only [mem_support, Finset.mem_univ, iff_true]
      exact (h x).exists
    · rw [rank_double_count]
      have hs : ∀ x, (Owners C x).card = 1 := fun x => (owner_card_one_iff C x).mpr (h x)
      simp [hs]
  · rintro ⟨hc, hr⟩ x
    apply (owner_card_one_iff C x).mp
    have hlo : ∀ y, 1 ≤ (Owners C y).card := by
      intro y
      have hy : y ∈ Support C := by rw [hc]; simp
      rcases (mem_support C y).mp hy with ⟨v, hv⟩
      exact Finset.one_le_card.mpr ⟨v, by simp [Owners, hv]⟩
    by_contra hne
    have hbig : 2 ≤ (Owners C x).card := by have := hlo x; omega
    have hsum : Fintype.card α + 1 ≤ ∑ y, (Owners C y).card := by
      calc
        Fintype.card α + 1 = ∑ y : α, (1 + if y = x then 1 else 0) := by
          simp [Finset.sum_add_distrib]
        _ ≤ ∑ y, (Owners C y).card := by
          apply Finset.sum_le_sum
          intro y hy
          by_cases h : y = x
          · simpa [h] using hbig
          · simpa [h] using hlo y
    rw [← rank_double_count, hr] at hsum
    omega

/-- Ordinary polynomial multiplication encodes ranks of local child-set choices. -/
theorem prod_monomial_one (s : Finset β) (k : β → ℕ) :
    (∏ v ∈ s, Polynomial.monomial (k v) (1 : ℤ)) =
      Polynomial.monomial (∑ v ∈ s, k v) 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert v s hv ih =>
    simp only [Finset.prod_insert hv, Finset.sum_insert hv, ih,
      Polynomial.monomial_mul_monomial, one_mul]

/-- Expanded coefficient identity; no independence assumption is imposed. -/
theorem ranked_product_expansion (a : β → Finset α → Prop) (S : Finset α) :
    rankedProduct a S =
      ∑ C : Family α β,
        if Admissible a C ∧ Rank C = Fintype.card α ∧ Support C ⊆ S then 1 else 0 := by
  classical
  unfold rankedProduct localPoly
  rw [Fintype.prod_sum]
  rw [Polynomial.finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro C hC
  by_cases hall : ∀ v, a v (C v) ∧ C v ⊆ S
  · have ha : Admissible a C := fun v => (hall v).1
    have hs : Support C ⊆ S := (support_subset_iff C S).mpr (fun v => (hall v).2)
    simp only [if_pos (hall _)]
    rw [prod_monomial_one]
    simp [ha, hs, Rank, Polynomial.coeff_monomial, Finsupp.single_apply, eq_comm]
  · obtain ⟨v, hv⟩ := not_forall.mp hall
    have hz : (∏ v : β, if a v (C v) ∧ C v ⊆ S then
        Polynomial.monomial (C v).card (1 : ℤ) else 0) = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_univ v)
      exact if_neg hv
    rw [hz]
    have hnot : ¬(Admissible a C ∧ Rank C = Fintype.card α ∧ Support C ⊆ S) := by
      rintro ⟨ha, _, hs⟩
      apply hall
      exact fun v => ⟨ha v, (support_subset_iff C S).mp hs v⟩
    simp [hnot]

/-- The Boolean-lattice cancellation, including the empty ground set. -/
theorem alternating_powerset (S : Finset α) :
    ∑ D ∈ S.powerset, (-1 : ℤ) ^ D.card = if S = ∅ then 1 else 0 := by
  classical
  have h := Finset.sum_pow_mul_eq_add_pow (-1 : ℤ) 1 S
  simp only [one_pow, mul_one, neg_add_cancel] at h
  rw [h]
  by_cases hs : S = ∅
  · simp [hs]
  · have hn : S.card ≠ 0 := Finset.card_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr hs)
    simp [hs, zero_pow hn]

/-- Sum over sets of labels missing from a plan. -/
theorem avoid_sum (S : Finset α) :
    (∑ D : Finset α, if Disjoint D S then (-1 : ℤ) ^ D.card else 0) =
      if S = Finset.univ then 1 else 0 := by
  classical
  have hfilter : (Finset.univ : Finset (Finset α)).filter (fun D => Disjoint D S) =
      (Finset.univ \ S).powerset := by
    ext D
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powerset]
    constructor
    · intro h x hx
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ x,
        fun hxs => Finset.disjoint_left.mp h hx hxs⟩
    · intro h
      apply Finset.disjoint_left.mpr
      intro x hx hxs
      exact (Finset.mem_sdiff.mp (h hx)).2 hxs
  rw [← Finset.sum_filter, hfilter, alternating_powerset]
  have hiff : Finset.univ \ S = ∅ ↔ S = (Finset.univ : Finset α) := by
    constructor
    · intro h
      apply Finset.eq_univ_of_forall
      intro x
      by_contra hx
      have : x ∈ Finset.univ \ S := by simp [hx]
      simpa [h] using this
    · intro h; simp [h]
  simp only [hiff]

/-- The full inclusion-exclusion count, for arbitrary local admissibility tests. -/
theorem family_count_mobius (a : β → Finset α → Prop) :
    familyCount a = mobiusCount a := by
  classical
  unfold mobiusCount
  simp_rw [ranked_product_expansion, Finset.mul_sum]
  rw [Finset.sum_comm]
  unfold familyCount
  apply Finset.sum_congr rfl
  intro C hC
  have hdis : ∀ D : Finset α, Support C ⊆ Finset.univ \ D ↔ Disjoint D (Support C) := by
    intro D
    constructor
    · intro h
      apply Finset.disjoint_left.mpr
      intro x hx hc
      exact (Finset.mem_sdiff.mp (h hc)).2 hx
    · intro h x hx
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ x,
        fun hd => Finset.disjoint_left.mp h hd hx⟩
  by_cases ha : Admissible a C
  · by_cases hr : Rank C = Fintype.card α
    · simp only [ha, hr, true_and, hdis, mul_ite, mul_one, mul_zero]
      rw [avoid_sum (Support C)]
      have hp := partition_iff_cover_rank C
      simp only [hr, and_true] at hp
      simp [ha, hp]
    · have hp : ¬Partition C := by
        intro h; exact hr ((partition_iff_cover_rank C).mp h).2
      simp [ha, hr, hp]
  · simp [ha]

theorem parent_count_mobius (a : β → Finset α → Prop) :
    (parentCount a : ℤ) = mobiusCount a :=
  (parent_count_eq_families a).trans (family_count_mobius a)

/-- Strict topological decrease proves actual root reachability. -/
theorem ranked_rooted {n : ℕ} (p : Fin n → Fin (n + 1)) (h : Ranked n p) :
    Rooted n p := by
  intro v hv
  induction v using Nat.strong_induction_on with
  | ind v ih =>
    by_cases hz : v = 0
    · exact ⟨0, by simp [hz]⟩
    · have hvpos : 0 < v := Nat.pos_of_ne_zero hz
      have hstep : parentStep n p v < v := by
        unfold parentStep
        rw [dif_pos (show 0 < v ∧ v ≤ n from ⟨hvpos, hv⟩)]
        refine lt_of_le_of_lt (h ⟨v - 1, by omega⟩) ?_
        change v - 1 < v
        omega
      obtain ⟨k, hk⟩ := ih _ hstep (by omega)
      refine ⟨k + 1, ?_⟩
      simpa only [Function.iterate_succ_apply] using hk

theorem ppm_feasible_ranked {n : ℕ} {σ : Type*}
    (f : Fin (n + 1) → σ → ℚ) (p : Fin n → Fin (n + 1))
    (h : FeasibleParent (ppmLocal f) p) : Ranked n p := by
  intro x
  exact (h (p x)).1 x (by simp)

theorem ppm_feasible_rooted {n : ℕ} {σ : Type*}
    (f : Fin (n + 1) → σ → ℚ) (p : Fin n → Fin (n + 1))
    (h : FeasibleParent (ppmLocal f) p) : Rooted n p :=
  ranked_rooted p (ppm_feasible_ranked f p h)

/-- Parent and child-set descriptions have exactly the original sum inequalities. -/
theorem ppm_sum_condition {n : ℕ} {σ : Type*}
    (f : Fin (n + 1) → σ → ℚ) (p : Fin n → Fin (n + 1))
    (h : FeasibleParent (ppmLocal f) p) (v : Fin (n + 1)) (s : σ) :
    ∑ x ∈ children p v, f x.succ s ≤ f v s := (h v).2 s

/-- Nonnegative clone abundance is equivalent to the local sum condition. -/
theorem abundance_nonnegative_iff {n : ℕ} {σ : Type*}
    (f : Fin (n + 1) → σ → ℚ) (p : Fin n → Fin (n + 1)) (v : Fin (n + 1)) :
    (∀ s, 0 ≤ f v s - ∑ x ∈ children p v, f x.succ s) ↔
      sumCondition f v (children p v) := by
  simp only [sumCondition, sub_nonneg]

/-- Conditional counts split exactly by the next finite observable. -/
theorem completion_partition {Ω γ : Type*} [Fintype Ω] [Fintype γ]
    [DecidableEq Ω] [DecidableEq γ] (P : Ω → Prop) (g : Ω → γ) :
    completions P = ∑ y : γ, completions (fun w => P w ∧ g w = y) := by
  classical
  simp only [completions, Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro w hw
  by_cases hp : P w <;> simp [hp]

/-- The count ratios telescope along every positive-completion path. -/
theorem path_mass_cons {a b : ℚ} (rest : List ℚ) (hb : b ≠ 0)
    (hrest : pathMass (b :: rest) = 1 / b) :
    pathMass (a :: b :: rest) = 1 / a := by
  simp only [pathMass, hrest]
  calc
    (b / a) * (1 / b) = (b * b⁻¹) * a⁻¹ := by
      simp only [div_eq_mul_inv]
      ring
    _ = 1 / a := by simp [hb]

/-- Every complete positive count-guided path has exactly reciprocal total mass. -/
theorem path_mass_uniform (pre : List ℚ) :
    (∀ x ∈ pre, x ≠ 0) →
      pathMass (pre ++ [1]) = 1 / (pre ++ [1]).head! := by
  induction pre with
  | nil => intro h; norm_num [pathMass]
  | cons a tail ih =>
    intro h
    cases tail with
    | nil => simp [pathMass]
    | cons b rest =>
      have hb : b ≠ 0 := h b (by simp)
      have ht : ∀ x ∈ b :: rest, x ≠ 0 := by
        intro x hx; exact h x (List.mem_cons_of_mem a hx)
      have hi : pathMass (b :: (rest ++ [1])) = 1 / b := by
        simpa using ih ht
      simpa using path_mass_cons (a := a) (b := b) (rest ++ [1]) hb hi

/-- Exact marginal probabilities are conditional counts divided by the total. -/
theorem edge_marginal {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (P E : Ω → Prop) (h : completions P ≠ 0) :
    (completions (fun w => P w ∧ E w) : ℚ) / completions P +
      (completions (fun w => P w ∧ ¬E w) : ℚ) / completions P = 1 := by
  classical
  have hc : completions P = completions (fun w => P w ∧ E w) +
      completions (fun w => P w ∧ ¬E w) := by
    simp only [completions, Finset.card_eq_sum_ones, Finset.sum_filter]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro w hw
    by_cases hp : P w <;> by_cases he : E w <;> simp [hp, he]
  have hq : (completions P : ℚ) ≠ 0 := by exact_mod_cast h
  rw [← add_div]
  have hcast : (completions (fun w => P w ∧ E w) : ℚ) +
      completions (fun w => P w ∧ ¬E w) = completions P := by exact_mod_cast hc.symm
  rw [hcast, div_self hq]

@[simp] theorem prefix_count_zero {n : ℕ} {γ : Type*} [Fintype γ]
    (P : (Fin n → γ) → Prop) (p : Fin n → γ) :
    prefixCount P p 0 = completions P := by
  classical
  simp [prefixCount, completions]

theorem prefix_count_positive {n : ℕ} {γ : Type*} [Fintype γ]
    (P : (Fin n → γ) → Prop) (p : Fin n → γ) (hp : P p) (k : ℕ) :
    0 < prefixCount P p k := by
  classical
  apply Finset.card_pos.mpr
  exact ⟨p, by simp [hp]⟩

@[simp] theorem prefix_count_full {n : ℕ} {γ : Type*} [Fintype γ]
    (P : (Fin n → γ) → Prop) (p : Fin n → γ) (hp : P p) :
    prefixCount P p n = 1 := by
  classical
  have he : (Finset.univ.filter
      (fun q : Fin n → γ => P q ∧ ∀ i, i.val < n → q i = p i)) = {p} := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨hq, hm⟩
      funext i
      exact hm i i.isLt
    · intro hq
      subst q
      exact ⟨hp, fun _ _ => rfl⟩
  unfold prefixCount completions
  convert congrArg Finset.card he using 1
  · congr 2
  · simp

theorem prefix_count_step {n : ℕ} {γ : Type*} [Fintype γ] [DecidableEq γ]
    (P : (Fin n → γ) → Prop) (p : Fin n → γ) (k : Fin n) :
    prefixCount P p k.val = ∑ y : γ,
      completions (fun q => (P q ∧ ∀ i, i.val < k.val → q i = p i) ∧ q k = y) := by
  exact completion_partition (fun q => P q ∧ ∀ i, i.val < k.val → q i = p i)
    (fun q => q k)

/-- The next-pre numerator is exactly the selected next-parent class. -/
theorem prefix_count_next {n : ℕ} {γ : Type*} [Fintype γ]
    (P : (Fin n → γ) → Prop) (p : Fin n → γ) (k : Fin n) :
    prefixCount P p (k.val + 1) =
      completions (fun q => (P q ∧ ∀ i, i.val < k.val → q i = p i) ∧
        q k = p k) := by
  classical
  unfold prefixCount
  congr 1
  funext q
  apply propext
  constructor
  · rintro ⟨hq, hprefix⟩
    exact ⟨⟨hq, fun i hi => hprefix i (by omega)⟩, hprefix k (by omega)⟩
  · rintro ⟨⟨hq, hprefix⟩, hk⟩
    refine ⟨hq, fun i hi => ?_⟩
    by_cases hil : i.val < k.val
    · exact hprefix i hil
    · have hik : i = k := Fin.ext (by omega)
      simpa [hik] using hk

theorem ratio_product (z : ℕ → ℚ) (n : ℕ) (hz : ∀ k, k ≤ n → z k ≠ 0) :
    (∏ k ∈ Finset.range n, z (k + 1) / z k) = z n / z 0 := by
  induction n with
  | zero => simp [hz 0 (by omega)]
  | succ n ih =>
    rw [Finset.prod_range_succ, ih (fun k hk => hz k (by omega))]
    have hn := hz n (by omega)
    calc
      (z n / z 0) * (z (n + 1) / z n) =
          (z n * (z n)⁻¹) * (z (n + 1) / z 0) := by
        simp only [div_eq_mul_inv]
        ring
      _ = z (n + 1) / z 0 := by simp [hn]

/-- Exact uniformity of actual pre-count self-reduction on finite parent maps. -/
theorem self_reduction_uniform {n : ℕ} {γ : Type*} [Fintype γ]
    (P : (Fin n → γ) → Prop) (p : Fin n → γ) (hp : P p) :
    (∏ k ∈ Finset.range n,
      (prefixCount P p (k + 1) : ℚ) / prefixCount P p k) =
      1 / (completions P : ℚ) := by
  have hz : ∀ k, k ≤ n → (prefixCount P p k : ℚ) ≠ 0 := by
    intro k hk
    exact_mod_cast Nat.ne_of_gt (prefix_count_positive P p hp k)
  rw [ratio_product _ _ hz, prefix_count_full P p hp, prefix_count_zero]
  norm_num

/-- Apply the uniformity theorem to the actual constrained PPM parent predicate. -/
theorem ppm_self_reduction_uniform {n : ℕ} {σ : Type*}
    (f : Fin (n + 1) → σ → ℚ) (p : Fin n → Fin (n + 1))
    (hp : FeasibleParent (ppmLocal f) p) :
    (∏ k ∈ Finset.range n,
      (prefixCount (FeasibleParent (ppmLocal f)) p (k + 1) : ℚ) /
        prefixCount (FeasibleParent (ppmLocal f)) p k) =
      1 / (completions (FeasibleParent (ppmLocal f)) : ℚ) :=
  self_reduction_uniform (FeasibleParent (ppmLocal f)) p hp

end
end PPMSubset
