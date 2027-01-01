module

public import LikelihoodMST.Allocation

@[expose] public noncomputable section

namespace LikelihoodMST

section Paths

variable {I E A : Type} [Fintype A] [DecidableEq A] [DecidableEq I] {θ : E → ℝ}

private theorem symmetric_swap (q : ℝ) (a b : A) :
    symmetric q a b = symmetric q b a := by
  simp [symmetric, eq_comm]

private theorem symmetric_column (q : ℝ) (b : A) : ∑ a, symmetric q a b = 1 := by
  have hr : (Fintype.card A : ℝ) ≠ 0 :=
    (Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨b⟩)).ne'
  simp [symmetric, Finset.sum_add_distrib, nsmul_eq_mul, mul_div_cancel₀ _ hr]

private theorem balanced_channels (hθ : ∀ e, 0 ≤ θ e ∧ θ e ≤ 1) :
    Balanced (fun e => symmetric (A := A) (θ e)) := by
  refine ⟨fun e a => ⟨fun b => ?_, ?_⟩, fun e b => symmetric_column _ b⟩
  · unfold symmetric
    refine add_nonneg ?_ (div_nonneg (sub_nonneg.mpr (hθ e).2) (by positivity))
    split
    · exact (hθ e).1
    · exact le_rfl
  · simp_rw [symmetric_swap (θ e) a]
    exact symmetric_column _ a

private theorem apply_channel (q : ℝ) (a : A) (v : A → ℝ) :
    (∑ b, symmetric q a b * v b) = q * v a + (1 - q) / Fintype.card A * ∑ b, v b := by
  simp [symmetric, add_mul, Finset.sum_add_distrib, ite_mul, Finset.mul_sum]

private theorem compose_channels (q z : ℝ) (a b : A) :
    (∑ c, symmetric q a c * symmetric z c b) = symmetric (q * z) a b := by
  rw [apply_channel, symmetric_column, mul_one]
  unfold symmetric
  split <;> ring

private theorem empty_branch {K : E → A → A → ℝ} (hK : Balanced K) (s : Finset I)
    (t : Tree I E) (he : ∀ i ∈ observations t, i ∉ s) (x : I → A) (a : A) :
    msg K x s t a = 1 := by
  induction t generalizing a with
  | here i => simp [msg, he i (by simp [observations])]
  | join t u it iu =>
    rw [observations] at he
    rw [msg, it (fun j hj => he j (Multiset.mem_add.mpr (.inl hj))) a,
      iu (fun j hj => he j (Multiset.mem_add.mpr (.inr hj))) a, one_mul]
  | step e t ih =>
    rw [observations] at he
    simp only [msg, ih he, mul_one, (hK.1 e a).2]

/-- With one retained observation the message is the kernel along its path to the root. -/
private theorem single_path (hθ : ∀ e, 0 ≤ θ e ∧ θ e ≤ 1) (s : Finset I) (i : I)
    (his : i ∈ s) (t : Tree I E) (ht : (observations t).Nodup) (hi : i ∈ observations t)
    (hs : ∀ j ∈ observations t, j ∈ s → j = i) :
    ∃ q, 0 ≤ q ∧ q ≤ 1 ∧ ∀ (x : I → A) (a : A),
      msg (fun e => symmetric (θ e)) x s t a = symmetric q a (x i) := by
  have hK := balanced_channels (A := A) hθ
  induction t with
  | here j =>
    simp only [observations, Multiset.mem_singleton] at hi
    subst j
    refine ⟨1, zero_le_one, le_rfl, fun x a => ?_⟩
    by_cases he : a = x i
    · simp [msg, symmetric, he]
    · simp [msg, symmetric, his, he, Ne.symm he]
  | join t u it iu =>
    rw [observations, Multiset.nodup_add] at ht
    rw [observations, Multiset.mem_add] at hi
    rw [observations] at hs
    have left (j) (hj : j ∈ observations t) := hs j (Multiset.mem_add.mpr (.inl hj))
    have right (j) (hj : j ∈ observations u) := hs j (Multiset.mem_add.mpr (.inr hj))
    rcases hi with hi | hi
    · have he : ∀ j ∈ observations u, j ∉ s := fun j hj hj' =>
        Multiset.disjoint_left.mp ht.2.2 hi ((right j hj hj') ▸ hj)
      obtain ⟨q, hq, hq', eq⟩ := it ht.1 hi left
      refine ⟨q, hq, hq', fun x a => ?_⟩
      rw [msg, empty_branch hK s u he x a, mul_one, eq]
    · have he : ∀ j ∈ observations t, j ∉ s := fun j hj hj' =>
        Multiset.disjoint_right.mp ht.2.2 hi ((left j hj hj') ▸ hj)
      obtain ⟨q, hq, hq', eq⟩ := iu ht.2.1 hi right
      refine ⟨q, hq, hq', fun x a => ?_⟩
      rw [msg, empty_branch hK s t he x a, one_mul, eq]
  | step e t ih =>
    obtain ⟨q, hq, hq', eq⟩ := ih ht hi hs
    refine ⟨θ e * q, mul_nonneg (hθ e).1 hq,
      (mul_le_of_le_one_left hq (hθ e).2).trans hq', fun x a => ?_⟩
    simp only [msg, eq, compose_channels]

private def PairPath (K : E → A → A → ℝ) (t : Tree I E) (i j : I) : Prop :=
  ∃ q, 0 ≤ q ∧ q ≤ 1 ∧ ∀ x : I → A, mass K x {i, j} t = symmetric q (x i) (x j)

private theorem swap_branches {K : E → A → A → ℝ} {t u : Tree I E} {i j : I}
    (hp : PairPath K (.join t u) i j) : PairPath K (.join u t) i j := by
  obtain ⟨q, hq, hq', eq⟩ := hp
  refine ⟨q, hq, hq', fun x => ?_⟩
  rw [← eq x]
  exact Finset.sum_congr rfl fun a _ => mul_comm _ _

private theorem pair_in_branch {K : E → A → A → ℝ} {t u : Tree I E} {i j : I}
    (hK : Balanced K) (hp : PairPath K t i j) (hi : i ∉ observations u)
    (hj : j ∉ observations u) : PairPath K (.join t u) i j := by
  have he : ∀ k ∈ observations u, k ∉ ({i, j} : Finset I) := by
    intro k hk h
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl
    · exact hi hk
    · exact hj hk
  obtain ⟨q, hq, hq', eq⟩ := hp
  refine ⟨q, hq, hq', fun x => ?_⟩
  rw [← eq x]
  simp only [mass, msg, empty_branch hK _ _ he, mul_one]

private theorem pair_at_fork (hθ : ∀ e, 0 ≤ θ e ∧ θ e ≤ 1) {t u : Tree I E} {i j : I}
    (ht : (observations t).Nodup) (hu : (observations u).Nodup)
    (hd : Disjoint (observations t) (observations u)) (hi : i ∈ observations t)
    (hj : j ∈ observations u) :
    PairPath (fun e => symmetric (A := A) (θ e)) (.join t u) i j := by
  have left : ∀ k ∈ observations t, k ∈ ({i, j} : Finset I) → k = i := by
    intro k hk h
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    exact h.resolve_right fun he => Multiset.disjoint_right.mp hd hj (he ▸ hk)
  have right : ∀ k ∈ observations u, k ∈ ({i, j} : Finset I) → k = j := by
    intro k hk h
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    exact h.resolve_left fun he => Multiset.disjoint_left.mp hd hi (he ▸ hk)
  obtain ⟨q, hq, hq', eq⟩ := single_path (A := A) hθ {i, j} i (by simp) t ht hi left
  obtain ⟨z, hz, hz', ez⟩ := single_path (A := A) hθ {i, j} j (by simp) u hu hj right
  refine ⟨q * z, mul_nonneg hq hz, (mul_le_of_le_one_left hz hq').trans hz', fun x => ?_⟩
  simp only [mass, msg, eq, ez]
  simp_rw [symmetric_swap q _ (x i)]
  exact compose_channels _ _ _ _

private theorem pair_path (hθ : ∀ e, 0 ≤ θ e ∧ θ e ≤ 1) (t : Tree I E) (i j : I)
    (ht : (observations t).Nodup) (hi : i ∈ observations t) (hj : j ∈ observations t) :
    PairPath (fun e => symmetric (A := A) (θ e)) t i j := by
  have hK := balanced_channels (A := A) hθ
  by_cases hij : i = j
  · subst j
    obtain ⟨q, _, _, eq⟩ := single_path (A := A) hθ {i, i} i (by simp) t ht hi (by simp)
    refine ⟨1, zero_le_one, le_rfl, fun x => ?_⟩
    simp only [mass, eq, symmetric_column]
    simp [symmetric]
  induction t with
  | here k =>
    simp only [observations, Multiset.mem_singleton] at hi hj
    exact (hij (hi.trans hj.symm)).elim
  | join t u it iu =>
    rw [observations, Multiset.nodup_add] at ht
    simp only [observations, Multiset.mem_add] at hi hj
    obtain ⟨ht, hu, hd⟩ := ht
    rcases hi with hi | hi <;> rcases hj with hj | hj
    · exact pair_in_branch hK (it ht hi hj) (Multiset.disjoint_left.mp hd hi)
        (Multiset.disjoint_left.mp hd hj)
    · exact pair_at_fork hθ ht hu hd hi hj
    · exact swap_branches (pair_at_fork hθ hu ht hd.symm hi hj)
    · exact swap_branches (pair_in_branch hK (iu hu hi hj) (Multiset.disjoint_right.mp hd hi)
        (Multiset.disjoint_right.mp hd hj))
  | step e t ih =>
    obtain ⟨q, hq, hq', eq⟩ := ih ht hi hj
    refine ⟨q, hq, hq', fun x => ?_⟩
    rw [← eq x]
    simp only [mass, msg]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, hK.2, one_mul]

private theorem symmetric_entry (hr : 2 ≤ Fintype.card A) (q : ℝ) (a b : A) :
    symmetric q a b = if a = b then 1 - cutoff (Fintype.card A) * (1 - q)
      else cutoff (Fintype.card A) * (1 - q) / ((Fintype.card A - 1 : ℕ) : ℝ) := by
  have hr₁ : ((Fintype.card A - 1 : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast (show Fintype.card A - 1 ≠ 0 by omega)
  unfold symmetric cutoff
  split
  · ring
  · rw [zero_add, eq_div_iff hr₁, Nat.cast_sub (by omega : 1 ≤ Fintype.card A), Nat.cast_one]
    field_simp

private theorem loss_from_entries {J : Type} [Fintype J] {K : E → A → A → ℝ}
    {t : Tree I E} (X : J → I → A) (g : I × I) (p : ℝ)
    (he : ∀ j, mass K (X j) {g.1, g.2} t = if X j g.1 = X j g.2 then 1 - p
      else p / ((Fintype.card A - 1 : ℕ) : ℝ)) :
    loss K X {g.1, g.2} t = pairCost (Fintype.card A) (Fintype.card J) (mismatches X g) p := by
  classical
  let s := Finset.univ.filter fun j => X j g.1 ≠ X j g.2
  let f (j : J) := -Real.log (mass K (X j) {g.1, g.2} t)
  have same : (∑ j ∈ Finset.univ \ s, f j) =
      ∑ _j ∈ Finset.univ \ s, -Real.log (1 - p) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    have h : X j g.1 = X j g.2 := by simpa [s] using (Finset.mem_sdiff.mp hj).2
    unfold f
    rw [he, ite_eq_left h]
  have diff : (∑ j ∈ s, f j) =
      ∑ _j ∈ s, -Real.log (p / ((Fintype.card A - 1 : ℕ) : ℝ)) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    unfold f
    rw [he, ite_eq_right (Finset.mem_filter.mp hj).2]
  change (∑ j, f j) = pairCost (Fintype.card A) (Fintype.card J) s.card p
  rw [← Finset.sum_sdiff (Finset.subset_univ s), same, diff, Finset.sum_const,
    Finset.sum_const, Finset.card_sdiff_of_subset (Finset.subset_univ s), Finset.card_univ,
    nsmul_eq_mul, nsmul_eq_mul, pairCost]
  ring

end Paths

/-- Symmetric pair law and loss derived by pruning. Paper `lem:paths`. -/
theorem symmetric_pair {I E A J : Type} [Fintype I] [Fintype E] [Fintype A] [Fintype J]
    [DecidableEq I] [DecidableEq E] [DecidableEq A] (hr : 2 ≤ Fintype.card A)
    (θ : E → ℝ) (hθ : ∀ e, 0 ≤ θ e ∧ θ e ≤ 1) (X : J → I → A) (i : I) (u : Tree I E)
    (ho : observations (.join (.here i) u) = (Finset.univ : Finset I).val)
    (h : ∀ j, 0 < mass (fun e => symmetric (θ e)) (X j) Finset.univ (.join (.here i) u)) :
    Balanced (fun e => symmetric (A := A) (θ e)) ∧
    ∀ g : I × I, ∃ p, 0 ≤ p ∧ p ≤ cutoff (Fintype.card A) ∧
      (mismatches X g ≠ 0 → 0 < p) ∧
      loss (fun e => symmetric (θ e)) X {g.1, g.2} (.join (.here i) u) =
        pairCost (Fintype.card A) (Fintype.card J) (mismatches X g) p := by
  have hK := balanced_channels (A := A) hθ
  refine ⟨hK, fun g => ?_⟩
  obtain ⟨q, hq, hq', eq⟩ := pair_path (A := A) hθ (.join (.here i) u) g.1 g.2
    (by rw [ho]; exact Finset.univ.nodup) (by simp [ho]) (by simp [ho])
  let p := cutoff (Fintype.card A) * (1 - q)
  have hu : 0 ≤ cutoff (Fintype.card A) := by
    unfold cutoff
    exact sub_nonneg.mpr (div_le_one_of_le₀
      (by exact_mod_cast (show 1 ≤ Fintype.card A by omega)) (by positivity))
  have he (j : J) : mass (fun e => symmetric (θ e)) (X j) {g.1, g.2} (.join (.here i) u) =
      if X j g.1 = X j g.2 then 1 - p else p / ((Fintype.card A - 1 : ℕ) : ℝ) := by
    rw [eq]
    exact symmetric_entry hr q _ _
  refine ⟨p, mul_nonneg hu (sub_nonneg.mpr hq'),
    mul_le_of_le_one_right hu (sub_le_self _ hq), ?_, loss_from_entries X g p he⟩
  intro hd
  unfold mismatches at hd
  obtain ⟨j, hj⟩ := Finset.card_ne_zero.mp hd
  obtain ⟨_, hpos, _⟩ := column_allocation _ hK (X j) i u (h j)
  have hp := hpos {g.1, g.2}
  rw [he, ite_eq_right (Finset.mem_filter.mp hj).2] at hp
  exact (div_pos_iff_of_pos_right (by
    exact_mod_cast (show 0 < Fintype.card A - 1 by omega))).mp hp

end LikelihoodMST
