import Collinear.Defs

noncomputable section
namespace Collinear

theorem site_injective (a : Anchor) : Function.Injective (site a) := by
  intro i j h
  have hq := congrArg Prod.fst h
  dsimp [site] at hq
  omega

theorem mem_footprint {k : ℕ} {a : Anchor} {p : ℕ × ℕ} :
    p ∈ footprint k a ↔ ∃ t < k, site a t = p := by
  simp [footprint]

theorem mem_fresh {k : ℕ} {a b : Anchor} {p : ℕ × ℕ} :
    p ∈ fresh k a b ↔ ∃ t, a.q + k - b.q ≤ t ∧ t < k ∧ site b t = p := by
  simp [fresh, and_assoc]

theorem footprint_sum (k : ℕ) (w : ℕ → ℕ → ℝ) (a : Anchor) :
    (∑ p ∈ footprint k a, w p.1 p.2) = full k w a := by
  unfold footprint full
  rw [Finset.sum_image]
  · rfl
  · intro i hi j hj h
    exact site_injective a h

theorem fresh_sum (k : ℕ) (w : ℕ → ℕ → ℝ) (a b : Anchor) :
    (∑ p ∈ fresh k a b, w p.1 p.2) = increment k w a b := by
  unfold fresh increment
  rw [Finset.sum_image]
  · rfl
  · intro i hi j hj h
    exact site_injective b h

theorem fresh_subset {k : ℕ} {a b : Anchor} : fresh k a b ⊆ footprint k b := by
  intro p hp
  obtain ⟨t, ht, htk, rfl⟩ := mem_fresh.mp hp
  exact mem_footprint.mpr ⟨t, htk, rfl⟩

theorem fresh_after {k : ℕ} {a b : Anchor} (hab : follows k a b)
    {p : ℕ × ℕ} (hp : p ∈ fresh k a b) :
    a.q + k ≤ p.1 ∧ a.r + k ≤ p.2 := by
  obtain ⟨t, ht, htk, rfl⟩ := mem_fresh.mp hp
  rcases hab with ⟨hqi, hri, hdis | hdiag⟩
  · dsimp [site]
    omega
  · dsimp [site]
    omega

theorem old_part_in_last {k : ℕ} {a b : Anchor} (hab : follows k a b)
    {p : ℕ × ℕ} (hp : p ∈ footprint k b) (hq : p.1 < a.q + k) :
    p ∈ footprint k a := by
  obtain ⟨t, htk, rfl⟩ := mem_footprint.mp hp
  rcases hab with ⟨hqi, hri, hdis | hdiag⟩
  · dsimp [site] at hq
    omega
  · apply mem_footprint.mpr
    refine ⟨b.q + t - a.q, ?_, ?_⟩
    · dsimp [site] at hq
      omega
    · apply Prod.ext <;> dsimp [site] <;> omega

theorem new_part_fresh {k : ℕ} {a b : Anchor}
    {p : ℕ × ℕ} (hp : p ∈ footprint k b) (hq : a.q + k ≤ p.1) :
    p ∈ fresh k a b := by
  obtain ⟨t, htk, rfl⟩ := mem_footprint.mp hp
  apply mem_fresh.mpr
  refine ⟨t, ?_, htk, rfl⟩
  dsimp [site] at hq
  omega

theorem chain_last_mem {k : ℕ} {w : ℕ → ℕ → ℝ} {anchors : List Anchor}
    {a : Anchor} {s : Finset (ℕ × ℕ)} {v : ℝ}
    (h : Chain k w anchors a s v) : a ∈ anchors := by
  cases h with
  | single ha => exact ha
  | step previous hb hab => exact hb

theorem chain_last_subset {k : ℕ} {w : ℕ → ℕ → ℝ} {anchors : List Anchor}
    {a : Anchor} {s : Finset (ℕ × ℕ)} {v : ℝ}
    (h : Chain k w anchors a s v) : footprint k a ⊆ s := by
  cases h with
  | single ha => exact Finset.Subset.refl _
  | step previous hb hab => exact Finset.subset_union_right

theorem chain_site_bounds {k : ℕ} {w : ℕ → ℕ → ℝ} {anchors : List Anchor}
    {a : Anchor} {s : Finset (ℕ × ℕ)} {v : ℝ}
    (h : Chain k w anchors a s v) :
    ∀ p ∈ s, p.1 < a.q + k ∧ p.2 < a.r + k := by
  induction h with
  | @single a ha =>
      intro p hp
      obtain ⟨t, ht, rfl⟩ := mem_footprint.mp hp
      dsimp [site]
      omega
  | @step a b s v previous hb hab ih =>
      intro p hp
      rcases Finset.mem_union.mp hp with hp | hp
      · have hold := ih p hp
        rcases hab with ⟨hq, hr, hrest⟩
        omega
      · obtain ⟨t, ht, rfl⟩ := mem_footprint.mp hp
        dsimp [site]
        omega

/- Literal set equality behind the overlap correction. -/
theorem fresh_union {k : ℕ} {w : ℕ → ℕ → ℝ} {anchors : List Anchor}
    {a b : Anchor} {s : Finset (ℕ × ℕ)} {v : ℝ}
    (h : Chain k w anchors a s v) (hab : follows k a b) :
    s ∪ footprint k b = s ∪ fresh k a b ∧ Disjoint s (fresh k a b) := by
  constructor
  · ext p
    constructor
    · intro hp
      rcases Finset.mem_union.mp hp with hp | hp
      · exact Finset.mem_union_left _ hp
      · by_cases hq : p.1 < a.q + k
        · exact Finset.mem_union_left _ (chain_last_subset h (old_part_in_last hab hp hq))
        · exact Finset.mem_union_right _ (new_part_fresh hp (by omega))
    · intro hp
      rcases Finset.mem_union.mp hp with hp | hp
      · exact Finset.mem_union_left _ hp
      · exact Finset.mem_union_right _ (fresh_subset hp)
  · apply Finset.disjoint_left.mpr
    intro p hs hf
    have hold := (chain_site_bounds h p hs).1
    have hnew := (fresh_after hab hf).1
    omega

theorem footprint_ordered (k : ℕ) (a : Anchor) : orderedSites (footprint k a) := by
  intro p hp t ht
  obtain ⟨i, hi, rfl⟩ := mem_footprint.mp hp
  obtain ⟨j, hj, rfl⟩ := mem_footprint.mp ht
  dsimp [site]
  omega

theorem chain_ordered {k : ℕ} {w : ℕ → ℕ → ℝ} {anchors : List Anchor}
    {a : Anchor} {s : Finset (ℕ × ℕ)} {v : ℝ}
    (h : Chain k w anchors a s v) : orderedSites s := by
  induction h with
  | single ha => exact footprint_ordered _ _
  | @step a b s v previous hb hab ih =>
      rw [(fresh_union previous hab).1]
      intro p hp t ht
      rcases Finset.mem_union.mp hp with hp | hp <;>
        rcases Finset.mem_union.mp ht with ht | ht
      · exact ih p hp t ht
      · have hold := chain_site_bounds previous p hp
        have hnew := fresh_after hab ht
        omega
      · have hold := chain_site_bounds previous t ht
        have hnew := fresh_after hab hp
        omega
      · exact footprint_ordered k b p (fresh_subset hp) t (fresh_subset ht)

theorem chain_score_is_union {k : ℕ} {w : ℕ → ℕ → ℝ} {anchors : List Anchor}
    {a : Anchor} {s : Finset (ℕ × ℕ)} {v : ℝ}
    (h : Chain k w anchors a s v) : v = ∑ p ∈ s, w p.1 p.2 := by
  induction h with
  | single ha => exact (footprint_sum _ _ _).symm
  | step previous hb hab ih =>
      obtain ⟨hu, hd⟩ := fresh_union previous hab
      rw [hu, Finset.sum_union hd, fresh_sum, ih]

theorem maxList_base (base : ℝ) (xs : List ℝ) : base ≤ maxList base xs := by
  induction xs with
  | nil => exact le_rfl
  | cons x xs ih => exact le_trans ih (le_max_right _ _)

theorem maxList_member {base x : ℝ} {xs : List ℝ} (hx : x ∈ xs) :
    x ≤ maxList base xs := by
  induction xs with
  | nil => simp at hx
  | cons y ys ih =>
      rcases List.mem_cons.mp hx with rfl | hx
      · exact le_max_left _ _
      · exact le_trans (ih hx) (le_max_right _ _)

theorem maxList_witness (base : ℝ) (xs : List ℝ) :
    maxList base xs = base ∨ maxList base xs ∈ xs := by
  induction xs with
  | nil => exact Or.inl rfl
  | cons x xs ih =>
      by_cases h : x ≤ maxList base xs
      · rw [maxList, max_eq_right h]
        rcases ih with ih | ih
        · exact Or.inl ih
        · exact Or.inr (List.mem_cons_of_mem _ ih)
      · rw [maxList, max_eq_left (le_of_lt (lt_of_not_ge h))]
        exact Or.inr (by simp)

theorem maxList_le {base bound : ℝ} {xs : List ℝ}
    (hb : base ≤ bound) (hx : ∀ x ∈ xs, x ≤ bound) : maxList base xs ≤ bound := by
  induction xs with
  | nil => exact hb
  | cons x xs ih =>
      apply max_le
      · exact hx x (by simp)
      · exact ih (by intro y hy; exact hx y (by simp [hy]))

theorem full_le_dp (k : ℕ) (w : ℕ → ℕ → ℝ) (anchors : List Anchor)
    (n : ℕ) (a : Anchor) : full k w a ≤ dp k w anchors n a := by
  cases n with
  | zero => exact le_rfl
  | succ n => exact maxList_base _ _

theorem predecessor_le_dp {k n : ℕ} {w : ℕ → ℕ → ℝ} {anchors : List Anchor}
    {a b : Anchor} (ha : a ∈ anchors) (hab : follows k a b) :
    dp k w anchors n a + increment k w a b ≤ dp k w anchors (n + 1) b := by
  apply maxList_member
  apply List.mem_map.mpr
  refine ⟨a, ?_, rfl⟩
  simp [ha, hab]

/- Any budget at least the query start covers every possible predecessor chain. -/
theorem chain_le_dp {k : ℕ} {w : ℕ → ℕ → ℝ} {anchors : List Anchor}
    {a : Anchor} {s : Finset (ℕ × ℕ)} {v : ℝ}
    (h : Chain k w anchors a s v) :
    ∀ n, a.q ≤ n → v ≤ dp k w anchors n a := by
  induction h with
  | single ha =>
      intro n hn
      exact full_le_dp _ _ _ _ _
  | @step a b s v previous hb hab ih =>
      intro n hn
      cases n with
      | zero =>
          have hq := hab.1
          omega
      | succ n =>
          have hg : a.q ≤ n := by have hq := hab.1; omega
          exact le_trans (add_le_add_left (ih n hg) _)
            (predecessor_le_dp (chain_last_mem previous) hab)

theorem dp_attained (k : ℕ) (w : ℕ → ℕ → ℝ) (anchors : List Anchor)
    (n : ℕ) (a : Anchor) (ha : a ∈ anchors) :
    ∃ s, Chain k w anchors a s (dp k w anchors n a) := by
  induction n generalizing a with
  | zero => exact ⟨_, Chain.single ha⟩
  | succ n ih =>
      rcases maxList_witness (full k w a)
        ((anchors.filter fun b => decide (follows k b a)).map
          fun b => dp k w anchors n b + increment k w b a) with hbase | hmember
      · change ∃ s, Chain k w anchors a s (maxList _ _)
        rw [hbase]
        exact ⟨_, Chain.single ha⟩
      · obtain ⟨b, hb, heq⟩ := List.mem_map.mp hmember
        have hf : b ∈ anchors ∧ follows k b a := by simpa using hb
        obtain ⟨s, hs⟩ := ih b hf.1
        refine ⟨s ∪ footprint k a, ?_⟩
        change Chain k w anchors a _ (maxList _ _)
        rw [← heq]
        exact Chain.step hs ha hf.2

theorem optimum_feasible (k : ℕ) (w : ℕ → ℕ → ℝ) (anchors : List Anchor) (n : ℕ) :
    feasibleValue k w anchors (optimum k w anchors n) := by
  rcases maxList_witness 0 (anchors.map fun a => dp k w anchors n a) with hzero | hmem
  · exact Or.inl hzero
  · obtain ⟨a, ha, heq⟩ := List.mem_map.mp hmem
    obtain ⟨s, hs⟩ := dp_attained k w anchors n a ha
    exact Or.inr ⟨a, s, by simpa only [heq, optimum] using hs⟩

theorem optimum_exact (k : ℕ) (w : ℕ → ℕ → ℝ) (anchors : List Anchor) (n : ℕ)
    (hn : ∀ a ∈ anchors, a.q ≤ n) :
    IsGreatest {v | feasibleValue k w anchors v} (optimum k w anchors n) := by
  refine ⟨optimum_feasible k w anchors n, ?_⟩
  intro v hv
  rcases hv with rfl | ⟨a, s, h⟩
  · exact maxList_base _ _
  · exact le_trans (chain_le_dp h n (hn a (chain_last_mem h)))
      (maxList_member (List.mem_map.mpr ⟨a, chain_last_mem h, rfl⟩))

/- This independently checks the finite table returned by the fast executable. -/
theorem chain_le_upper_table {k : ℕ} {w : ℕ → ℕ → ℝ} {anchors : List Anchor}
    {d : Anchor → ℝ} (hd : upperTable k w anchors d)
    {a : Anchor} {s : Finset (ℕ × ℕ)} {v : ℝ}
    (h : Chain k w anchors a s v) : v ≤ d a := by
  induction h with
  | single ha => exact hd.1 _ ha
  | step previous hb hab ih =>
      exact le_trans (add_le_add_left ih _)
        (hd.2 _ (chain_last_mem previous) _ hb hab)

theorem certified_table_exact (k : ℕ) (w : ℕ → ℕ → ℝ) (anchors : List Anchor)
    (d : Anchor → ℝ) (hu : upperTable k w anchors d)
    (ha : attainedTable k w anchors d) :
    IsGreatest {v | feasibleValue k w anchors v} (maxList 0 (anchors.map d)) := by
  constructor
  · rcases maxList_witness 0 (anchors.map d) with hzero | hmem
    · exact Or.inl hzero
    · obtain ⟨a, hamem, heq⟩ := List.mem_map.mp hmem
      obtain ⟨s, hs⟩ := ha a hamem
      exact Or.inr ⟨a, s, by simpa only [heq, optimum] using hs⟩
  · intro v hv
    rcases hv with rfl | ⟨a, s, h⟩
    · exact maxList_base _ _
    · exact le_trans (chain_le_upper_table hu h)
        (maxList_member (List.mem_map.mpr ⟨a, chain_last_mem h, rfl⟩))

end Collinear
