module

public import FullTripletDP.Counting

@[expose] public section

namespace FullTripletDP

private theorem finite_sup_attained {α : Type*} [DecidableEq α]
    (s : Finset α) (hs : s.Nonempty) (f : α → ℕ) :
    ∃ a ∈ s, s.sup f = f a := by
  obtain ⟨a, ha, hmax⟩ := s.exists_max_image f hs
  refine ⟨a, ha, le_antisymm ?_ (Finset.le_sup ha)⟩
  exact Finset.sup_le hmax

/-- Positive compositions are exactly the enumerated side placements. -/
theorem compositions_exact (n : ℕ) (xs : List ℕ) :
    xs ∈ compositions n ↔ ValidComposition n xs := by
  induction n using Nat.strong_induction_on generalizing xs with
  | ind n ih =>
      cases n with
      | zero =>
          simp only [compositions, List.mem_singleton]
          constructor
          · intro h
            subst xs
            simp [ValidComposition]
          · intro h
            cases xs with
            | nil => rfl
            | cons a ys =>
                have hp := h.2 a (by simp)
                have hz := h.1
                simp only [List.sum_cons] at hz
                omega
      | succ n =>
          constructor
          · intro h
            simp only [compositions, List.mem_flatMap, List.mem_range, List.mem_map] at h
            obtain ⟨k, hk, ys, hys, rfl⟩ := h
            have hy := (ih (n - k) (by omega) ys).mp hys
            refine ⟨?_, ?_⟩
            · simp only [List.sum_cons, hy.1]
              omega
            · intro a ha
              simp only [List.mem_cons] at ha
              rcases ha with rfl | ha
              · omega
              · exact hy.2 a ha
          · intro h
            cases xs with
            | nil =>
                have hz := h.1
                simp only [List.sum_nil] at hz
                omega
            | cons a ys =>
                have ha := h.2 a (by simp)
                have hs := h.1
                simp only [List.sum_cons] at hs
                have hy : ValidComposition (n - (a - 1)) ys := by
                  refine ⟨by omega, ?_⟩
                  intro b hb
                  exact h.2 b (by simp [hb])
                have hym : ys ∈ compositions (n - (a - 1)) :=
                  (ih _ (by omega) ys).mpr hy
                simp only [compositions, List.mem_flatMap, List.mem_range, List.mem_map]
                refine ⟨a - 1, by omega, ys, hym, ?_⟩
                congr 1
                omega

private theorem compositions_nonempty (n : ℕ) : (compositions n).toFinset.Nonempty := by
  cases n with
  | zero => exact ⟨[], by simp [compositions]⟩
  | succ n =>
      refine ⟨[n + 1], List.mem_toFinset.mpr ?_⟩
      apply (compositions_exact _ _).mpr
      simp [ValidComposition]

theorem side_dp_upper (E : ℕ → ℕ) (B n : ℕ) (xs : List ℕ)
    (valid : ValidComposition n xs) : sideScore E B xs ≤ sideDP E B n := by
  classical
  exact Finset.le_sup (List.mem_toFinset.mpr ((compositions_exact n xs).mpr valid))

theorem side_dp_attains (E : ℕ → ℕ) (B n : ℕ) :
    ∃ xs, ValidComposition n xs ∧ sideDP E B n = sideScore E B xs := by
  classical
  obtain ⟨xs, hm, hv⟩ := finite_sup_attained (compositions n).toFinset
    (compositions_nonempty n) (sideScore E B)
  exact ⟨xs, (compositions_exact n xs).mp (List.mem_toFinset.mp hm), hv⟩

theorem side_dp_zero (E : ℕ → ℕ) (B : ℕ) : sideDP E B 0 = 0 := by
  simp [sideDP, compositions, sideScore]

/-- The polynomial side recurrence, with all bounds and zero case explicit. -/
theorem side_dp_recurrence (E : ℕ → ℕ) (B n : ℕ) :
    sideDP E B (n + 1) = (Finset.range (n + 1)).sup
      (fun k => E (k + 1) + sideDP E B (n - k) + B * (k + 1) * (n - k)) := by
  classical
  apply le_antisymm
  · obtain ⟨xs, hv, he⟩ := side_dp_attains E B (n + 1)
    cases xs with
    | nil =>
        have hz := hv.1
        simp only [List.sum_nil] at hz
        omega
    | cons a ys =>
        have ha := hv.2 a (by simp)
        have hs := hv.1
        simp only [List.sum_cons] at hs
        have hy : ValidComposition (n - (a - 1)) ys := by
          refine ⟨by omega, ?_⟩
          intro b hb
          exact hv.2 b (by simp [hb])
        have hk : a - 1 ∈ Finset.range (n + 1) := by
          simp only [Finset.mem_range]
          omega
        have hrep : a - 1 + 1 = a := by omega
        calc
          sideDP E B (n + 1) = E a + sideScore E B ys + B * a * (n - (a - 1)) := by
            simpa only [sideScore, hy.1] using he
          _ ≤ E a + sideDP E B (n - (a - 1)) + B * a * (n - (a - 1)) := by
            exact Nat.add_le_add_right (Nat.add_le_add_left (side_dp_upper E B _ ys hy) _) _
          _ ≤ _ := by
            simpa only [hrep] using (Finset.le_sup (f := fun k =>
              E (k + 1) + sideDP E B (n - k) + B * (k + 1) * (n - k)) hk)
  · apply Finset.sup_le
    intro k hk
    have hkn : k < n + 1 := Finset.mem_range.mp hk
    obtain ⟨ys, hy, he⟩ := side_dp_attains E B (n - k)
    have hv : ValidComposition (n + 1) ((k + 1) :: ys) := by
      refine ⟨?_, ?_⟩
      · simp only [List.sum_cons, hy.1]
        omega
      · intro a ha
        simp only [List.mem_cons] at ha
        rcases ha with rfl | ha
        · omega
        · exact hy.2 a ha
    simpa only [sideScore, hy.1, ← he] using side_dp_upper E B _ _ hv

/-- Arbitrarily long side chains can be independently optimized once their
masses and the integer coefficients contributed by the other sides are fixed. -/
theorem independent_sides (d : ℕ) (E : ℕ → ℕ) (S B : Fin d → ℕ) (K : ℕ) :
    (∀ xs : Fin d → List ℕ, (∀ i, ValidComposition (S i) (xs i)) →
      K + ∑ i, sideScore E (B i) (xs i) ≤ K + ∑ i, sideDP E (B i) (S i)) ∧
    ∃ xs : Fin d → List ℕ, (∀ i, ValidComposition (S i) (xs i)) ∧
      K + ∑ i, sideScore E (B i) (xs i) = K + ∑ i, sideDP E (B i) (S i) := by
  classical
  constructor
  · intro xs hv
    apply Nat.add_le_add_left
    apply Finset.sum_le_sum
    intro i _
    exact side_dp_upper E (B i) (S i) (xs i) (hv i)
  · choose xs hv he using fun i => side_dp_attains E (B i) (S i)
    refine ⟨xs, hv, ?_⟩
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    exact (he i).symm

/-- Order is irrelevant to the number of supported full-set triplets.
Individual labelled triplets can change under a reordering. -/
theorem side_order_invariant (E : ℕ → ℕ) (B : ℕ) (xs ys : List ℕ)
    (perm : xs.Perm ys) : sideScore E B xs = sideScore E B ys := by
  have hs : xs.sum = ys.sum := perm.sum_eq
  have hc : (xs.map choose2).sum = (ys.map choose2).sum := (perm.map choose2).sum_eq
  have hg : (xs.map E).sum = (ys.map E).sum := (perm.map E).sum_eq
  have hx := pairs_partition xs
  have hy := pairs_partition ys
  have hp : pairMass xs = pairMass ys := by
    rw [hs, hc] at hx
    omega
  rw [side_score_moment, side_score_moment, hg, hp]

/-- The recursively defined optimum satisfies the ordinary Bellman equation. Values at sizes at least n never influence its computation at n. -/
theorem optimum_bellman (F : RecipeFamily) (n : ℕ) :
    optimum F n = bellman F (optimum F) n := by
  classical
  rw [optimum, bellman]
  split_ifs with small
  · rfl
  · have hv : ∀ r ∈ F.recipes n,
        recipeValue (fun a => if _h : a < n then optimum F a else 0) r =
          recipeValue (optimum F) r := by
        intro r hr
        unfold recipeValue
        congr 1
        apply Finset.sum_congr rfl
        intro i _
        simp only [dite_eq_left (F.smaller n r hr i)]
    apply le_antisymm
    · apply Finset.sup_le
      intro r hr
      rw [hv r hr]
      exact Finset.le_sup hr
    · apply Finset.sup_le
      intro r hr
      rw [← hv r hr]
      exact Finset.le_sup hr

private theorem derives_upper (F : RecipeFamily) (n g : ℕ) (h : Derives F n g) :
    g ≤ optimum F n := by
  induction h with
  | base _ =>
      exact Nat.zero_le _
  | @step n large r member values children ih =>
      have hc : r.bonus + ∑ i, values i ≤ recipeValue (optimum F) r := by
        apply Nat.add_le_add_left
        apply Finset.sum_le_sum
        intro i _
        exact ih i
      apply hc.trans
      rw [optimum_bellman, bellman, ite_eq_right (by omega)]
      exact Finset.le_sup member

private theorem derives_attains (F : RecipeFamily) (n : ℕ) :
    Derives F n (optimum F n) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      by_cases small : n ≤ 1
      · rw [optimum_bellman, bellman, ite_eq_left small]
        exact Derives.base small
      · have large : 2 ≤ n := by omega
        obtain ⟨r, hr, he⟩ := finite_sup_attained (F.recipes n) (F.nonempty n large)
          (recipeValue (optimum F))
        have children : ∀ i, Derives F (r.size i) (optimum F (r.size i)) := by
          intro i
          exact ih _ (F.smaller n r hr i)
        have hd := Derives.step large r hr (fun i => optimum F (r.size i)) children
        have hv : optimum F n = r.bonus + ∑ i, optimum F (r.size i) := by
          rw [optimum_bellman, bellman, ite_eq_right small]
          exact he
        rw [← hv] at hd
        exact hd

/-- Exact optimality and an attaining finite derivation, at every size,
for every finite strictly decreasing generator-recipe family. -/
theorem representation_optimum (F : RecipeFamily) (n : ℕ) :
    Derives F n (optimum F n) ∧ ∀ g, Derives F n g → g ≤ optimum F n := by
  exact ⟨derives_attains F n, fun g hg => derives_upper F n g hg⟩

end FullTripletDP
