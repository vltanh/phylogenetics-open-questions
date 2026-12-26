import ProfileAnnealing.Defs

set_option autoImplicit false

namespace ProfileAnnealing

open scoped BigOperators Classical

private def previousKind : Run → Option Kind
  | .none => none
  | .firstShort | .firstLong => some .first
  | .secondShort | .secondLong => some .second

private theorem visible_cons (k : Kind) (xs : List Kind) :
    visible (k :: xs) = if k = .neither then visible xs else k :: visible xs := by
  cases k <;> rfl

private theorem scan_after_both (xs : List Kind) :
    singletonScan (some .both) xs = singletonScan none xs := by
  cases xs with
  | nil => rfl
  | cons k xs => cases k <;> simp [singletonScan]

private theorem charges_scan (x : List Kind) (z : Run) :
    charges z x = (if (visible x).head? ≠ previousKind z then pending z else 0) +
      singletonScan (previousKind z) (visible x) := by
  induction x generalizing z with
  | nil => cases z <;> rfl
  | cons k xs ih =>
      rw [charges, ih, visible_cons]
      cases k <;> cases z <;> simp [advance, pending, previousKind, singletonScan, scan_after_both]

theorem singleton_run_count (x : List Kind) : charges .none x = isolated x := by
  rw [charges_scan]
  simp [previousKind, pending, isolated]

private theorem weighted_classes {a g : ℕ} (cls : Fin a → Fin g) (f : Fin g → ℕ) :
    (∑ i : Fin a, f (cls i)) = ∑ c : Fin g, classSize cls c * f c := by
  classical
  rw [← Finset.sum_fiberwise Finset.univ (fun i => cls i) (fun i => f (cls i))]
  apply Finset.sum_congr rfl
  intro c _
  rw [Finset.sum_congr rfl (fun i hi => by rw [(Finset.mem_filter.mp hi).2])]
  simp [classSize, Nat.mul_comm]

theorem pattern_multiplicity {a b g h : ℕ} (left : Fin a → Fin g) (right : Fin b → Fin h)
    (U : Fin g → ℕ → Bool) (V : Fin h → ℕ → Bool) (steps : List Step) :
    (∑ i : Fin a, ∑ j : Fin b, isolated (pairTrace (U (left i)) (V (right j)) steps 0 0)) =
      ∑ u : Fin g, ∑ v : Fin h, classSize left u * classSize right v *
        charges .none (pairTrace (U u) (V v) steps 0 0) := by
  rw [weighted_classes left (fun u => ∑ j : Fin b, isolated (pairTrace (U u) (V (right j)) steps 0 0))]
  apply Finset.sum_congr rfl
  intro u _
  rw [weighted_classes right (fun v => isolated (pairTrace (U u) (V v) steps 0 0)), Finset.mul_sum]
  simp_rw [singleton_run_count, mul_assoc]

theorem partition_recurrence {A B : Type} (initial : Finset A) (continuations : A → Finset B)
    (η : ℝ) (edge : A → ℝ) (rest : A → B → ℝ) :
    (∑ a ∈ initial, ∑ b ∈ continuations a, Real.exp (-(η*(edge a + rest a b)))) =
      ∑ a ∈ initial, Real.exp (-(η*edge a)) *
        (∑ b ∈ continuations a, Real.exp (-(η*rest a b))) := by
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  rw [← Real.exp_add]
  congr 1
  ring

theorem marked_flow_min {β η e₁ e₂ p₁ p₂ z : ℝ}
    (h₁ : 0 < p₁) (hz : 0 < z) :
    flow β η e₁ e₂ p₁ p₂ z =
      min (Real.exp (-β*e₁) * p₁ * Real.exp (-η*e₂) / z)
        (Real.exp (-β*e₂) * p₂ * Real.exp (-η*e₁) / z) := by
  unfold flow
  have forward : 0 ≤ Real.exp (-β*e₁) * p₁ * Real.exp (-η*e₂) / z := by positivity
  rw [mul_min_of_nonneg _ _ forward, mul_one]
  congr 1
  have expRatio :
      Real.exp (-(β-η)*(e₂-e₁)) =
        (Real.exp (-β*e₂) * Real.exp (-η*e₁)) /
          (Real.exp (-β*e₁) * Real.exp (-η*e₂)) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_sub]
    congr 1
    ring
  rw [expRatio]
  field_simp [Real.exp_ne_zero, h₁.ne', hz.ne']

theorem marked_balance {β η e₁ e₂ p₁ p₂ z : ℝ}
    (h₁ : 0 < p₁) (h₂ : 0 < p₂) (hz : 0 < z) :
    flow β η e₁ e₂ p₁ p₂ z = flow β η e₂ e₁ p₂ p₁ z := by
  rw [marked_flow_min h₁ hz, marked_flow_min h₂ hz, min_comm]

theorem no_reverse_support {β η e₁ e₂ p₁ z : ℝ} (h₁ : 0 < p₁) (hz : 0 < z) :
    flow β η e₁ e₂ p₁ 0 z = 0 := by
  rw [marked_flow_min h₁ hz]
  simp only [mul_zero, zero_mul, zero_div]
  exact min_eq_right (by positivity)

theorem same_profiles_reverse {L : Type} {D : ℕ} (s : Fin D → Bool)
    (A B : Alignment L D)
    (hleft : projection s A = projection s B)
    (hright : projection (fun i => !(s i)) A = projection (fun i => !(s i)) B)
    (weight : Alignment L D → ℝ) (space : Finset (Alignment L D)) :
    (∑ C ∈ space, if projection s C = projection s A ∧
        projection (fun i => !(s i)) C = projection (fun i => !(s i)) A then weight C else 0) =
      ∑ C ∈ space, if projection s C = projection s B ∧
        projection (fun i => !(s i)) C = projection (fun i => !(s i)) B then weight C else 0 := by
  rw [hleft, hright]

private theorem transfer_difference (q k : ℕ) (u v e : ℝ) (hk : k < q) :
    transferEnergy q u v e (k+1) - transferEnergy q u v e k =
      u-v + e * ((q : ℝ) - 2*k - 1) := by
  unfold transferEnergy
  rw [Nat.cast_sub (show k+1 ≤ q by omega), Nat.cast_sub hk.le, Nat.cast_add, Nat.cast_one]
  ring

theorem duplicate_transfer_direction (q t : ℕ) (u v e : ℝ)
    (_interior₁ : 0 < t) (interior₂ : t < q) (nonneg : 0 ≤ e) :
    (∀ k, t ≤ k → k < q →
        transferEnergy q u v e (k+1) ≤ transferEnergy q u v e k) ∨
    (∀ k, 0 < k → k ≤ t →
        transferEnergy q u v e (k-1) ≤ transferEnergy q u v e k) := by
  by_cases direction : u-v + e * ((q : ℝ) - 2*t - 1) ≤ 0
  · left
    intro k kt kq
    have order : (t : ℝ) ≤ k := by exact_mod_cast kt
    have slope := mul_nonneg nonneg (sub_nonneg.mpr order)
    have diff := transfer_difference q k u v e kq
    nlinarith
  · right
    intro k positive kt
    have ht : k - 1 < q := by omega
    have pre : k - 1 + 1 = k := by omega
    have order : ((k - 1 : ℕ) : ℝ) ≤ t := by exact_mod_cast (show k - 1 ≤ t by omega)
    have slope := mul_nonneg nonneg (sub_nonneg.mpr order)
    have diff := transfer_difference q (k - 1) u v e ht
    rw [pre] at diff
    nlinarith


theorem projection_preserves_pair {L : Type} {D : ℕ} (s : Fin D → Bool)
    (A : Alignment L D) (i j : Fin D) (hi : s i = true) (hj : s j = true) :
    pairedVisible ((projection s A).map fun c => c i) ((projection s A).map fun c => c j) =
      pairedVisible (A.map fun c => c i) (A.map fun c => c j) := by
  classical
  induction A with
  | nil => rfl
  | cons head tail ih =>
      by_cases keep : ∃ r, (if s r then head r else none) ≠ none
      · have proj : projection s (head :: tail) =
            (fun i => if s i then head i else none) :: projection s tail := by
          simp only [projection, List.map_cons, List.filter_cons, decide_eq_true_eq, ite_eq_left keep]
        rw [proj]
        simp only [pairedVisible] at ih
        simp only [pairedVisible, List.map_cons, List.zip_cons_cons, hi, hj, ite_true,
          List.filter_cons]
        rw [ih]
      · have goneI : head i = none := by
          by_contra present
          exact keep ⟨i, by simpa [hi] using present⟩
        have goneJ : head j = none := by
          by_contra present
          exact keep ⟨j, by simpa [hj] using present⟩
        have proj : projection s (head :: tail) = projection s tail := by
          unfold projection
          rw [List.map_cons, List.filter_cons_of_neg]
          exact fun mark => keep (of_decide_eq_true mark)
        rw [proj]
        simpa [pairedVisible, goneI, goneJ] using ih

theorem cold_jump_from_partition (best near outside q t : ℝ)
    (hbest : 0 < best) (hnear : 0 ≤ near) (houtside : 0 ≤ outside) (hq : 0 ≤ q) (ht : 0 ≤ t)
    (houter : outside ≤ q * best)
    (hinner : t < 1 → near ≤ best * (t / (1 - t))) :
    let total := best + near + outside
    1 - min 1 q ≤ (best + near) / total ∧
      (t < 1 → 1 / (1 + t / (1 - t) + q) ≤ best / total) := by
  dsimp only
  have totalPos : 0 < best + near + outside := by positivity
  constructor
  · by_cases small : q ≤ 1
    · rw [min_eq_right small, le_div_iff₀ totalPos]
      have leakage := mul_le_mul_of_nonneg_left
        (show best ≤ best + near + outside by linarith) hq
      linarith
    · rw [min_eq_left (le_of_lt (lt_of_not_ge small)), sub_self]
      exact div_nonneg (by positivity) totalPos.le
  · intro h
    have fracNonneg : 0 ≤ t / (1 - t) := div_nonneg ht (sub_nonneg.mpr h.le)
    have normPos : 0 < 1 + t / (1 - t) + q := by positivity
    rw [div_le_div_iff₀ normPos totalPos, one_mul]
    nlinarith [hinner h]


theorem marked_flow_positive {β η e₁ e₂ p₁ p₂ z : ℝ}
    (h₁ : 0 < p₁) (h₂ : 0 < p₂) (hz : 0 < z) :
    0 < flow β η e₁ e₂ p₁ p₂ z := by
  rw [marked_flow_min h₁ hz]
  exact lt_min (by positivity) (by positivity)

theorem marked_mixture_balance {I : Type} (marks : Finset I)
    (mass forward reverse : I → ℝ) (balance : ∀ i ∈ marks, forward i = reverse i) :
    ∑ i ∈ marks, mass i * forward i = ∑ i ∈ marks, mass i * reverse i := by
  apply Finset.sum_congr rfl
  intro i hi
  rw [balance i hi]

end ProfileAnnealing
