import NormalizedSP.Synchronization

namespace NormalizedSP

theorem mem_le_sum_map {A : Type*} (f : A → ℕ) {x : A} {xs : List A}
    (h : x ∈ xs) : f x ≤ (xs.map f).sum := by
  induction xs with
  | nil => simp at h
  | cons y ys ih =>
      rcases List.mem_cons.mp h with rfl | h
      · simp
      · have ht := ih h
        simp only [List.map_cons, List.sum_cons]
        omega

theorem sum_map_one {A : Type*} (f : A → ℕ) (xs : List A)
    (h : ∀ x ∈ xs, f x = 1) : (xs.map f).sum = xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [h x (by simp), ih (fun y hy => h y (by simp [hy])), Nat.add_comm]

/-- The exact column threshold responsible for the normalized parameter. -/
theorem nonconstant_column_lower {A : Type*} [DecidableEq A]
    (c : List A) (h : Nonconstant c) : c.length - 1 ≤ columnCost c := by
  induction c with
  | nil => simpa [Nonconstant] using h
  | cons a xs ih =>
      by_cases ht : Nonconstant xs
      · obtain ⟨x, hx, y, hy, hxy⟩ := ht
        have hpos : 1 ≤ (xs.map (discrete a)).sum := by
          by_cases hax : a = x
          · have hay : a ≠ y := by simpa [hax] using hxy
            simpa [discrete, hay] using mem_le_sum_map (discrete a) hy
          · simpa [discrete, hax] using mem_le_sum_map (discrete a) hx
        have hn : 0 < xs.length := List.length_pos_iff.mpr (by
          intro he
          simp [he] at hx)
        have hb := ih ⟨x, hx, y, hy, hxy⟩
        simp only [List.length_cons, Nat.add_sub_cancel, columnCost, pairCost] at *
        omega
      · have hb : ∃ b ∈ xs, a ≠ b := by
          obtain ⟨x, hx, y, hy, hxy⟩ := h
          rcases List.mem_cons.mp hx with hxa | hx
          · subst x
            rcases List.mem_cons.mp hy with hya | hy
            · exact (hxy hya.symm).elim
            · exact ⟨y, hy, hxy⟩
          · rcases List.mem_cons.mp hy with hya | hy
            · subst y
              exact ⟨x, hx, Ne.symm hxy⟩
            · exact (ht ⟨x, hx, y, hy, hxy⟩).elim
        obtain ⟨b, hb, hab⟩ := hb
        have hall : ∀ y ∈ xs, discrete a y = 1 := by
          intro y hy
          have hay : a ≠ y := by
            intro he
            apply ht
            exact ⟨y, hy, b, hb, by simpa [← he] using hab⟩
          simp [discrete, hay]
        have hs := sum_map_one (discrete a) xs hall
        simp only [List.length_cons, Nat.add_sub_cancel, columnCost, pairCost]
        omega

theorem positive_mass (ws : List ℕ) (h : ∀ w ∈ ws, 1 ≤ w) :
    ws.length ≤ ws.sum := by
  induction ws with
  | nil => simp
  | cons w ws ih =>
      have hw := h w (by simp)
      have ht := ih (fun z hz => h z (by simp [hz]))
      simp only [List.length_cons, List.sum_cons]
      omega

/-- Exact extremal lower bound; all weights are arbitrary positive integers. -/
theorem interclass_sharp_lower (ws : List ℕ) (h : ∀ w ∈ ws, 1 ≤ w) :
    (2 : ℤ) * interMass ws ≥
      ((ws.length : ℤ) - 1) * (2 * (ws.sum : ℤ) - ws.length) := by
  induction ws with
  | nil => simp [interMass]
  | cons w ws ih =>
      have hw : (1 : ℤ) ≤ w := by exact_mod_cast h w (by simp)
      have hs : (ws.length : ℤ) ≤ ws.sum := by
        exact_mod_cast positive_mass ws (fun z hz => h z (by simp [hz]))
      have hi := ih (fun z hz => h z (by simp [hz]))
      have hprod : 0 ≤ ((w : ℤ) - 1) * ((ws.sum : ℤ) - ws.length) :=
        mul_nonneg (by omega) (by omega)
      simp only [interMass, List.length_cons, List.sum_cons, Nat.cast_add,
        Nat.cast_mul, Nat.cast_one]
      nlinarith

theorem interclass_linear_lower (ws : List ℕ) (h : ∀ w ∈ ws, 1 ≤ w)
    (hq : 2 ≤ ws.length) : ws.length * (ws.sum - 1) ≤ 2 * interMass ws := by
  have hs := positive_mass ws h
  have hstrong := interclass_sharp_lower ws h
  have hprod : (0 : ℤ) ≤ ((ws.length : ℤ) - 2) * ((ws.sum : ℤ) - ws.length) :=
    mul_nonneg (by omega) (by omega)
  have hsum : 1 ≤ ws.sum := by omega
  have hcast : ((ws.sum - 1 : ℕ) : ℤ) = (ws.sum : ℤ) - 1 := by omega
  have hh : (ws.length : ℤ) * (ws.sum - 1 : ℕ) ≤ 2 * interMass ws := by
    rw [hcast]
    nlinarith
  exact_mod_cast hh

theorem class_bound (q m K : ℕ) (hm : 2 ≤ m)
    (h : q * (m - 1) ≤ 2 * K) : q ≤ 2 * (K / (m - 1)) + 1 := by
  have hd : 0 < m - 1 := by omega
  have hrem := Nat.mod_lt K hd
  have hdecomp := Nat.mod_add_div K (m - 1)
  have hlt : K < (K / (m - 1) + 1) * (m - 1) := by nlinarith
  by_contra hbad
  have hq : 2 * (K / (m - 1) + 1) ≤ q := by omega
  have hmultip := Nat.mul_le_mul_right (m - 1) hq
  nlinarith

theorem single_heavy_interMass (q a : ℕ) :
    2 * interMass ((a + 1) :: List.replicate q 1) =
      q * (2 * a + q + 1) := by
  have hones : ∀ n, 2 * interMass (List.replicate n 1) = n * (n - 1) := by
    intro n
    induction n with
    | zero => simp [interMass]
    | succ n ih =>
        simp only [List.replicate_succ, interMass, List.sum_replicate,
          nsmul_eq_mul, Nat.mul_one, one_mul]
        cases n with
        | zero => simp [interMass]
        | succ n => simp only [Nat.add_sub_cancel] at *; nlinarith
  simp only [interMass, List.sum_replicate, nsmul_eq_mul, Nat.mul_one]
  have ho := hones q
  cases q with
  | zero => simp [interMass]
  | succ q => simp only [Nat.add_sub_cancel] at *; nlinarith

/-- Accumulation of the local column bound controls every pair of prefix positions. -/
theorem drift_lower (m : ℕ) (xs : List DriftStep)
    (h : ∀ s ∈ xs, LegalStep m s) :
    (m - 1 : ℕ) * (drift xs).natAbs ≤ traceCost xs := by
  induction xs with
  | nil => simp [drift, traceCost]
  | cons s xs ih =>
      obtain ⟨hl, hr, hc⟩ := h s (by simp)
      have ht := ih (fun t ht => h t (by simp [ht]))
      have htriangle : ((s.left : ℤ) - s.right + drift xs).natAbs ≤
          ((s.left : ℤ) - s.right).natAbs + (drift xs).natAbs :=
        Int.natAbs_add_le _ _
      by_cases he : s.left = s.right
      · simp only [drift, List.map_cons, List.sum_cons, he, sub_self,
          zero_add, traceCost] at *
        omega
      · have hone : ((s.left : ℤ) - s.right).natAbs = 1 := by
          have hlv : s.left = 0 ∨ s.left = 1 := by omega
          have hrv : s.right = 0 ∨ s.right = 1 := by omega
          rcases hlv with hlv | hlv <;> rcases hrv with hrv | hrv
          · exact (he (hlv.trans hrv.symm)).elim
          · norm_num [hlv, hrv]
          · norm_num [hlv, hrv]
          · exact (he (hlv.trans hrv.symm)).elim
        have hb := hc he
        rw [hone] at htriangle
        have hm := Nat.mul_le_mul_left (m - 1) htriangle
        simp only [drift, List.map_cons, List.sum_cons, traceCost] at *
        nlinarith

theorem prefix_band (m K : ℕ) (hm : 2 ≤ m) (pre post : List DriftStep)
    (h : ∀ s ∈ pre ++ post, LegalStep m s)
    (hcost : traceCost (pre ++ post) ≤ K) :
    (drift pre).natAbs ≤ K / (m - 1) := by
  have hb := drift_lower m pre (fun s hs => h s (by simp [hs]))
  have hp : traceCost pre ≤ K := by
    simp only [traceCost, List.map_append, List.sum_append] at hcost ⊢
    omega
  apply (Nat.le_div_iff_mul_le (by omega : 0 < m - 1)).mpr
  simpa [Nat.mul_comm] using hb.trans hp

end NormalizedSP
