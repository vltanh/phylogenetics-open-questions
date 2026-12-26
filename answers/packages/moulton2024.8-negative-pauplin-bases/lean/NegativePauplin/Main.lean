import NegativePauplin.Defs

namespace NegativePauplin
open scoped BigOperators

/-- Lemma 2.1: the singleton/pair cut identity, checked on a literal unordered edge. -/
theorem pair_cut_column {α : Type*} [DecidableEq α] (u v x y : α)
    (huv : u ≠ v) (hxy : x ≠ y) :
    (if ((u = x ∨ u = y) ∧ ¬(v = x ∨ v = y)) ∨
        ((v = x ∨ v = y) ∧ ¬(u = x ∨ u = y)) then (1 : ℝ) else 0) =
      (if u = x ∨ v = x then (1 : ℝ) else 0) +
      (if u = y ∨ v = y then (1 : ℝ) else 0) -
      2 * (if (u = x ∧ v = y) ∨ (u = y ∧ v = x) then (1 : ℝ) else 0) := by
  by_cases hux : u = x <;> by_cases huy : u = y <;>
    by_cases hvx : v = x <;> by_cases hvy : v = y <;> simp_all <;> norm_num

@[simp] theorem cut_core_zero {m : ℕ} (w : Weight m) : cutMap w (core 0) = degA w := by
  simp [cutMap, core]
@[simp] theorem cut_core_one {m : ℕ} (w : Weight m) : cutMap w (core 1) = degB w := by
  simp [cutMap, core]
@[simp] theorem cut_core_two {m : ℕ} (w : Weight m) : cutMap w (core 2) = degC w := by
  simp [cutMap, core]
@[simp] theorem cut_stem {m : ℕ} (w : Weight m) (i : Fin m) :
    cutMap w (stem i) = degLeaf w i := rfl
@[simp] theorem cut_left {m : ℕ} (w : Weight m) (i : Fin m) :
    cutMap w (left i) = degB w + degLeaf w i - 2 * w (left i) := rfl
@[simp] theorem cut_right {m : ℕ} (w : Weight m) (i : Fin m) :
    cutMap w (right i) = degC w + degLeaf w i - 2 * w (right i) := rfl
@[simp] theorem cut_pair {m : ℕ} (w : Weight m) (p : LeafPair m) :
    cutMap w (pair p) = degLeaf w p.1.1 + degLeaf w p.1.2 - 2 * w (pair p) := rfl

@[simp] theorem recoverLeft_cutMap {m : ℕ} (w : Weight m) (i : Fin m) :
    recoverLeft (cutMap w) i = w (left i) := by
  simp only [recoverLeft, cut_core_one, cut_stem, cut_left]
  ring
@[simp] theorem recoverRight_cutMap {m : ℕ} (w : Weight m) (i : Fin m) :
    recoverRight (cutMap w) i = w (right i) := by
  simp only [recoverRight, cut_core_two, cut_stem, cut_right]
  ring
@[simp] theorem recoverPair_cutMap {m : ℕ} (w : Weight m) (p : LeafPair m) :
    recoverPair (cutMap w) p = w (pair p) := by
  simp only [recoverPair, cut_stem, cut_pair]
  ring
@[simp] theorem recoverStem_cutMap {m : ℕ} (w : Weight m) (i : Fin m) :
    recoverStem (cutMap w) i = w (stem i) := by
  rw [recoverStem, show recoverPair (cutMap w) = (fun p => w (pair p)) from funext (recoverPair_cutMap w)]
  simp only [cut_stem, recoverLeft_cutMap, recoverRight_cutMap,
    degLeaf]
  ring

/-- Theorem 2.1: the explicit reconstruction is a left inverse on all pair coordinates. -/
theorem reconstruct_cutMap {m : ℕ} (w : Weight m) : reconstruct (cutMap w) = w := by
  funext x
  rcases x with i | i
  · fin_cases i <;>
      simp [reconstruct, residualA, residualB, residualC, degA, degB, degC] <;> ring_nf <;> rfl
  · rcases i with i | i
    · simpa [reconstruct, stem] using recoverStem_cutMap w i
    · rcases i with i | i
      · simpa [reconstruct, left] using recoverLeft_cutMap w i
      · rcases i with i | p
        · simpa [reconstruct, right] using recoverRight_cutMap w i
        · simpa [reconstruct, pair] using recoverPair_cutMap w p

@[simp] theorem degA_reconstruct {m : ℕ} (z : Weight m) :
    degA (reconstruct z) = z (core 0) := by
  simp [degA, reconstruct, core, stem, residualA]
  ring
@[simp] theorem degB_reconstruct {m : ℕ} (z : Weight m) :
    degB (reconstruct z) = z (core 1) := by
  simp [degB, reconstruct, core, left, residualB]
  ring
@[simp] theorem degC_reconstruct {m : ℕ} (z : Weight m) :
    degC (reconstruct z) = z (core 2) := by
  simp [degC, reconstruct, core, right, residualC]
  ring
@[simp] theorem degLeaf_reconstruct {m : ℕ} (z : Weight m) (i : Fin m) :
    degLeaf (reconstruct z) i = z (stem i) := by
  simp [degLeaf, reconstruct, stem, left, right, pair, recoverStem]
  ring

/-- Theorem 2.1: reconstruction also realizes every vector of cut values. -/
theorem cutMap_reconstruct {m : ℕ} (z : Weight m) : cutMap (reconstruct z) = z := by
  funext x
  rcases x with i | i
  · fin_cases i <;> simp [cutMap, core]
  · rcases i with i | i
    · simpa [cutMap, stem] using degLeaf_reconstruct z i
    · rcases i with i | i
      · simp [cutMap, left, reconstruct, recoverLeft]
        ring
      · rcases i with i | p
        · simp [cutMap, right, reconstruct, recoverRight]
          ring
        · simp [cutMap, pair, reconstruct, recoverPair]
          ring

/-- Theorem 2.1: the square cut matrix is invertible; no rank hypothesis is assumed. -/
theorem cutMap_bijective (m : ℕ) : Function.Bijective (@cutMap m) := by
  constructor
  · intro w w' h
    have := congrArg (@reconstruct m) h
    simpa only [reconstruct_cutMap] using this
  · intro z
    exact ⟨reconstruct z, cutMap_reconstruct z⟩

/-- Each leaf is incident with exactly m-1 of the ascending leaf-pair coordinates. -/
theorem incidentPair_constant {m : ℕ} (i : Fin m) (a : ℝ) :
    incidentPair (fun _ : LeafPair m => a) i = ((m : ℝ) - 1) * a := by
  classical
  let f : Fin m × Fin m → ℝ := fun p =>
    if p.1 = i ∨ p.2 = i then a else 0
  have hsub : incidentPair (fun _ : LeafPair m => a) i =
      ∑ p : Fin m × Fin m, if p.1 < p.2 then f p else 0 := by
    unfold incidentPair
    change (∑ p : LeafPair m, f p.1) = _
    rw [← Finset.sum_subtype (Finset.univ.filter (fun p : Fin m × Fin m => p.1 < p.2))
      (by intro p; simp) f]
    rw [Finset.sum_filter]
  have hterm : ∀ x y : Fin m, (if x < y then f (x,y) else 0) =
      (if x < y then (if x = i then a else 0) else 0) +
      (if x < y then (if y = i then a else 0) else 0) := by
    intro x y
    dsimp [f]
    by_cases h : x < y
    · have hne : x ≠ y := ne_of_lt h
      by_cases hx : x = i <;> by_cases hy : y = i <;> simp_all
    · simp [h]
  have hfirst :
      (∑ x : Fin m, ∑ y : Fin m, if x < y then (if x = i then a else 0) else 0) =
      ∑ y : Fin m, if i < y then a else 0 := by
    have hx : ∀ x : Fin m,
        (∑ y : Fin m, if x < y then (if x = i then a else 0) else 0) =
        if x = i then (∑ y : Fin m, if i < y then a else 0) else 0 := by
      intro x
      by_cases h : x = i
      · subst x; simp
      · simp [h]
    simp_rw [hx]
    simp
  have hsecond :
      (∑ x : Fin m, ∑ y : Fin m, if x < y then (if y = i then a else 0) else 0) =
      ∑ x : Fin m, if x < i then a else 0 := by
    rw [Finset.sum_comm]
    have hy : ∀ y : Fin m,
        (∑ x : Fin m, if x < y then (if y = i then a else 0) else 0) =
        if y = i then (∑ x : Fin m, if x < i then a else 0) else 0 := by
      intro y
      by_cases h : y = i
      · subst y; simp
      · simp [h]
    simp_rw [hy]
    simp
  have hboth : ∀ j : Fin m,
      (if i < j then a else 0) + (if j < i then a else 0) =
      a - (if j = i then a else 0) := by
    intro j
    rcases lt_trichotomy i j with h | h | h
    · simp [h, not_lt.mpr h.le, h.ne']
    · simp [h]
    · simp [h, not_lt.mpr h.le, h.ne]
  rw [hsub, Fintype.sum_prod_type]
  simp_rw [hterm, Finset.sum_add_distrib]
  rw [hfirst, hsecond, ← Finset.sum_add_distrib]
  simp_rw [hboth]
  simp [Finset.sum_sub_distrib]
  ring

/-- Theorem 3.1: the displayed pair vector solves every cut equation. -/
theorem witness_cutMap (m : ℕ) : cutMap (witness m) = (fun _ => 1) := by
  funext x
  have hA : degA (witness m) = 1 := by
    simp [degA, witness, core, stem]
    ring
  have hB : degB (witness m) = 1 := by
    simp [degB, witness, core, left]
    ring
  have hC : degC (witness m) = 1 := by
    simp [degC, witness, core, right]
    ring
  have hL : ∀ i : Fin m, degLeaf (witness m) i = 1 := by
    intro i
    simp only [degLeaf, witness, stem, left, right, pair]
    rw [incidentPair_constant]
    ring
  rcases x with i | i
  · fin_cases i <;> simp [cutMap, hA, hB, hC]
  · rcases i with i | i
    · simpa [cutMap] using hL i
    · rcases i with i | i
      · simp [cutMap, hB, hL, witness, left]
      · rcases i with i | p
        · simp [cutMap, hC, hL, witness, right]
        · simp [cutMap, hL, witness, pair]

/-- The row-sum vector of any right inverse is the displayed vector. -/
theorem unique_unit_solution {m : ℕ} (w : Weight m)
    (h : cutMap w = (fun _ => 1)) : w = witness m := by
  apply (cutMap_bijective m).1
  exact h.trans (witness_cutMap m).symm

/-- Theorem 3.1: the bad coefficient has an explicit quadratic magnitude. -/
theorem witness_coefficient (m : ℕ) :
    gammaBC (witness m) = -((m : ℝ) + 2) * (m - 1) / 8 := by
  simp [gammaBC, witness, core]
  ring

/-- Theorem 3.1: every n=m+3 >=5 has a negative coefficient. -/
theorem witness_negative {m : ℕ} (hm : 2 ≤ m) : gammaBC (witness m) < 0 := by
  rw [witness_coefficient]
  have h : (2 : ℝ) ≤ m := by exact_mod_cast hm
  nlinarith

/-- A quantitative form of unbounded negativity, requiring no asymptotic reasoning. -/
theorem witness_unbounded (k : ℕ) : gammaBC (witness (8 * k + 2)) < -(k : ℝ) := by
  rw [witness_coefficient]
  push_cast
  nlinarith [show (0 : ℝ) ≤ k by positivity, sq_nonneg (k : ℝ)]

/-- Corollary 3.2: a bad coefficient produces a bad score with every weight strictly positive. -/
theorem positive_normalized_below {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : ι → ℝ) (i : ι) (B : ℝ) (hi : f i < B) :
    ∃ a : ι → ℝ, (∀ j, 0 < a j) ∧ (∑ j, a j) = 1 ∧ (∑ j, a j * f j) < B := by
  classical
  let g : ι → ℝ := fun j => f j - B
  let G : ℝ := ∑ j, g j
  let e : ℝ := -g i / (2 * (1 + |G|))
  let D : ℝ := 1 + (Fintype.card ι : ℝ) * e
  have hgi : g i < 0 := by dsimp [g]; linarith
  have he : 0 < e := by
    dsimp [e]
    exact div_pos (neg_pos.mpr hgi) (by positivity)
  have hD : 0 < D := by dsimp [D]; positivity
  let a : ι → ℝ := fun j => ((if j = i then 1 else 0) + e) / D
  have ha : ∀ j, 0 < a j := by
    intro j
    dsimp [a]
    apply div_pos _ hD
    split_ifs <;> linarith
  have hasum : (∑ j, a j) = 1 := by
    dsimp [a]
    rw [← Finset.sum_div]
    simp [Finset.sum_add_distrib, nsmul_eq_mul, D, ne_of_gt hD]
  have hG : G < 1 + |G| := by linarith [le_abs_self G]
  have heg : e * G < -g i / 2 := by
    have h := mul_lt_mul_of_pos_left hG he
    have heq : e * (1 + |G|) = -g i / 2 := by
      dsimp [e]
      have habs : 1 + |G| ≠ 0 := ne_of_gt (by positivity : (0 : ℝ) < 1 + |G|)
      field_simp [habs] <;> ring
    rw [heq] at h
    exact h
  have hraw : g i + e * G < 0 := by linarith
  have hscore : (∑ j, a j * g j) = (g i + e * G) / D := by
    calc
      (∑ j, a j * g j) =
          (∑ j, ((if j = i then g j else 0) + e * g j)) / D := by
        rw [Finset.sum_div]
        apply Finset.sum_congr rfl
        intro j hj
        dsimp [a]
        split_ifs <;> ring
      _ = (g i + e * G) / D := by
        simp [Finset.sum_add_distrib, ← Finset.mul_sum, G]
  have hneg : (∑ j, a j * g j) < 0 := by
    rw [hscore]
    exact div_neg_of_neg_of_pos hraw hD
  refine ⟨a, ha, hasum, ?_⟩
  have hshift : (∑ j, a j * g j) = (∑ j, a j * f j) - B := by
    dsimp [g]
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hasum, one_mul]
  rw [hshift] at hneg
  linarith

/-- Corollary 3.2: arbitrarily negative scores persist for strictly positive normalized weights. -/
theorem positive_weights_unbounded (k : ℕ) :
    ∃ a : Weight (8 * k + 2), (∀ j, 0 < a j) ∧ (∑ j, a j) = 1 ∧
      (∑ j, a j * gammaAtC (witness (8 * k + 2)) j) < -(k : ℝ) := by
  apply positive_normalized_below _ (core 1) _
  simpa [gammaAtC, gammaBC, core] using witness_unbounded k

/-- The sum of degrees counts every non-loop pair coordinate twice. -/
theorem sum_edgeDegree {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    (u v : E → V) (w : E → ℝ) (h : ∀ e, u e ≠ v e) :
    (∑ x, edgeDegree u v w x) = 2 * ∑ e, w e := by
  classical
  unfold edgeDegree
  rw [Finset.sum_comm]
  have hrow : ∀ e : E,
      (∑ x : V, if u e = x ∨ v e = x then w e else 0) = 2 * w e := by
    intro e
    have hi : ∀ x : V, (if u e = x ∨ v e = x then w e else 0) =
        (if u e = x then w e else 0) + (if v e = x then w e else 0) := by
      intro x
      have huv := h e
      by_cases hu : u e = x <;> by_cases hv : v e = x <;> simp_all
    simp_rw [hi]
    simp [Finset.sum_add_distrib, eq_comm]
    ring
  simp_rw [hrow]
  rw [Finset.mul_sum]

/-- Lemma 4.1: singleton cut equations determine the total pair mass. -/
theorem unit_degrees_total {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    (u v : E → V) (w : E → ℝ) (h : ∀ e, u e ≠ v e)
    (hd : ∀ x, edgeDegree u v w x = 1) :
    (∑ e, w e) = (Fintype.card V : ℝ) / 2 := by
  have hs := sum_edgeDegree u v w h
  simp only [hd, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hs
  linarith

/-- Lemma 4.1: a two-taxon cut of value one fixes its pair coordinate at one half. -/
theorem unit_pair_half {V E : Type*} [Fintype E] [DecidableEq V]
    (u v : E → V) (w : E → ℝ) (hd : ∀ x, edgeDegree u v w x = 1)
    (e : E) (hc : pairCutValue u v w e = 1) : w e = 1 / 2 := by
  unfold pairCutValue at hc
  rw [hd, hd] at hc
  linarith

/-- Theorem 4.2: more prescribed two-taxon cuts than taxa force a negative coordinate. -/
theorem pair_density_obstruction {V E : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] (u v : E → V) (w : E → ℝ)
    (selected : Finset E) (he : ∀ e, u e ≠ v e)
    (hd : ∀ x, edgeDegree u v w x = 1)
    (hp : ∀ e ∈ selected, pairCutValue u v w e = 1)
    (hq : Fintype.card V < selected.card) : ∃ e, w e < 0 := by
  classical
  by_contra hn
  have hnonneg : ∀ e, 0 ≤ w e := by
    intro e
    exact le_of_not_gt (fun hlt => hn ⟨e, hlt⟩)
  have hsum : (∑ e ∈ selected, w e) ≤ ∑ e, w e := by
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ selected)
      (fun e _ _ => hnonneg e)
  have hhalf : (∑ e ∈ selected, w e) = (selected.card : ℝ) / 2 := by
    calc
      (∑ e ∈ selected, w e) = ∑ _e ∈ selected, (1 / 2 : ℝ) := by
        apply Finset.sum_congr rfl
        intro e he'
        exact unit_pair_half u v w hd e (hp e he')
      _ = (selected.card : ℝ) / 2 := by simp [nsmul_eq_mul, div_eq_mul_inv]
  rw [hhalf, unit_degrees_total u v w he hd] at hsum
  have hq' : (Fintype.card V : ℝ) < selected.card := by exact_mod_cast hq
  linarith

/-- The all-singleton-and-pair-only maximum-size systems exceed the density bound for n >= 6. -/
theorem pair_only_dense {n : ℕ} (hn : 6 ≤ n) : n < n.choose 2 - n := by
  rw [Nat.choose_two_right]
  have hs : n - 1 + 1 = n := Nat.sub_add_cancel (by omega)
  have hp : 4 * n + 2 ≤ n * (n - 1) := by nlinarith
  omega

end NegativePauplin
