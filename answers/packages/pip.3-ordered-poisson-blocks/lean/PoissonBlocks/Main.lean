module

public import PoissonBlocks.Defs

set_option autoImplicit false

open scoped BigOperators
@[expose] public section

namespace PoissonBlocks

/-- A spatial interval removes a contiguous subsequence in the coordinate order. -/
theorem interval_contiguous {n : ℕ} (x : Fin n → ℝ) (order : Monotone x)
    (lo hi : ℝ) (i j k : Fin n) (ij : i ≤ j) (jk : j ≤ k)
    (first : lo < x i) (last : x k < hi) :
    lo < x j ∧ x j < hi := by
  exact ⟨first.trans_le (order ij), (order jk).trans_lt last⟩

private theorem update_slice {C : Type} (xs : List C) (D : ℕ → ℝ)
    (piece : Piece C) (i : ℕ) (hi : i ≤ xs.length) :
    update xs D piece i =
      ∑ t ∈ Finset.range (i + 1), D t * pieceEmission piece ((xs.take i).drop t) := by
  cases piece with
  | cell m w =>
    simp only [update, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro t _
    simp only [pieceEmission, cellEmission, List.length_drop, List.length_take,
      min_eq_left hi]
    ring
  | atom ext prob =>
    cases i with
    | zero => simp [update, pieceEmission, mul_comm]
    | succ i =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      have empty : (xs.take (i + 1)).drop (i + 1) = [] :=
        List.drop_eq_nil_of_le (by simp)
      have early : ∑ t ∈ Finset.range i,
          D t * pieceEmission (.atom ext prob) ((xs.take (i + 1)).drop t) = 0 := by
        apply Finset.sum_eq_zero
        intro t ht
        have len : 2 ≤ ((xs.take (i + 1)).drop t).length := by
          simp only [List.length_drop, List.length_take, min_eq_left hi]
          have := Finset.mem_range.mp ht
          omega
        cases hs : (xs.take (i + 1)).drop t with
        | nil => simp [hs] at len
        | cons x ys =>
          cases ys with
          | nil => simp [hs] at len
          | cons y ys => simp [pieceEmission]
      have one :
          pieceEmission (.atom ext prob) ((xs.take (i + 1)).drop i) =
            (match xs[i]? with | none => 0 | some c => prob c) := by
        have len : ((xs.take (i + 1)).drop i).length = 1 := by
          simp [List.length_drop, List.length_take, min_eq_left hi]
        cases hs : (xs.take (i + 1)).drop i with
        | nil => simp [hs] at len
        | cons x ys =>
          cases ys with
          | nil =>
            have he : xs[i]? = some x := by
              have lookup := congrArg (fun l : List C => l[0]?) hs
              simpa [List.getElem?_drop, List.getElem?_take_of_succ] using lookup
            simp [pieceEmission, he]
          | cons y ys => simp [hs] at len
      rw [early, one, empty]
      unfold update
      simp only [pieceEmission, zero_add]
      cases xs[i]? <;> ring

private theorem update_cuts {C : Type} (xs : List C) (D : ℕ → ℝ)
    (piece : Piece C) (i : Fin (xs.length + 1)) :
    update xs D piece i = ∑ t : Fin (xs.length + 1), D t * cutWeight xs piece t i := by
  have hi : (i : ℕ) ≤ xs.length := Nat.lt_succ_iff.mp i.isLt
  rw [update_slice xs D piece i hi]
  let f (t : ℕ) := D t * if t ≤ (i : ℕ) then
    pieceEmission piece ((xs.take i).drop t) else 0
  change _ = ∑ t : Fin (xs.length + 1), f t
  rw [Fin.sum_univ_eq_sum_range]
  calc
    _ = ∑ t ∈ Finset.range ((i : ℕ) + 1), f t := by
      apply Finset.sum_congr rfl
      intro t ht
      simp [f, Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)]
    _ = _ := Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hi)) (by
      intro t _ hout
      have h : ¬ t ≤ (i : ℕ) := by simpa [Nat.lt_succ_iff] using hout
      simp [f, h])

private theorem fold_cuts {C : Type} (xs : List C) (pieces : List (Piece C))
    (initial : ℕ → ℝ) (i : Fin (xs.length + 1)) :
    pieces.foldl (update xs) initial i =
      ∑ t : Fin (xs.length + 1), initial t * allocationWeight xs pieces t i := by
  induction pieces generalizing initial with
  | nil =>
    simp only [List.foldl_nil, allocationWeight, mul_ite, mul_one, mul_zero]
    simp
  | cons p ps ih =>
    rw [List.foldl_cons, ih]
    simp only [allocationWeight, Finset.mul_sum]
    calc
      _ = ∑ mid : Fin (xs.length + 1), ∑ t : Fin (xs.length + 1),
          initial t * (cutWeight xs p t mid * allocationWeight xs ps mid i) := by
        apply Finset.sum_congr rfl
        intro mid _
        rw [update_cuts, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro t _
        ring
      _ = _ := Finset.sum_comm

/-- The forward recurrence equals the explicit sum over all ordered cuts. -/
theorem ordered_forward {C : Type} (pieces : List (Piece C)) (xs : List C) :
    forward pieces xs = allocationWeight xs pieces 0 ⟨xs.length, Nat.lt_succ_self _⟩ := by
  let finish : Fin (xs.length + 1) := ⟨xs.length, Nat.lt_succ_self _⟩
  change pieces.foldl (update xs) (fun i => if i = 0 then 1 else 0) finish =
    allocationWeight xs pieces 0 finish
  rw [fold_cuts]
  simp only [ite_mul, one_mul, zero_mul]
  simp [Fin.val_eq_zero_iff]

/-- With one cell there is the original ordered Poisson factorial likelihood. -/
theorem single_cell_likelihood {C : Type} (mass : ℝ) (intensity : C → ℝ)
    (xs : List C) :
    forward [.cell mass intensity] xs =
      Real.exp (-mass) * (xs.map intensity).prod / (Nat.factorial xs.length : ℝ) := by
  simp only [forward, List.foldl_cons, List.foldl_nil, update]
  rw [Finset.sum_eq_single 0]
  · simp [List.take_length, mul_div_assoc]
  · intro t _ ht
    simp [ht]
  · simp

/-- The point-birth weight is the integral of survival over the last eligible interval. -/
theorem tail_mass_integrated (lambda mu length : ℝ)
    (positiveDeath : 0 < mu) (_nonnegativeLength : 0 ≤ length) :
    (∫ t in (0:ℝ)..length, lambda * Real.exp (-mu*t)) =
      tailMass lambda mu length := by
  have d (t : ℝ) :
      HasDerivAt (fun u => (lambda * Real.exp (-mu * u)) / (-mu))
        (lambda * Real.exp (-mu * t)) t := by
    have hd := (((hasDerivAt_id t).const_mul (-mu)).exp.const_mul lambda).div_const (-mu)
    convert hd using 1 <;> simp only [id_eq, mul_one]
    field_simp [positiveDeath.ne']
  have continuous : Continuous (fun t : ℝ => lambda * Real.exp (-mu * t)) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => d t) (continuous.intervalIntegrable 0 length)]
  simp [tailMass]
  ring

/-- A prior-reversible proposal takes only the likelihood ratio at an event move. -/
theorem prior_acceptance_balance (pxy pyx priorx priory lx ly : ℝ)
    (hx : 0 < lx) (hy : 0 < ly)
    (priorBalance : priorx*pxy = priory*pyx) :
    priorx * flow lx pxy (ly/lx) = priory * flow ly pyx (lx/ly) := by
  have hmin (a b : ℝ) (ha : 0 < a) :
      a * min 1 (b / a) = min a b := by
    rw [mul_min_of_nonneg 1 (b / a) ha.le, mul_one]
    congr 1
    field_simp [ha.ne']
  calc
    _ = (priorx * pxy) * min lx ly := by
      unfold flow
      rw [← hmin lx ly hx]
      ring
    _ = (priory * pyx) * min ly lx := by rw [priorBalance, min_comm]
    _ = _ := by
      unfold flow
      rw [← hmin ly lx hy]
      ring

/-- Uniform elementary alignment moves require the forward/reverse count ratio. -/
theorem alignment_acceptance_balance (dx dy : ℕ) (lx ly : ℝ)
    (hx : 0 < lx) (hy : 0 < ly) (moveX : 0 < dx) (moveY : 0 < dy) :
    flow lx (1/(dx : ℝ)) (ly/lx*((dx : ℝ)/dy)) =
      flow ly (1/(dy : ℝ)) (lx/ly*((dy : ℝ)/dx)) := by
  have dx0 : (0 : ℝ) < dx := by exact_mod_cast moveX
  have dy0 : (0 : ℝ) < dy := by exact_mod_cast moveY
  have changeFlow (a b d e : ℝ) (ha : 0 < a) (hd : 0 < d) (he : 0 < e) :
      flow a (1 / d) (b / a * (d / e)) = min (a / d) (b / e) := by
    unfold flow
    rw [mul_min_of_nonneg 1 (b / a * (d / e))
      (mul_nonneg ha.le (div_nonneg zero_le_one hd.le))]
    congr 1 <;> field_simp [ha.ne', hd.ne', he.ne']
  rw [changeFlow lx ly _ _ hx dx0 dy0, changeFlow ly lx _ _ hy dy0 dx0, min_comm]

end PoissonBlocks
