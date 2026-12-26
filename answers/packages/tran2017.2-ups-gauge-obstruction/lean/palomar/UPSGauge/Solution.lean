module
public import Mathlib

@[expose] public section

/-!
The scorer uses global additive Needleman–Wunsch alignment. Existing padding gaps are erased before each call. Algorithm 7
uses a separate positive-numerator guard. The nonpositive branch performs no
quotient.
-/
namespace UPSGaugeChallenge

open scoped BigOperators

structure Scoring (α : Type) where
  sub : α → α → ℚ
  left : α → ℚ
  right : α → ℚ

abbrev Column (α : Type) := Option α × Option α

def gauge {α : Type} (s : Scoring α) (c : ℚ) : Scoring α where
  sub x y := s.sub x y + 2 * c
  left x := s.left x + c
  right y := s.right y + c

def colScore {α : Type} (s : Scoring α) : Column α → ℚ
  | (some x, some y) => s.sub x y
  | (some x, none) => s.left x
  | (none, some y) => s.right y
  | (none, none) => 0

def colMass {α : Type} : Column α → ℚ
  | (some _, some _) => 2
  | (some _, none) => 1
  | (none, some _) => 1
  | (none, none) => 0

def score {α : Type} (s : Scoring α) (a : List (Column α)) : ℚ :=
  (a.map (colScore s)).sum

def mass {α : Type} (a : List (Column α)) : ℚ := (a.map colMass).sum

def rowL {α : Type} (a : List (Column α)) : List α := a.filterMap Prod.fst

def rowR {α : Type} (a : List (Column α)) : List α := a.filterMap Prod.snd

/-- Literal global additive Needleman--Wunsch maximum. -/
def nw {α : Type} (s : Scoring α) : List α → List α → ℚ
  | [], [] => 0
  | x :: xs, [] => s.left x + nw s xs []
  | [], y :: ys => s.right y + nw s [] ys
  | x :: xs, y :: ys =>
      max (s.sub x y + nw s xs ys)
        (max (s.left x + nw s xs (y :: ys))
          (s.right y + nw s (x :: xs) ys))
termination_by xs ys => xs.length + ys.length

def optimum {α : Type} (s : Scoring α) (a : List (Column α)) : ℚ :=
  nw s (rowL a) (rowR a)

/-- Reoptimize each of the three source partitions, including the singleton. -/
def partitionTerms {α : Type} (s : Scoring α) (pre : List (Column α)) :
    List (Column α) → List ℚ
  | [] => []
  | p :: rest =>
      (optimum s pre + optimum s [p] + optimum s rest) ::
        partitionTerms s (pre ++ [p]) rest

@[simp] theorem mass_append {α : Type} (a b : List (Column α)) :
    mass (a ++ b) = mass a + mass b := by simp [mass]

@[simp] theorem mass_cons {α : Type} (p : Column α) (a : List (Column α)) :
    mass (p :: a) = colMass p + mass a := by simp [mass]

/-- The guarded source operation. The else branch contains no division. -/
def guardedRatio (d q : ℚ) : ℚ := if 0 < q then q / d else 0

def ups {α : Type} (s : Scoring α) (a : List (Column α)) : ℚ :=
  ((partitionTerms s [] a).map (guardedRatio (optimum s a))).sum / a.length

/-- Pairwise projection erases double-gap columns before evaluating the repair. -/
def project {α : Type} (a : List (Column α)) : List (Column α) :=
  a.filter (fun p => p.1.isSome || p.2.isSome)

/-- Nonnegative total loss from the exact pair optimum. -/
def regret {α : Type} (s : Scoring α) (a : List (Column α)) : ℚ :=
  optimum s a - score s a

@[simp] theorem score_nil {α : Type} (s : Scoring α) : score s [] = 0 := by
  simp [score]

@[simp] theorem score_cons {α : Type} (s : Scoring α) (p : Column α)
    (a : List (Column α)) : score s (p :: a) = colScore s p + score s a := by
  simp [score]

@[simp] theorem score_append {α : Type} (s : Scoring α)
    (a b : List (Column α)) : score s (a ++ b) = score s a + score s b := by
  simp [score]

@[simp] theorem rowL_append {α : Type} (a b : List (Column α)) :
    rowL (a ++ b) = rowL a ++ rowL b := by simp [rowL]

@[simp] theorem rowR_append {α : Type} (a b : List (Column α)) :
    rowR (a ++ b) = rowR a ++ rowR b := by simp [rowR]

theorem diag_step {α : Type} (s : Scoring α) (x y : α) (xs ys : List α) :
    s.sub x y + nw s xs ys ≤ nw s (x :: xs) (y :: ys) := by
  rw [nw]
  exact le_max_left _ _

theorem left_step {α : Type} (s : Scoring α) (x : α) (xs ys : List α) :
    s.left x + nw s xs ys ≤ nw s (x :: xs) ys := by
  cases ys with
  | nil => simp [nw]
  | cons y ys =>
      rw [nw]
      exact le_trans (le_max_left _ _) (le_max_right _ _)

theorem right_step {α : Type} (s : Scoring α) (y : α) (xs ys : List α) :
    s.right y + nw s xs ys ≤ nw s xs (y :: ys) := by
  cases xs with
  | nil => simp [nw]
  | cons x xs =>
      rw [nw]
      exact le_trans (le_max_right _ _) (le_max_right _ _)

/-- Every literal padded alignment is bounded by the stated NW recursion. -/
theorem score_le_optimum {α : Type} (s : Scoring α) (a : List (Column α)) :
    score s a ≤ optimum s a := by
  induction a with
  | nil => simp [score, optimum, rowL, rowR, List.filterMap, nw]
  | cons p a ih =>
      rcases p with ⟨x, y⟩
      cases x with
      | none =>
          cases y with
          | none => simpa [score, colScore, optimum, rowL, rowR] using ih
          | some y =>
              exact (by
                simpa [score, colScore, optimum, rowL, rowR] using
                  (le_trans (add_le_add_right ih (s.right y))
                    (right_step s y (rowL a) (rowR a))))
      | some x =>
          cases y with
          | none =>
              exact (by
                simpa [score, colScore, optimum, rowL, rowR] using
                  (le_trans (add_le_add_right ih (s.left x))
                    (left_step s x (rowL a) (rowR a))))
          | some y =>
              exact (by
                simpa [score, colScore, optimum, rowL, rowR] using
                  (le_trans (add_le_add_right ih (s.sub x y))
                    (diag_step s x y (rowL a) (rowR a))))

/-- NW attains its maximum on a concrete finite column list. -/
theorem nw_attained {α : Type} (s : Scoring α) (xs ys : List α) :
    ∃ a : List (Column α), rowL a = xs ∧ rowR a = ys ∧ score s a = nw s xs ys := by
  have aux : ∀ n : ℕ, ∀ xs ys : List α, xs.length + ys.length = n →
      ∃ a : List (Column α), rowL a = xs ∧ rowR a = ys ∧ score s a = nw s xs ys := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
        intro xs ys hn
        cases xs with
        | nil =>
            cases ys with
            | nil => exact ⟨[], by simp [rowL], by simp [rowR], by simp [score, nw]⟩
            | cons y ys =>
                obtain ⟨a, hl, hr, hs⟩ := ih ys.length (by simp at hn; omega) [] ys (by simp)
                refine ⟨(none, some y) :: a, ?_, ?_, ?_⟩
                · simpa [rowL] using hl
                · simpa [rowR] using congrArg (List.cons y) hr
                · simp [colScore, hs, nw]
        | cons x xs =>
            cases ys with
            | nil =>
                obtain ⟨a, hl, hr, hs⟩ := ih xs.length (by simp at hn; omega) xs [] (by simp)
                refine ⟨(some x, none) :: a, ?_, ?_, ?_⟩
                · simpa [rowL] using congrArg (List.cons x) hl
                · simpa [rowR] using hr
                · simp [colScore, hs, nw]
            | cons y ys =>
                obtain ⟨a, al, ar, ha⟩ := ih (xs.length + ys.length)
                  (by simp at hn; omega) xs ys rfl
                obtain ⟨b, bl, br, hb⟩ := ih (xs.length + (y :: ys).length)
                  (by simp at hn; simp; omega) xs (y :: ys) rfl
                obtain ⟨d, dl, dr, hd⟩ := ih ((x :: xs).length + ys.length)
                  (by simp at hn; simp; omega) (x :: xs) ys rfl
                by_cases hdiag : max (s.left x + nw s xs (y :: ys))
                    (s.right y + nw s (x :: xs) ys) ≤ s.sub x y + nw s xs ys
                · refine ⟨(some x, some y) :: a, ?_, ?_, ?_⟩
                  · simpa [rowL] using congrArg (List.cons x) al
                  · simpa [rowR] using congrArg (List.cons y) ar
                  · simp [colScore, ha, nw, max_eq_left hdiag]
                · have hout : s.sub x y + nw s xs ys ≤
                      max (s.left x + nw s xs (y :: ys))
                        (s.right y + nw s (x :: xs) ys) := le_of_lt (lt_of_not_ge hdiag)
                  by_cases hl : s.right y + nw s (x :: xs) ys ≤ s.left x + nw s xs (y :: ys)
                  · refine ⟨(some x, none) :: b, ?_, ?_, ?_⟩
                    · simpa [rowL] using congrArg (List.cons x) bl
                    · simpa [rowR] using br
                    · simp [colScore, hb, nw, max_eq_left hl]
                      simpa [max_eq_left hl] using hout
                  · refine ⟨(none, some y) :: d, ?_, ?_, ?_⟩
                    · simpa [rowL] using dl
                    · simpa [rowR] using congrArg (List.cons y) dr
                    · simp [colScore, hd, nw,
                        max_eq_right (le_of_lt (lt_of_not_ge hl))]
                      simpa [max_eq_right (le_of_lt (lt_of_not_ge hl))] using hout
  exact aux (xs.length + ys.length) xs ys rfl

theorem score_gauge {α : Type} (s : Scoring α) (c : ℚ) (a : List (Column α)) :
    score (gauge s c) a = score s a + c * mass a := by
  induction a with
  | nil => simp [score, mass]
  | cons p a ih =>
      rcases p with ⟨x, y⟩
      cases x <;> cases y <;>
        simp [score, mass, colScore, colMass, gauge] at ih ⊢ <;> linarith

theorem mass_rows {α : Type} (a : List (Column α)) :
    mass a = (rowL a).length + (rowR a).length := by
  induction a with
  | nil => simp [mass, rowL, rowR]
  | cons p a ih =>
      rcases p with ⟨x, y⟩
      cases x <;> cases y <;> simp [mass, colMass, rowL, rowR] at ih ⊢ <;> linarith

/-- The gauge shift leaves all pairwise comparisons unchanged. -/
theorem score_order_gauge {α : Type} (s : Scoring α) (c : ℚ)
    (a b : List (Column α)) (hl : rowL a = rowL b) (hr : rowR a = rowR b) :
    score (gauge s c) a ≤ score (gauge s c) b ↔ score s a ≤ score s b := by
  rw [score_gauge, score_gauge, mass_rows, mass_rows, hl, hr]
  exact add_le_add_iff_right _

theorem nw_gauge {α : Type} (s : Scoring α) (c : ℚ) (xs ys : List α) :
    nw (gauge s c) xs ys = nw s xs ys + c * ((xs.length : ℚ) + ys.length) := by
  obtain ⟨a, al, ar, ha⟩ := nw_attained s xs ys
  obtain ⟨b, bl, br, hb⟩ := nw_attained (gauge s c) xs ys
  have h1 := score_le_optimum (gauge s c) a
  have h2 := score_le_optimum s b
  rw [score_gauge, mass_rows, al, ar, ha] at h1
  rw [score_gauge, mass_rows, bl, br] at hb
  simp only [optimum, al, ar] at h1
  simp only [optimum, bl, br] at h2
  linarith

theorem optimum_gauge {α : Type} (s : Scoring α) (c : ℚ) (a : List (Column α)) :
    optimum (gauge s c) a = optimum s a + c * mass a := by
  simpa [optimum, mass_rows] using nw_gauge s c (rowL a) (rowR a)

/-- Concatenating optimal subalignments proves the partition inequality. -/
theorem optimum_append_le {α : Type} (s : Scoring α) (a b : List (Column α)) :
    optimum s a + optimum s b ≤ optimum s (a ++ b) := by
  obtain ⟨u, ul, ur, hu⟩ := nw_attained s (rowL a) (rowR a)
  obtain ⟨v, vl, vr, hv⟩ := nw_attained s (rowL b) (rowR b)
  have h := score_le_optimum s (u ++ v)
  simpa [score_append, optimum, ul, ur, vl, vr, hu, hv] using h

theorem partition_bound {α : Type} (s : Scoring α) (pre rest : List (Column α))
    (p : Column α) :
    optimum s pre + optimum s [p] + optimum s rest ≤ optimum s (pre ++ p :: rest) := by
  have h1 := optimum_append_le s pre [p]
  have h2 := optimum_append_le s (pre ++ [p]) rest
  simpa [List.append_assoc] using le_trans (add_le_add_left h1 (optimum s rest)) h2

theorem terms_bound {α : Type} (s : Scoring α) (pre a : List (Column α)) :
    ∀ q ∈ partitionTerms s pre a, q ≤ optimum s (pre ++ a) := by
  induction a generalizing pre with
  | nil => simp [partitionTerms]
  | cons p a ih =>
      intro q hq
      simp only [partitionTerms, List.mem_cons] at hq
      rcases hq with rfl | hq
      · exact partition_bound s pre a p
      · simpa [List.append_assoc] using ih (pre ++ [p]) q hq

theorem terms_length {α : Type} (s : Scoring α) (pre a : List (Column α)) :
    (partitionTerms s pre a).length = a.length := by
  induction a generalizing pre with
  | nil => simp [partitionTerms]
  | cons p a ih => simp [partitionTerms, ih]

/-- Every partition receives exactly the same consumed-residue offset. -/
theorem partitionTerms_gauge {α : Type} (s : Scoring α) (c : ℚ)
    (pre a : List (Column α)) :
    partitionTerms (gauge s c) pre a =
      (partitionTerms s pre a).map (fun q => q + c * mass (pre ++ a)) := by
  induction a generalizing pre with
  | nil => simp [partitionTerms]
  | cons p a ih =>
      simp only [partitionTerms, optimum_gauge, ih, List.map_cons,
        List.append_assoc, List.singleton_append]
      congr 1
      simp only [mass_append, mass_cons]
      simp only [mass, List.map_nil, List.sum_nil]
      ring

/-- No quotient is reached when the full optimum is nonpositive. -/
theorem nonpositive_branch_skipped {α : Type} (s : Scoring α) (a : List (Column α))
    (hd : optimum s a ≤ 0) (q : ℚ) (hq : q ∈ partitionTerms s [] a) :
    ¬ 0 < q := by
  have hb := terms_bound s [] a q hq
  simp only [List.nil_append] at hb
  exact not_lt_of_ge (le_trans hb hd)

theorem ups_nonpositive {α : Type} (s : Scoring α) (a : List (Column α))
    (hd : optimum s a ≤ 0) : ups s a = 0 := by
  unfold ups
  have hz : ((partitionTerms s [] a).map (guardedRatio (optimum s a))).sum = 0 := by
    apply List.sum_eq_zero
    intro z hz
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hz
    simp [guardedRatio, nonpositive_branch_skipped s a hd q hq]
  rw [hz]
  simp

/-- Any nonempty pair can be flattened without changing its alignment rankings. -/
theorem exists_flat_pair_gauge {α : Type} (s : Scoring α) (xs ys : List α)
    (hm : 0 < (xs.length : ℚ) + ys.length) :
    ∃ c : ℚ, ∀ a : List (Column α), rowL a = xs → rowR a = ys →
      ups (gauge s c) a = 0 := by
  refine ⟨-(max 0 (nw s xs ys) + 1) / ((xs.length : ℚ) + ys.length), ?_⟩
  intro a hl hr
  apply ups_nonpositive
  rw [optimum_gauge, mass_rows, hl, hr]
  have he : (-(max 0 (nw s xs ys) + 1) / ((xs.length : ℚ) + ys.length)) *
      ((xs.length : ℚ) + ys.length) = -(max 0 (nw s xs ys) + 1) := by
    field_simp [ne_of_gt hm]
  rw [he]
  have h := le_max_right (0 : ℚ) (nw s xs ys)
  simp only [optimum, hl, hr]
  linarith

/-- A common gauge makes every pair from an arbitrary finite input list flat. -/
theorem exists_flat_finite_family {α : Type} (s : Scoring α)
    (inputs : List (List α × List α))
    (hn : ∀ p ∈ inputs, 0 < p.1.length + p.2.length) :
    ∃ c : ℚ, ∀ a : List (Column α), (rowL a, rowR a) ∈ inputs →
      ups (gauge s c) a = 0 := by
  let ds : List ℚ := inputs.map (fun p => max 0 (nw s p.1 p.2))
  have hds : ∀ d ∈ ds, 0 ≤ d := by
    intro d hd
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hd
    exact le_max_left _ _
  have hsum : 0 ≤ ds.sum := List.sum_nonneg hds
  have hmem : ∀ d ∈ ds, d ≤ ds.sum := by
    have aux : ∀ l : List ℚ, (∀ d ∈ l, 0 ≤ d) → ∀ d ∈ l, d ≤ l.sum := by
      intro l
      induction l with
      | nil => simp
      | cons x l ih =>
          intro hall d hd
          have hx : 0 ≤ x := hall x (by simp)
          have ht : ∀ y ∈ l, 0 ≤ y := by intro y hy; exact hall y (by simp [hy])
          simp only [List.mem_cons] at hd
          rcases hd with rfl | hd
          · have hh := List.sum_nonneg ht
            simp only [List.sum_cons]
            linarith
          · have hh := ih ht d hd
            simp only [List.sum_cons]
            linarith
    exact aux ds hds
  refine ⟨-(ds.sum + 1), ?_⟩
  intro a ha
  have hD : nw s (rowL a) (rowR a) ≤ ds.sum := by
    exact le_trans (le_max_right 0 _) (hmem _ (List.mem_map.mpr ⟨(rowL a, rowR a), ha, rfl⟩))
  have hmNat := hn (rowL a, rowR a) ha
  have hm : (1 : ℚ) ≤ (rowL a).length + (rowR a).length := by
    have hnat : 1 ≤ (rowL a).length + (rowR a).length := Nat.succ_le_iff.mpr hmNat
    exact_mod_cast hnat
  have hp : 0 ≤ (ds.sum + 1) * ((rowL a).length + (rowR a).length - 1 : ℚ) :=
    mul_nonneg (by linarith) (sub_nonneg.mpr hm)
  apply ups_nonpositive
  rw [optimum_gauge, mass_rows]
  unfold optimum
  nlinarith

def familyUPS {α : Type} (s : Scoring α) (pairs : List (List (Column α))) : ℚ :=
  (pairs.map (ups s)).sum / pairs.length

theorem family_zero_of_pair_zero {α : Type} (s : Scoring α)
    (pairs : List (List (Column α))) (h : ∀ a ∈ pairs, ups s a = 0) :
    familyUPS s pairs = 0 := by
  unfold familyUPS
  have hz : (pairs.map (ups s)).sum = 0 := by
    apply List.sum_eq_zero
    intro z hz
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hz
    exact h a ha
  rw [hz]
  simp

def weightedScore {α ι : Type} [Fintype ι] (s : Scoring α)
    (w : ι → ℚ) (a : ι → List (Column α)) : ℚ := ∑ i, w i * score s (a i)

theorem weightedScore_gauge {α ι : Type} [Fintype ι] (s : Scoring α) (c : ℚ)
    (w : ι → ℚ) (a : ι → List (Column α)) :
    weightedScore (gauge s c) w a = weightedScore s w a + c * ∑ i, w i * mass (a i) := by
  unfold weightedScore
  simp only [score_gauge]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  ring

theorem weighted_order_gauge {α ι : Type} [Fintype ι] (s : Scoring α) (c : ℚ)
    (w : ι → ℚ) (a b : ι → List (Column α))
    (hl : ∀ i, rowL (a i) = rowL (b i)) (hr : ∀ i, rowR (a i) = rowR (b i)) :
    weightedScore (gauge s c) w a ≤ weightedScore (gauge s c) w b ↔
      weightedScore s w a ≤ weightedScore s w b := by
  have hm : (∑ i, w i * mass (a i)) = ∑ i, w i * mass (b i) := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [mass_rows, mass_rows, hl i, hr i]
  rw [weightedScore_gauge, weightedScore_gauge, hm]
  exact add_le_add_iff_right _

/-- The additive repair is nonnegative and zero exactly on pairwise optima. -/
theorem regret_nonnegative {α : Type} (s : Scoring α) (a : List (Column α)) :
    0 ≤ regret s a := sub_nonneg.mpr (score_le_optimum s a)

theorem regret_zero_iff {α : Type} (s : Scoring α) (a : List (Column α)) :
    regret s a = 0 ↔ score s a = optimum s a := by
  rw [regret, sub_eq_zero, eq_comm]

theorem regret_gauge {α : Type} (s : Scoring α) (c : ℚ) (a : List (Column α)) :
    regret (gauge s c) a = regret s a := by
  rw [regret, regret, optimum_gauge, score_gauge]
  ring

theorem project_rows_score {α : Type} (s : Scoring α) (a : List (Column α)) :
    rowL (project a) = rowL a ∧ rowR (project a) = rowR a ∧
      score s (project a) = score s a := by
  induction a with
  | nil => simp [project, rowL, rowR, score]
  | cons p a ih =>
      rcases p with ⟨x, y⟩
      cases x <;> cases y <;> simp_all [project, rowL, rowR, score, colScore]

theorem regret_projection {α : Type} (s : Scoring α) (a : List (Column α)) :
    regret s (project a) = regret s a := by
  obtain ⟨hl, hr, hs⟩ := project_rows_score s a
  simp only [regret, optimum, hl, hr, hs]

/-- Repair equals a fixed input constant minus the ordinary pair score. -/
theorem regret_order {α : Type} (s : Scoring α) (a b : List (Column α))
    (hl : rowL a = rowL b) (hr : rowR a = rowR b) :
    regret s a ≤ regret s b ↔ score s b ≤ score s a := by
  unfold regret optimum
  rw [hl, hr]
  constructor <;> intro h <;> linarith

/-- Sum of reoptimized singleton-column scores. -/
def singletonScore {α : Type} (s : Scoring α) (a : List (Column α)) : ℚ :=
  (a.map (fun p => optimum s [p])).sum

@[simp] theorem singletonScore_cons {α : Type} (s : Scoring α)
    (p : Column α) (a : List (Column α)) :
    singletonScore s (p :: a) = optimum s [p] + singletonScore s a := by
  simp [singletonScore]

@[simp] theorem singletonScore_append {α : Type} (s : Scoring α)
    (a b : List (Column α)) :
    singletonScore s (a ++ b) = singletonScore s a + singletonScore s b := by
  simp [singletonScore]

theorem singletonScore_le_optimum {α : Type} (s : Scoring α) (a : List (Column α)) :
    singletonScore s a ≤ optimum s a := by
  induction a with
  | nil => simp [singletonScore, optimum, rowL, rowR, List.filterMap, nw]
  | cons p a ih =>
      have h := optimum_append_le s [p] a
      simp only [List.singleton_append] at h
      rw [singletonScore_cons]
      exact le_trans (add_le_add_right ih (optimum s [p])) h

theorem terms_lower_singletonScore {α : Type} (s : Scoring α)
    (pre a : List (Column α)) :
    ∀ q ∈ partitionTerms s pre a, singletonScore s (pre ++ a) ≤ q := by
  induction a generalizing pre with
  | nil => simp [partitionTerms]
  | cons p a ih =>
      intro q hq
      simp only [partitionTerms, List.mem_cons] at hq
      rcases hq with rfl | hq
      · have hp := singletonScore_le_optimum s pre
        have ha := singletonScore_le_optimum s a
        simp only [singletonScore_append, singletonScore_cons]
        linarith
      · simpa [List.append_assoc] using ih (pre ++ [p]) q hq

/-- A telescoping lower bound on the sum of the source's partition defects. -/
theorem partition_deficit_lower {α : Type} (s : Scoring α)
    (pre a : List (Column α)) :
    optimum s (pre ++ a) - optimum s pre - singletonScore s a ≤
      ((partitionTerms s pre a).map (fun q => optimum s (pre ++ a) - q)).sum := by
  induction a generalizing pre with
  | nil => simp [partitionTerms, singletonScore]
  | cons p a ih =>
      have ht := ih (pre ++ [p])
      have hc := optimum_append_le s (pre ++ [p]) a
      simp only [List.append_assoc, List.singleton_append] at ht hc
      simp only [partitionTerms, List.map_cons, List.sum_cons, singletonScore_cons]
      linarith

theorem sum_le_length_mul (l : List ℚ) (b : ℚ) (h : ∀ x ∈ l, x ≤ b) :
    l.sum ≤ (l.length : ℚ) * b := by
  revert h
  induction l with
  | nil => intro h; simp
  | cons x l ih =>
      intro h
      have hx : x ≤ b := h x (by simp)
      have hh : ∀ y ∈ l, y ≤ b := by intro y hy; exact h y (by simp [hy])
      have ht := ih hh
      simp only [List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
      nlinarith

/-- A score retaining the source's partition losses but removing its quotient. -/
def projectedDeficit {α : Type} (s : Scoring α) (a : List (Column α)) : ℚ :=
  let b := project a
  ((partitionTerms s [] b).map (fun q => optimum s b - q)).sum

theorem projectedDeficit_nonnegative {α : Type} (s : Scoring α)
    (a : List (Column α)) : 0 ≤ projectedDeficit s a := by
  unfold projectedDeficit
  apply List.sum_nonneg
  intro d hd
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hd
  apply sub_nonneg.mpr
  simpa using terms_bound s [] (project a) q hq

theorem projectedDeficit_bounds {α : Type} (s : Scoring α) (a : List (Column α)) :
    optimum s (project a) - singletonScore s (project a) ≤ projectedDeficit s a ∧
    projectedDeficit s a ≤ (project a).length *
      (optimum s (project a) - singletonScore s (project a)) := by
  constructor
  · have h := partition_deficit_lower s [] (project a)
    simpa [projectedDeficit, optimum, rowL, rowR, List.filterMap, nw] using h
  · have h := sum_le_length_mul
        ((partitionTerms s [] (project a)).map (fun q => optimum s (project a) - q))
        (optimum s (project a) - singletonScore s (project a)) (by
          intro d hd
          obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hd
          have hb := terms_lower_singletonScore s [] (project a) q hq
          simp only [List.nil_append] at hb
          linarith)
    simpa [projectedDeficit, terms_length] using h

theorem singleton_normal {α : Type} (s : Scoring α)
    (h : ∀ x y, s.left x + s.right y ≤ s.sub x y) (p : Column α) :
    optimum s [p] = colScore s p := by
  rcases p with ⟨x, y⟩
  cases x with
  | none => cases y <;> simp [optimum, rowL, rowR, List.filterMap, nw, colScore]
  | some x =>
      cases y with
      | none => simp [optimum, rowL, rowR, List.filterMap, nw, colScore]
      | some y =>
          simp only [optimum, rowL, rowR, List.filterMap_cons, List.filterMap_nil,
            nw, colScore, add_zero]
          exact max_eq_left (max_le (h x y) (by simpa [add_comm] using h x y))

theorem singletonScore_normal {α : Type} (s : Scoring α)
    (h : ∀ x y, s.left x + s.right y ≤ s.sub x y) (a : List (Column α)) :
    singletonScore s a = score s a := by
  induction a with
  | nil => simp [singletonScore]
  | cons p a ih => simp [singletonScore_cons, singleton_normal s h, ih]

/-- Under ordinary singleton scoring, the repair certifies pairwise optimality. -/
theorem projectedDeficit_regret_bounds {α : Type} (s : Scoring α)
    (h : ∀ x y, s.left x + s.right y ≤ s.sub x y) (a : List (Column α)) :
    regret s a ≤ projectedDeficit s a ∧
      projectedDeficit s a ≤ (project a).length * regret s a := by
  have hb := projectedDeficit_bounds s a
  have hs := singletonScore_normal s h (project a)
  have hr := regret_projection s a
  rw [hs] at hb
  change regret s (project a) ≤ projectedDeficit s a ∧
    projectedDeficit s a ≤ (project a).length * regret s (project a) at hb
  simpa only [hr] using hb

theorem projectedDeficit_zero_iff {α : Type} (s : Scoring α)
    (h : ∀ x y, s.left x + s.right y ≤ s.sub x y) (a : List (Column α)) :
    projectedDeficit s a = 0 ↔ score s a = optimum s a := by
  obtain ⟨hl, hu⟩ := projectedDeficit_regret_bounds s h a
  constructor
  · intro hz
    rw [hz] at hl
    have hr : regret s a = 0 := le_antisymm hl (regret_nonnegative s a)
    exact (regret_zero_iff s a).mp hr
  · intro he
    have hr := (regret_zero_iff s a).mpr he
    rw [hr, mul_zero] at hu
    exact le_antisymm hu (projectedDeficit_nonnegative s a)

theorem projectedDeficit_singleton_zero {α : Type} (s : Scoring α) (p : Column α) :
    projectedDeficit s [p] = 0 := by
  rcases p with ⟨x, y⟩
  cases x <;> cases y <;>
    simp [projectedDeficit, project, partitionTerms, optimum, rowL, rowR, List.filterMap, nw]

/-- Exact scoring-class boundary for the replacement's zero-loss certificate. -/
theorem projectedDeficit_certifies_iff {α : Type} (s : Scoring α) :
    (∀ a : List (Column α), projectedDeficit s a = 0 ↔ score s a = optimum s a) ↔
      (∀ x y, s.left x + s.right y ≤ s.sub x y) := by
  constructor
  · intro hall x y
    have he : s.sub x y = nw s [x] [y] := by
      have h := (hall [(some x, some y)]).mp
        (projectedDeficit_singleton_zero s (some x, some y))
      simpa [score, colScore, optimum, rowL, rowR] using h
    have hl : s.left x + s.right y ≤ nw s [x] [y] := by
      simpa [score, colScore, optimum, rowL, rowR] using
        score_le_optimum s [(some x, none), (none, some y)]
    rw [← he] at hl
    exact hl
  · intro h a
    exact projectedDeficit_zero_iff s h a

theorem projectedDeficit_gauge {α : Type} (s : Scoring α) (c : ℚ)
    (a : List (Column α)) : projectedDeficit (gauge s c) a = projectedDeficit s a := by
  dsimp only [projectedDeficit]
  rw [partitionTerms_gauge, optimum_gauge]
  simp only [List.nil_append, List.map_map, Function.comp_def]
  have hc : ∀ q : ℚ, (optimum s (project a) + c * mass (project a)) -
      (q + c * mass (project a)) = optimum s (project a) - q := by intro q; ring
  simp only [hc]

theorem project_idempotent {α : Type} (a : List (Column α)) :
    project (project a) = project a := by
  induction a with
  | nil => simp [project]
  | cons p a ih =>
      rcases p with ⟨x, y⟩
      cases x <;> cases y <;> simp_all [project]

theorem projectedDeficit_projection {α : Type} (s : Scoring α)
    (a : List (Column α)) : projectedDeficit s (project a) = projectedDeficit s a := by
  simp only [projectedDeficit, project_idempotent]

theorem projectedDeficit_blank_insert {α : Type} (s : Scoring α)
    (a b : List (Column α)) :
    projectedDeficit s (a ++ (none, none) :: b) = projectedDeficit s (a ++ b) := by
  have hp : project (a ++ (none, none) :: b) = project (a ++ b) := by
    simp [project]
  simp only [projectedDeficit, hp]

-- The strict reversal is the central, completely concrete source-model witness.
def unitScores : Scoring Bool where
  sub x y := if x = y then 1 else -1
  left _ := -1
  right _ := -1

def candidateA : List (Column Bool) :=
  [(some true, none), (some true, some true), (some true, some true), (none, some true)]

def candidateB : List (Column Bool) :=
  [(some true, some true), (some true, none), (some true, none),
   (none, some true), (none, some true)]

def cMinus : ℚ := -9 / 20
def cPlus : ℚ := 9 / 20

theorem witness_rows : rowL candidateA = [true, true, true] ∧
    rowR candidateA = [true, true, true] ∧
    rowL candidateB = [true, true, true] ∧ rowR candidateB = [true, true, true] := by
  decide

theorem witness_base_values : optimum unitScores candidateA = 3 ∧
    score unitScores candidateA = 0 ∧ score unitScores candidateB = -3 ∧
    partitionTerms unitScores [] candidateA = [0, 0, 0, 0] ∧
    partitionTerms unitScores [] candidateB = [3, 0, -3, -3, 0] := by
  norm_num [optimum, score, partitionTerms, candidateA, candidateB, rowL, rowR, List.filterMap,
    nw, colScore, unitScores]

theorem witness_conventional_signs :
    (gauge unitScores cMinus).sub true true = 1/10 ∧
    (gauge unitScores cMinus).sub true false = -19/10 ∧
    (gauge unitScores cMinus).left true = -29/20 ∧
    (gauge unitScores cPlus).sub true true = 19/10 ∧
    (gauge unitScores cPlus).sub true false = -1/10 ∧
    (gauge unitScores cPlus).left true = -11/20 := by
  norm_num [gauge, unitScores, cMinus, cPlus]

theorem witness_positive_optima :
    optimum (gauge unitScores cMinus) candidateA = 3/10 ∧
    optimum (gauge unitScores cPlus) candidateA = 57/10 := by
  norm_num [optimum, gauge, unitScores, cMinus, cPlus, candidateA, rowL, rowR, List.filterMap, nw]

theorem witness_ups_values :
    ups (gauge unitScores cMinus) candidateA = 0 ∧
    ups (gauge unitScores cMinus) candidateB = 1/5 ∧
    ups (gauge unitScores cPlus) candidateA = 9/19 ∧
    ups (gauge unitScores cPlus) candidateB = 37/95 := by
  norm_num [ups, guardedRatio, optimum, partitionTerms, candidateA, candidateB,
    rowL, rowR, List.filterMap, nw, gauge, unitScores, cMinus, cPlus]

/-- Both denominators are positive. Signs of all conventional scores are retained. -/
theorem strict_gauge_reversal :
    ups (gauge unitScores cMinus) candidateA < ups (gauge unitScores cMinus) candidateB ∧
    ups (gauge unitScores cPlus) candidateB < ups (gauge unitScores cPlus) candidateA := by
  rcases witness_ups_values with ⟨ha, hb, hc, hd⟩
  rw [ha, hb, hc, hd]
  norm_num

theorem witness_true_gap (c : ℚ) :
    score (gauge unitScores c) candidateA - score (gauge unitScores c) candidateB = 3 := by
  norm_num [score, colScore, candidateA, candidateB, gauge, unitScores]
  ring

/-- The true alignment-score preference holds for every shift. -/
theorem witness_true_preference (c : ℚ) :
    score (gauge unitScores c) candidateB < score (gauge unitScores c) candidateA := by
  norm_num [score, colScore, candidateA, candidateB, gauge, unitScores]
  linarith

theorem witness_repaired_values (c : ℚ) :
    projectedDeficit (gauge unitScores c) candidateA = 12 ∧
    projectedDeficit (gauge unitScores c) candidateB = 18 := by
  rw [projectedDeficit_gauge, projectedDeficit_gauge]
  norm_num [projectedDeficit, project, optimum, partitionTerms, candidateA, candidateB,
    rowL, rowR, List.filterMap, nw, unitScores]

theorem witness_padding_changes_ups :
    ups (gauge unitScores cPlus) (candidateA ++ [(none, none)]) = 11/19 ∧
    ups (gauge unitScores cPlus) candidateA = 9/19 := by
  norm_num [ups, guardedRatio, optimum, partitionTerms, candidateA,
    rowL, rowR, List.filterMap, nw, gauge, unitScores, cPlus]

/-- Actual MSA columns and all unordered row pairs, including repeated rows. -/
def msaWord {α : Type} {n : ℕ} (a : List (Fin n → Option α)) (i : Fin n) : List α :=
  a.filterMap (fun p => p i)

def msaPairs (n : ℕ) : List (Fin n × Fin n) :=
  (List.finRange n).flatMap (fun i =>
    (List.finRange n).filterMap (fun j => if i < j then some (i, j) else none))

def pairColumns {α : Type} {n : ℕ} (a : List (Fin n → Option α))
    (ij : Fin n × Fin n) : List (Column α) := a.map (fun p => (p ij.1, p ij.2))

def msaUPS {α : Type} {n : ℕ} (s : Scoring α) (a : List (Fin n → Option α)) : ℚ :=
  familyUPS s ((msaPairs n).map (pairColumns a))

theorem msaPairs_three : msaPairs 3 = [(0, 1), (0, 2), (1, 2)] := by decide

def msaSP {α : Type} {n : ℕ} (s : Scoring α) (a : List (Fin n → Option α)) : ℚ :=
  ((msaPairs n).map (fun ij => score s (pairColumns a ij))).sum

def liftThree (a : List (Column Bool)) : List (Fin 3 → Option Bool) :=
  a.map (fun p i => if i.val = 0 then p.1 else p.2)

/-- These are legal three-row MSAs of the same words, with no all-gap columns. -/
theorem witness_msa_valid :
    (∀ i : Fin 3, msaWord (liftThree candidateA) i = [true, true, true]) ∧
    (∀ i : Fin 3, msaWord (liftThree candidateB) i = [true, true, true]) ∧
    (∀ p ∈ liftThree candidateA, ∃ i : Fin 3, p i ≠ none) ∧
    (∀ p ∈ liftThree candidateB, ∃ i : Fin 3, p i ≠ none) := by
  decide

theorem witness_msa_ups_values :
    msaUPS (gauge unitScores cMinus) (liftThree candidateA) = 1/3 ∧
    msaUPS (gauge unitScores cMinus) (liftThree candidateB) = 7/15 ∧
    msaUPS (gauge unitScores cPlus) (liftThree candidateA) = 37/57 ∧
    msaUPS (gauge unitScores cPlus) (liftThree candidateB) = 169/285 := by
  norm_num [msaUPS, familyUPS, msaPairs_three, pairColumns, liftThree,
    ups, guardedRatio, optimum, partitionTerms, candidateA, candidateB,
    rowL, rowR, List.filterMap, nw, gauge, unitScores, cMinus, cPlus]

theorem witness_msa_strict_reversal :
    msaUPS (gauge unitScores cMinus) (liftThree candidateA) <
      msaUPS (gauge unitScores cMinus) (liftThree candidateB) ∧
    msaUPS (gauge unitScores cPlus) (liftThree candidateB) <
      msaUPS (gauge unitScores cPlus) (liftThree candidateA) := by
  rcases witness_msa_ups_values with ⟨ha, hb, hc, hd⟩
  rw [ha, hb, hc, hd]
  norm_num

theorem witness_msa_true_gap (c : ℚ) :
    msaSP (gauge unitScores c) (liftThree candidateA) -
      msaSP (gauge unitScores c) (liftThree candidateB) = 6 := by
  norm_num [msaSP, msaPairs_three, pairColumns, liftThree,
    score, colScore, candidateA, candidateB, gauge, unitScores]
  ring

def replicateRows {n : ℕ} (f : Fin n → Bool) (a : List (Column Bool)) :
    List (Fin n → Option Bool) :=
  a.map (fun p i => if f i then p.1 else p.2)

def mixedPairs {n : ℕ} (f : Fin n → Bool) : List (Fin n × Fin n) :=
  (msaPairs n).filter (fun ij => f ij.1 != f ij.2)

theorem replicated_valid {n : ℕ} (f : Fin n → Bool)
    (ht : ∃ i, f i = true) (hf : ∃ i, f i = false) :
    (∀ i, msaWord (replicateRows f candidateA) i = [true, true, true]) ∧
    (∀ i, msaWord (replicateRows f candidateB) i = [true, true, true]) ∧
    (∀ p ∈ replicateRows f candidateA, ∃ i, p i ≠ none) ∧
    (∀ p ∈ replicateRows f candidateB, ∃ i, p i ≠ none) := by
  obtain ⟨i, hi⟩ := ht
  obtain ⟨j, hj⟩ := hf
  have cover : ∀ z : Column Bool, z.1 ≠ none ∨ z.2 ≠ none →
      ∃ k, (if f k then z.1 else z.2) ≠ none := by
    intro z hz
    rcases hz with hz | hz
    · exact ⟨i, by simpa [hi]⟩
    · exact ⟨j, by simpa [hj]⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k
    cases h : f k <;> simp [msaWord, replicateRows, candidateA, h]
  · intro k
    cases h : f k <;> simp [msaWord, replicateRows, candidateB, h]
  · intro p hp
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hp
    exact cover z (by simp [candidateA] at hz; rcases hz with rfl|rfl|rfl <;> simp)
  · intro p hp
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hp
    exact cover z (by simp [candidateB] at hz; rcases hz with rfl|rfl|rfl <;> simp)

theorem mixed_pos {n : ℕ} (f : Fin n → Bool)
    (ht : ∃ i, f i = true) (hf : ∃ i, f i = false) :
    0 < (mixedPairs f).length ∧ 0 < (msaPairs n).length := by
  obtain ⟨i, hi⟩ := ht
  obtain ⟨j, hj⟩ := hf
  have h : ∃ u v, u < v ∧ f u ≠ f v := by
    rcases lt_trichotomy i j with lt|eq|gt
    · exact ⟨i,j,lt,by simp [hi,hj]⟩
    · exact False.elim (by subst j; simp [hi] at hj)
    · exact ⟨j,i,gt,by simp [hi,hj]⟩
  obtain ⟨u,v,hl,hn⟩ := h
  have hm : (u,v) ∈ msaPairs n := by
    apply List.mem_flatMap.mpr
    exact ⟨u, by simp, List.mem_filterMap.mpr ⟨v, by simp, by simp [hl]⟩⟩
  have hmix : (u,v) ∈ mixedPairs f := List.mem_filter.mpr ⟨hm, by simpa using hn⟩
  exact ⟨List.length_pos_of_mem hmix, List.length_pos_of_mem hm⟩

def choosePair (u v : Bool) (a : List (Column Bool)) : List (Column Bool) :=
  a.map (fun p => (if u then p.1 else p.2, if v then p.1 else p.2))

theorem replicated_sum {n : ℕ} (f : Fin n → Bool) (v : List (Column Bool) → ℚ)
    (k : ℚ) (hk : ∀ a b, v (choosePair a b candidateA) - v (choosePair a b candidateB) =
      if a != b then k else 0) :
    ((msaPairs n).map (fun ij => v (pairColumns (replicateRows f candidateA) ij))).sum -
      ((msaPairs n).map (fun ij => v (pairColumns (replicateRows f candidateB) ij))).sum =
      (mixedPairs f).length * k := by
  unfold mixedPairs
  induction msaPairs n with
  | nil => simp
  | cons p l ih =>
    simp only [List.map_cons, List.sum_cons, List.filter_cons]
    have hp : v (pairColumns (replicateRows f candidateA) p) -
        v (pairColumns (replicateRows f candidateB) p) =
        if f p.1 != f p.2 then k else 0 := by
      simpa [pairColumns, replicateRows, choosePair, List.map_map, Function.comp_def] using
        hk (f p.1) (f p.2)
    split <;> rename_i h <;> simp [h] at hp
    · simp only [List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      linarith
    · linarith

theorem replicated_values {n : ℕ} (f : Fin n → Bool) (c : ℚ) :
    msaUPS (gauge unitScores cMinus) (replicateRows f candidateA) -
      msaUPS (gauge unitScores cMinus) (replicateRows f candidateB) =
      (mixedPairs f).length * (-1/5 : ℚ) / (msaPairs n).length ∧
    msaUPS (gauge unitScores cPlus) (replicateRows f candidateA) -
      msaUPS (gauge unitScores cPlus) (replicateRows f candidateB) =
      (mixedPairs f).length * (8/95 : ℚ) / (msaPairs n).length ∧
    msaSP (gauge unitScores c) (replicateRows f candidateA) -
      msaSP (gauge unitScores c) (replicateRows f candidateB) =
      (mixedPairs f).length * (3 : ℚ) := by
  simp only [msaUPS, familyUPS, List.length_map, List.map_map, Function.comp_def,
    ← sub_div, msaSP]
  refine ⟨?_, ?_, ?_⟩
  · congr 1
    apply replicated_sum
    intro a b
    cases a <;> cases b <;>
      norm_num [choosePair, ups, guardedRatio, optimum, partitionTerms, candidateA, candidateB,
        rowL, rowR, List.filterMap, nw, gauge, unitScores, cMinus]
  · congr 1
    apply replicated_sum
    intro a b
    cases a <;> cases b <;>
      norm_num [choosePair, ups, guardedRatio, optimum, partitionTerms, candidateA, candidateB,
        rowL, rowR, List.filterMap, nw, gauge, unitScores, cPlus]
  · apply replicated_sum
    intro a b
    cases a <;> cases b <;>
      norm_num [choosePair, score, colScore, candidateA, candidateB, gauge, unitScores] <;> ring

theorem replicated_reversal {n : ℕ} (f : Fin n → Bool)
    (ht : ∃ i, f i = true) (hf : ∃ i, f i = false) (c : ℚ) :
    msaUPS (gauge unitScores cMinus) (replicateRows f candidateA) <
      msaUPS (gauge unitScores cMinus) (replicateRows f candidateB) ∧
    msaUPS (gauge unitScores cPlus) (replicateRows f candidateB) <
      msaUPS (gauge unitScores cPlus) (replicateRows f candidateA) ∧
    msaSP (gauge unitScores c) (replicateRows f candidateB) <
      msaSP (gauge unitScores c) (replicateRows f candidateA) := by
  obtain ⟨hm,hn⟩ := mixed_pos f ht hf
  obtain ⟨hmn,hpl,hsp⟩ := replicated_values f c
  constructor
  · apply sub_neg.mp
    rw [hmn]
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity) (by norm_num)) (by positivity)
  constructor
  · apply sub_pos.mp
    rw [hpl]
    positivity
  · apply sub_pos.mp
    rw [hsp]
    positivity

def msaDeficit {α : Type} {n : ℕ} (s : Scoring α) (a : List (Fin n → Option α)) : ℚ :=
  ((msaPairs n).map (fun ij => projectedDeficit s (pairColumns a ij))).sum

theorem replicated_deficit {n : ℕ} (f : Fin n → Bool) (c : ℚ) :
    msaDeficit (gauge unitScores c) (replicateRows f candidateA) -
      msaDeficit (gauge unitScores c) (replicateRows f candidateB) =
      (mixedPairs f).length * (-6 : ℚ) := by
  unfold msaDeficit
  apply replicated_sum
  intro a b
  rw [projectedDeficit_gauge, projectedDeficit_gauge]
  cases a <;> cases b <;>
    norm_num [choosePair, projectedDeficit, project, optimum, partitionTerms,
      candidateA, candidateB, rowL, rowR, List.filterMap, nw, unitScores]

end UPSGaugeChallenge
