module

public import TourDefect.Defs
import Mathlib.Tactic

@[expose] public section
namespace TourDefect

variable {X : Type*}

private theorem path_pivot (w : Table X) (pre : List X) (a : X) (tail : List X) :
    pathCost w (pre ++ a :: tail) = pathCost w (pre ++ [a]) + pathCost w (a :: tail) := by
  induction pre with
  | nil => simp [pathCost]
  | cons x xs ih =>
    cases xs with
    | nil => simp [pathCost]
    | cons y ys =>
      simp only [List.cons_append, pathCost] at ih ⊢
      linarith

private theorem centered_tri {d : Table X} {r : X} {eps : ℝ} (h : RootDefectLE d r eps)
    {i j k : X} (ir : i ≠ r) (jr : j ≠ r) (kr : k ≠ r)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    centered d r i k ≤ max (centered d r i j) (centered d r j k) + eps := by
  have ht := h i j k ir jr kr ij ik jk
  unfold centered
  rcases le_total (d i j + d r k) (d j k + d r i) with h | h
  · rw [max_eq_right h] at ht
    exact le_trans (by linarith : _ ≤ d j k - d r j - d r k + eps) (by gcongr; exact le_max_right ..)
  · rw [max_eq_left h] at ht
    exact le_trans (by linarith : _ ≤ d i j - d r i - d r j + eps) (by gcongr; exact le_max_left ..)

/-- Deleting the first greedy vertex from any competing order loses at least the
greedy edge, up to one defect if both neighbours of the deletion are present. -/
private theorem deletion {d : Table X} {r x y : X} {eps : ℝ} (hd : ∀ i j, d i j = d j i)
    (hl : RootDefectLE d r eps) (pre tail : List X)
    (un : (pre ++ x :: tail).Nodup) (nr : r ∉ pre ++ x :: tail)
    (nonempty : pre ++ tail ≠ [])
    (nearest : ∀ z ∈ pre ++ tail, centered d r x y ≤ centered d r x z) :
    centered d r x y + pathCost (centered d r) (pre ++ tail) ≤
      pathCost (centered d r) (pre ++ x :: tail) +
        (if pre = [] ∨ tail = [] then 0 else eps) := by
  classical
  have sym (i j) : centered d r i j = centered d r j i := by unfold centered; rw [hd i j]; ring
  rcases pre.eq_nil_or_concat with rfl | ⟨p, u, rfl⟩
  · cases tail with
    | nil => simp at nonempty
    | cons v vs =>
      simpa [pathCost] using nearest v (by simp)
  · cases tail with
    | nil =>
      have hn := nearest u (by simp)
      rw [sym x u] at hn
      simp only [List.concat_eq_append, List.append_nil, List.append_assoc, List.cons_append,
        List.nil_append, or_true, ite_true, add_zero] at *
      rw [path_pivot _ p u [x]]
      simp [pathCost]
      linarith
    | cons v vs =>
      simp only [List.concat_eq_append, List.append_assoc, List.cons_append, List.nil_append] at *
      have un' := un
      simp [List.nodup_append, List.nodup_cons] at un'
      have nr' := nr
      simp at nr'
      have hu := nearest u (by simp)
      have hv := nearest v (by simp)
      have hb := centered_tri hl (i := u) (j := x) (k := v)
        (by grind) (by grind) (by grind) (by grind) (by grind) (by grind)
      rw [sym u x] at hb
      rw [path_pivot _ p u (v :: vs), path_pivot _ p u (x :: v :: vs)]
      simp only [pathCost, List.append_eq_nil_iff, List.cons_ne_nil, and_false, or_self, ite_false]
      rw [sym u x]
      rcases le_total (centered d r x u) (centered d r x v) with h | h
      · rw [max_eq_right h] at hb; linarith
      · rw [max_eq_left h] at hb; linarith


private theorem greedy_path_bound {d : Table X} {r : X} {eps : ℝ} (hd : ∀ i j, d i j = d j i)
    (he : 0 ≤ eps) (hl : RootDefectLE d r eps) (p q : List X)
    (un : p.Nodup) (nr : r ∉ p) (perm : p.Perm q) (greedy : Yushmanov d r p) :
    pathCost (centered d r) p ≤ pathCost (centered d r) q + (p.length - 2 : ℕ) * eps := by
  classical
  induction p generalizing q with
  | nil =>
    have hq := perm.length_eq
    simp_all [pathCost]
  | cons x rest ih =>
    cases rest with
    | nil =>
      have hq := perm.symm
      have eq : q = [x] := List.perm_singleton.mp hq
      simp [eq, pathCost]
    | cons y ys =>
      obtain ⟨pre, tail, rfl⟩ := List.append_of_mem (perm.mem_iff.mp (List.mem_cons_self ..))
      have restperm : (y :: ys).Perm (pre ++ tail) := (List.perm_cons _).mp (perm.trans List.perm_middle)
      have hn : ∀ z ∈ pre ++ tail, centered d r x y ≤ centered d r x z := by
        intro z hz
        have ht := greedy.1 z (restperm.mem_iff.mpr hz)
        unfold centered
        linarith
      have hnot : pre ++ tail ≠ [] := by
        intro h; have := restperm.length_eq; simp [h] at this
      have dels := deletion hd hl pre tail (perm.nodup_iff.mp un) (fun h => nr (perm.mem_iff.mpr h)) hnot hn
      have sub := ih (pre ++ tail) un.of_cons (fun h => nr (List.mem_cons_of_mem _ h)) restperm greedy.2
      simp only [pathCost, List.length_cons] at sub ⊢
      by_cases endpt : pre = [] ∨ tail = []
      · rw [ite_eq_left endpt] at dels
        have coeff : (((ys.length+1-2 : ℕ) : ℝ) * eps) ≤ ((ys.length+1+1-2 : ℕ) : ℝ) * eps := by
          apply mul_le_mul_of_nonneg_right _ he; exact_mod_cast (by omega : ys.length+1-2 ≤ ys.length+1+1-2)
        linarith
      · rw [ite_eq_right endpt] at dels
        have hp := restperm.length_eq
        simp only [List.length_cons, List.length_append] at hp
        have ppos : 0 < pre.length := List.length_pos_iff.mpr fun h => endpt (.inl h)
        have tpos : 0 < tail.length := List.length_pos_iff.mpr fun h => endpt (.inr h)
        have eq : ys.length + 1 + 1 - 2 = ys.length + 1 - 2 + 1 := by omega
        rw [eq, Nat.cast_add, Nat.cast_one, add_mul]
        linarith

/-- Lemma 1. Comparing tours through r is equivalent to comparing open paths
in the centered edge weights. -/
theorem tour_identity (d : Table X) (hd : ∀ i j, d i j = d j i) (r : X) (p : List X) :
    tour d r p = pathCost (centered d r) p + 2 * (p.map (d r)).sum := by
  induction p with
  | nil => simp [tour, pathCost]
  | cons x t ih =>
    cases t with
    | nil => simp [tour, pathCost, hd x r]; ring
    | cons y ys =>
      simp only [tour, List.cons_append, pathCost, List.map_cons, List.sum_cons, centered] at ih ⊢
      linarith

/-- Theorem 2. The root-specific four-point slack bounds the regret of every
run against every tour through the same labels. -/
theorem tour_bound (d : Table X) (hd : ∀ i j, d i j = d j i) (r : X) (eps : ℝ)
    (he : 0 ≤ eps) (hl : RootDefectLE d r eps) (p q : List X) (un : p.Nodup)
    (nr : r ∉ p) (perm : p.Perm q) (greedy : Yushmanov d r p) :
    tour d r p ≤ tour d r q + (p.length - 2 : ℕ) * eps := by
  rw [tour_identity d hd, tour_identity d hd]
  have eq := (perm.map (d r)).sum_eq
  have h := greedy_path_bound hd he hl p q un nr perm greedy
  linarith

/-- Lemma 3. Force the first edge r,x on a quartet. The greedy run minus
the tour omitting its opposite pair has signed cost difference A - max(B,C). -/
theorem quartet_witness (d : Table X) (hd : ∀ i j, d i j = d j i) (r x y z : X) :
    ∃ p q : List X, p.Perm [x,y,z] ∧ p.Perm q ∧ Yushmanov d r p ∧
      tour d r p - tour d r q = d r x + d y z -
        max (d r y + d x z) (d r z + d x y) := by
  rcases le_total (d r z + d x y) (d r y + d x z) with h | h
  · refine ⟨[x,y,z], [y,x,z], .refl _, List.Perm.swap _ _ _, ?_, ?_⟩
    · simp [Yushmanov]; linarith
    · simp [tour, pathCost, max_eq_left h, hd z r, hd y x]
      ring
  · have hp : ([x,z,y] : List X).Perm [x,y,z] := (List.Perm.swap ..).cons x
    refine ⟨[x,z,y], [y,x,z], hp, hp.trans (List.Perm.swap ..), ?_, ?_⟩
    · simp [Yushmanov]; linarith
    · simp [tour, pathCost, max_eq_right h, hd z y, hd y r, hd z r, hd y x]
      ring

/-- Theorem 4. The set of admissible four-point slack values at a root is
exactly the set of nonnegative regret budgets valid on all its quartets. -/
theorem quartet_calibration (d : Table X) (hd : ∀ i j, d i j = d j i) (r : X)
    (eps : ℝ) (he : 0 ≤ eps) : RootDefectLE d r eps ↔ QuartetBound d r eps := by
  constructor
  · intro h p q len nr un perm greedy
    simpa [len] using tour_bound d hd r eps he h p q un nr perm greedy
  · intro h i j k ir jr kr ij ik jk
    obtain ⟨p, q, hp, pq, gr, eq⟩ := quartet_witness d hd r j i k
    have len : p.length = 3 := hp.length_eq
    have nr : r ∉ p := by
      intro hm; have := hp.mem_iff.mp hm; simp at this; grind
    have un : p.Nodup := hp.nodup_iff.mpr (by simp [List.nodup_cons, ik, jk, Ne.symm ij])
    have lb := h p q len nr un pq gr
    rw [hd j i, max_comm, add_comm (d r k) (d i j), add_comm (d r i) (d j k)] at eq
    linarith

/-- Corollary 5. Universal exactness on induced subtables characterizes the
four-point condition, even on symmetric off-diagonal data of arbitrary sign. -/
theorem hereditary_iff_four_point (d : Table X) (hd : ∀ i j, d i j = d j i) :
    HereditarilyOptimal d ↔ ∀ r, RootDefectLE d r 0 := by
  constructor
  · intro h r
    apply (quartet_calibration d hd r 0 le_rfl).mpr
    intro p q _ nr un perm gr
    simpa using h r p q nr un perm gr
  · intro h r p q nr un perm gr
    simpa using tour_bound d hd r 0 le_rfl (h r) p q un nr perm gr

end TourDefect
