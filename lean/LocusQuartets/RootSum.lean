module

public import LocusQuartets.RootAnchor
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Tactic.Ring

@[expose] public section

namespace LocusQuartets.Root

theorem cut_union {m a b : ℕ} (h : (a,b) ∈ cuts m) : a ||| b = m := by
  obtain ⟨i, _, hi⟩ := List.mem_filterMap.mp h
  simp only at hi
  split at hi
  next hc =>
    cases hi
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    exact hc.2
  contradiction

theorem history_mask {m d : ℕ} {t : History} (h : t ∈ histories d m) : t.2.mask = m := by
  induction d generalizing m t with
  | zero =>
    simp only [histories] at h
    split at h
    · rw [List.mem_singleton] at h
      subst t
      rfl
    contradiction
  | succ d ih =>
    simp only [histories] at h
    split at h
    · rw [List.mem_singleton] at h
      subst t
      rfl
    · obtain ⟨⟨a,b⟩, hab, ht⟩ := List.mem_flatMap.mp h
      obtain ⟨l, hl, ht'⟩ := List.mem_flatMap.mp ht
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp ht'
      change l.2.mask ||| r.2.mask = m
      rw [ih hl, ih hr, cut_union hab]

/-- At least three colors must occur below any anchor. -/
theorem score_small (p : Pattern) (agg : Bool) (s : Split) (t : Tree) (e w : ℕ)
    (h : colors p t.mask < 3) : score p agg s t e w = 0 := by
  induction t generalizing e w with
  | leaf => rfl
  | join l r l_ih r_ih =>
    simp only [Tree.mask] at h
    have hl := lt_of_le_of_lt (colors_left p _ _) h
    have hr := lt_of_le_of_lt (colors_right p _ _) h
    simp only [score, l_ih _ _ hl, r_ih _ _ hr, add_zero]
    split
    next hs =>
      rw [spec_colors hs] at h
      have none : accepts p s l.mask r.mask e = false := by
        apply Bool.eq_false_iff.mpr
        intro hn
        simp only [accepts, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hn
        omega
      rw [none]
      rfl
    rfl

def weight (xs : List History) : ℕ := (xs.map Prod.fst).sum

def points (p : Pattern) (agg : Bool) (s : Split) (xs : List History) : ℕ :=
  (xs.map (fun x => x.1 * complete p agg s x.2)).sum

theorem points_small {p : Pattern} (agg : Bool) (s : Split) (m d : ℕ)
    (h : colors p m < 3) : points p agg s (histories d m) = 0 := by
  unfold points
  have hz : ∀ t ∈ histories d m, t.1 * complete p agg s t.2 = 0 := by
    intro t ht
    rw [complete, score_small _ _ _ _ _ _ (history_mask ht ▸ h : colors p t.2.mask < 3), mul_zero]
  rw [List.map_congr_left hz]
  simp

theorem points_votes {p : Pattern} (agg : Bool) (s : Split) (m : ℕ)
    (hm : colors p m = 4) :
    points p agg s (histories (size m - 1) m) = votes p agg s m := by
  unfold points votes
  apply congrArg List.sum
  apply List.map_congr_left
  intro t ht
  rw [complete, history_mask ht, hm]

private theorem sum_flat {α β : Type} (xs : List α) (f : α → List β) (g : β → ℕ) :
    ((xs.flatMap f).map g).sum = (xs.map fun x => ((f x).map g).sum).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.flatMap_cons, List.map_append, List.sum_append, ih,
      List.map_cons, List.sum_cons]

def joinLists (a b : ℕ) (xs ys : List History) : List History :=
  xs.flatMap fun l => ys.map (graft a b l)

theorem weight_join (a b : ℕ) (xs ys : List History) :
    weight (joinLists a b xs ys) = shuffles a b * weight xs * weight ys := by
  unfold weight joinLists
  rw [sum_flat]
  simp only [List.map_map, Function.comp_def, graft, List.sum_map_mul_left, List.sum_map_mul_right]

private theorem bilinear (xs ys : List History) (v : Tree → ℕ) (c i j k : ℕ) :
    (xs.map fun l => (ys.map fun r =>
        k * l.1 * r.1 * (c + i * v l.2 + j * v r.2)).sum).sum =
    k * (c * weight xs * weight ys +
      i * (xs.map fun t => t.1 * v t.2).sum * weight ys +
      j * weight xs * (ys.map fun t => t.1 * v t.2).sum) := by
  have eq (l r : History) :
      k * l.1 * r.1 * (c + i * v l.2 + j * v r.2) =
        k * c * l.1 * r.1 + k * i * (l.1 * v l.2) * r.1 + k * j * l.1 * (r.1 * v r.2) := by
    ring
  simp only [eq, List.sum_map_add, List.sum_map_mul_left, List.sum_map_mul_right, weight]
  ring

theorem points_join (p : Pattern) (agg : Bool) (s : Split) (a b d : ℕ) :
    let xs := histories d a
    let ys := histories d b
    points p agg s (joinLists a b xs ys) = shuffles a b *
      (localVote p agg s a b * weight xs * weight ys +
       carry p agg a b * points p agg s xs * weight ys +
       carry p agg b a * weight xs * points p agg s ys) := by
  dsimp only
  unfold points joinLists
  rw [sum_flat, ← bilinear]
  apply congrArg List.sum
  apply List.map_congr_left
  intro l hl
  rw [List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro r hr
  simp only [Function.comp_def, graft, complete_join, history_mask hl, history_mask hr]

theorem weight_sum (m d : ℕ) (h : size m ≠ 1) :
    weight (histories (d+1) m) =
      ((cuts m).map fun (a,b) => shuffles a b *
        weight (histories d a) * weight (histories d b)).sum := by
  rw [histories, ite_eq_right (mt beq_iff_eq.mp h)]
  unfold weight
  rw [sum_flat]
  apply congrArg List.sum
  apply List.map_congr_left
  rintro ⟨a,b⟩ _
  exact weight_join a b _ _

theorem points_sum (p : Pattern) (agg : Bool) (s : Split) (m d : ℕ) (h : size m ≠ 1) :
    points p agg s (histories (d+1) m) =
      ((cuts m).map fun (a,b) =>
        let xs := histories d a
        let ys := histories d b
        shuffles a b * (localVote p agg s a b * weight xs * weight ys +
          carry p agg a b * points p agg s xs * weight ys +
          carry p agg b a * weight xs * points p agg s ys)).sum := by
  rw [histories, ite_eq_right (mt beq_iff_eq.mp h)]
  unfold points
  rw [sum_flat]
  apply congrArg List.sum
  apply List.map_congr_left
  rintro ⟨a,b⟩ _
  exact points_join p agg s a b d

end LocusQuartets.Root
