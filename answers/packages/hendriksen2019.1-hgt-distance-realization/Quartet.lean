import Realization

/-! A four-tip clock witness of unbounded nontrivial transfer count.
The old rooted tree is ((A,B),C), with branch depths 2 and 1. The new root
has depth 0 and D is its new child. All tips have depth 5. -/
namespace HGT.Quartet
noncomputable section

inductive Donor | A | B | C deriving DecidableEq
open Donor

/-- Depth of the common ancestor when the first accepted contact is (j,t). -/
def ancestor (i j : Donor) (t : ℝ) : ℝ :=
  if i = j then t else if i = C ∨ j = C then 1 else 2

def radius : ℕ → ℝ
  | 0 => 0
  | n+1 => (radius n + 1/4)/2

theorem radius_bounds (n : ℕ) : 0 ≤ radius n ∧ radius n < 1/4 := by
  induction n with
  | zero => norm_num [radius]
  | succ n ih => simp only [radius]; constructor <;> linarith [ih.1, ih.2]

def levels : ℕ → List ℝ
  | 0 => [3]
  | n+1 => (3+radius (n+1)) :: (levels n ++ [3-radius (n+1)])

theorem levels_envelope (n : ℕ) {a : ℝ} (ha : a ∈ levels n) :
    3-radius n ≤ a ∧ a ≤ 3+radius n := by
  induction n with
  | zero =>
    obtain rfl : a = 3 := List.mem_singleton.mp ha
    norm_num [radius]
  | succ n ih =>
    have rise : radius n < radius (n+1) := by
      simp only [radius]; linarith [(radius_bounds n).2]
    have hn := (radius_bounds (n+1)).1
    simp only [levels, List.mem_cons, List.mem_append, List.mem_singleton, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | h | rfl
    · constructor <;> linarith
    · obtain ⟨l,r⟩ := ih h
      constructor <;> linarith
    · constructor <;> linarith

theorem levels_ordered (n : ℕ) : (levels n).Pairwise (· > ·) := by
  induction n with
  | zero => simp [levels]
  | succ n ih =>
    have rise : radius n < radius (n+1) := by
      simp only [radius]; linarith [(radius_bounds n).2]
    have hn := (radius_bounds n).1
    apply List.pairwise_cons.mpr
    constructor
    · intro a ha
      rcases List.mem_append.mp ha with h | h
      · linarith [(levels_envelope n h).2]
      · obtain rfl : a = 3-radius (n+1) := List.mem_singleton.mp h
        linarith
    · apply List.pairwise_append.mpr
      refine ⟨ih, by simp, ?_⟩
      intro a ha b hb
      obtain rfl := List.mem_singleton.mp hb
      linarith [(levels_envelope n ha).1]

theorem levels_length (n : ℕ) : (levels n).length = 2*n+1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [levels, ih]; omega

theorem levels_sum (n : ℕ) : (levels n).sum = 3 * ((levels n).length : ℝ) := by
  induction n with
  | zero => norm_num [levels]
  | succ n ih => simp [levels, ih]; ring

/-- Newest-first contacts (donor, depth), with one event from C, one from
B, and the rest from A. The latter two donor pairs cross the backbone split. -/
def contacts (n : ℕ) : List (Donor × ℝ) :=
  (C,4) :: (B,7/2) :: (levels n).map (fun a => (A,a))

theorem chronological (n : ℕ) : ((contacts n).map Prod.snd).Pairwise (· > ·) := by
  have h (a : ℝ) (ha : a ∈ levels n) : a < 7/2 := by
    linarith [(levels_envelope n ha).2, (radius_bounds n).2]
  simp [contacts, Function.comp_def, List.pairwise_cons, levels_ordered]
  exact ⟨⟨by norm_num, fun a ha => by linarith [h a ha]⟩, h⟩

def effective (n : ℕ) : Donor → ℝ
  | A => 9 / (94 * (levels n).length)
  | B => 6/94
  | C => 8/94

def outcomes (n : ℕ) (i : Donor) :=
  (contacts n).map (fun (j,t) => (effective n j, ancestor i j t))

private theorem weighted_sum (xs : List ℝ) (w : ℝ) :
    (xs.map (fun x => w*x)).sum = w * xs.sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih, mul_add]

theorem profile (n : ℕ) (i : Donor) :
    total (outcomes n i) = 23/94 ∧ moment (outcomes n i) = 1/2 := by
  have hlen : ((levels n).length : ℝ) ≠ 0 := by
    rw [levels_length]; exact_mod_cast (Nat.succ_ne_zero (2*n))
  cases i <;>
    simp [total, moment, outcomes, contacts, effective, ancestor, Function.comp_def,
      weighted_sum, levels_sum] <;> constructor <;> field_simp <;> ring

theorem quartet_realization (n : ℕ) :
    ((contacts n).map Prod.snd).Pairwise (· > ·) ∧
    ((contacts n).filter (fun p => p.1 != C)).length = 2*n+2 ∧
    ∀ i, (∀ z ∈ hazards 1 (outcomes n i), 0 < z.1 ∧ z.1 < 1) ∧
      pulseMean 0 (hazards 1 (outcomes n i)) = 1/2 := by
  refine ⟨chronological n, ?_, ?_⟩
  · have hAC : (A != C) = true := rfl
    have hBC : (B != C) = true := rfl
    simp [contacts, List.filter_map, Function.comp_def, levels_length, hAC, hBC]
  · intro i
    have hp : ∀ z ∈ outcomes n i, 0 < z.1 := by
      intro z hz
      obtain ⟨⟨j,t⟩,_,rfl⟩ := List.mem_map.mp hz
      cases j
      · simp [effective, levels_length]; positivity
      · norm_num [effective]
      · norm_num [effective]
    obtain ⟨ht, hm⟩ := profile n i
    obtain ⟨hv,he⟩ := hazard_law (outcomes n i) 1 0 hp (by rw [ht]; norm_num)
    exact ⟨hv, by simpa [hm] using he⟩

end
end HGT.Quartet
