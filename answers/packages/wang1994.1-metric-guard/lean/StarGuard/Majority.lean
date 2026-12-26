module
public import StarGuard.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
public section
namespace StarGuard

private theorem diagonal_alignment {A} (s : Score A) (xs : List A) : Align s xs xs (intrinsic s xs) := by
  induction xs with
  | nil => exact .nil
  | cons a xs ih => exact .both a a ih

theorem padding_upper {A} (s : Score A) (a : A) (tail : List A) (i : Nat) :
    dist s (guard a tail i) tail ≤ i*s.cost (some a) none + intrinsic s tail := by
  apply least
  induction i with
  | zero => simpa [guard] using diagonal_alignment s tail
  | succ i ih =>
    have p := Align.del a ih
    convert p using 1 <;> simp [guard, List.replicate_succ, add_mul]; ring

/-- The padding chain embeds a ray isometrically when copies of the suffix
and padding can be matched to themselves for free. -/
theorem guard_distance {A} (s : Score A) (a : A) (tail : List A) (i h : Nat)
    (self : s.cost (some a) (some a) = 0) (diag : intrinsic s tail = 0) :
    dist s (guard a tail i) (guard a tail (i+h)) = h * s.cost (some a) none := by
  have eqG : guard a (guard a tail i) h = guard a tail (i+h) := by
    simp only [guard, Nat.add_comm i h, List.replicate_add, List.append_assoc]
  have base : intrinsic s (guard a tail i) = 0 := by
    simp [intrinsic, guard, self] at *; exact diag
  have up := padding_upper s a (guard a tail i) h
  rw [eqG,base,add_zero,symmetric] at up
  have same := least (diagonal_alignment s (guard a tail i))
  have here : dist s (guard a tail i) (guard a tail i) = 0 := le_antisymm
    (by simpa only [base] using same) (nonnegative _ _ _)
  have low := padding_separation s a tail (guard a tail i) i h
  rw [here,zero_add] at low
  exact le_antisymm up low

private theorem zero_eq {A} (s : Score A) (x y : List A) (h : dist s x y = 0) (c : List A) :
    dist s c x = dist s c y := by
  have a := triangle s c x y
  have b := triangle s c y x
  rw [symmetric s y x, h] at b
  linarith

/-- The margin is quantitative even when different strings have distance zero. -/
theorem majority {A} (s : Score A) (g o : List (List A)) (t c : List A)
    (zero : ∀ x ∈ g, dist s t x = 0) :
    star s (g++o) t + ((g.length : ℝ) - o.length) * dist s c t ≤ star s (g++o) c := by
  have gval (r : List A) : star s g r = g.length * dist s r t := by
    have eq : (g.map fun x => dist s r x) = g.map (fun _ => dist s r t) := by
      apply List.map_congr_left
      intro x hx
      exact (zero_eq s t x (zero x hx) r).symm
    simp [star, eq]
  have gt : star s g t = 0 := by
    unfold star
    calc
      _ = (g.map (fun _ => (0:ℝ))).sum := by
        exact congrArg List.sum (List.map_congr_left zero)
      _ = 0 := by simp
  have other : star s o t ≤ o.length * dist s c t + star s o c := by
    induction o with
    | nil => simp [star]
    | cons a o ih =>
      have tri := triangle s t c a
      rw [symmetric s t c] at tri
      simp [star, add_mul] at ih ⊢
      linarith
  simp only [star, List.map_append,List.sum_append] at *
  rw [gt,gval]
  linarith

private theorem member_length {A} {leaves : List (List A)} (x : List A) (h : x ∈ leaves) : x.length ≤ longest leaves := by
  induction leaves with
  | nil => contradiction
  | cons r rs ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.le_max_left _ _
    · exact (ih h).trans (Nat.le_max_right _ _)

theorem fresh_outside {A} (a : A) (tail : List A) (leaves : List (List A)) :
    fresh a tail leaves ∉ leaves := by
  intro h
  have hl := member_length _ h
  simp [fresh,guard] at hl
  omega

theorem fresh_length {A} (a : A) (tail : List A) (leaves : List (List A)) (mem : tail ∈ leaves) :
    (fresh a tail leaves).length ≤ 2 * longest leaves + 1 := by
  have ht := member_length tail mem
  simp only [fresh,guard,List.length_append,List.length_replicate]
  omega

/-- Free padding produces an explicitly fresh optimal label for the center of the star. -/
theorem fresh_optimal {A} (s : Score A) (a : A) (tail : List A) (m : Nat) (o : List (List A))
    (free : s.cost (some a) none = 0) (diag : intrinsic s tail = 0) (count : o.length ≤ m+1) :
    let leaves := guards a tail m ++ o
    fresh a tail leaves ∉ leaves ∧ ∀ c, star s leaves (fresh a tail leaves) ≤ star s leaves c := by
  dsimp only
  let leaves := guards a tail m ++ o
  have cost (i : Nat) : dist s (guard a tail i) tail = 0 := by
    apply le_antisymm _ (nonnegative _ _ _)
    simpa [free,diag] using padding_upper s a tail i
  have equiv (i j : Nat) : dist s (guard a tail i) (guard a tail j) = 0 := by
    have tri := triangle s (guard a tail i) tail (guard a tail j)
    rw [symmetric s tail (guard a tail j),cost,cost] at tri
    exact le_antisymm (by simpa using tri) (nonnegative _ _ _)
  refine ⟨fresh_outside _ _ _,fun c => ?_⟩
  have zero : ∀ x ∈ guards a tail m, dist s (fresh a tail leaves) x = 0 := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    exact equiv _ _
  have h := majority s (guards a tail m) o (fresh a tail leaves) c zero
  have count' : (o.length : ℝ) ≤ (m+1 : Nat) := by exact_mod_cast count
  simp only [guards, List.length_map, List.length_range] at h
  have pos := mul_nonneg (sub_nonneg.mpr count') (nonnegative s c (fresh a tail leaves))
  exact (le_add_of_nonneg_right pos).trans h

end StarGuard
