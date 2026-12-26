module
public import SiteFilter.Variable
@[expose] public noncomputable section
namespace SiteFilter
open Finset
open scoped Classical

lemma nextBound {f : ℕ → ℝ} (hf : ∀ k, 0 ≤ f k ∧ f k ≤ 1) (h k : ℕ) :
    0 ≤ nextValue f h k ∧ nextValue f h k ≤ 1 := by
  unfold nextValue
  split
  · norm_num
  exact hf k

theorem rangeCross (b : ℝ) (b0 : 0 ≤ b) (b1 : b ≤ 1) (hs : List ℕ) (k : ℕ) :
    0 ≤ cross b hs k ∧ cross b hs k ≤ 1 := by
  induction hs generalizing k with
  | nil => simp [cross]
  | cons h hs ih =>
    obtain ⟨a,z⟩ := nextBound ih h (k+1)
    obtain ⟨c,y⟩ := nextBound ih h k
    rw [cross]
    exact ⟨add_nonneg (mul_nonneg b0 a) (mul_nonneg (by linarith) c),
      by nlinarith [mul_le_mul_of_nonneg_left z b0,
        mul_le_mul_of_nonneg_left y (show 0 ≤ 1-b by linarith)]⟩

lemma nextMono {f : ℕ → ℝ} (hf : ∀ k, 0 ≤ f k ∧ f k ≤ 1)
    (hm : Monotone f) (h : ℕ) : Monotone (nextValue f h) := by
  intro a b le
  unfold nextValue
  split_ifs with x y
  · exact le_rfl
  · omega
  · exact (hf a).2
  exact hm le

theorem monotoneCross (b : ℝ) (b0 : 0 ≤ b) (b1 : b ≤ 1) (hs : List ℕ) :
    Monotone (cross b hs) := by
  induction hs with
  | nil => intro a c _; simp [cross]
  | cons h hs ih =>
    have z := nextMono (rangeCross b b0 b1 hs) ih h
    intro a c le
    rw [cross,cross]
    exact add_le_add (mul_le_mul_of_nonneg_left (z (Nat.succ_le_succ le)) b0)
      (mul_le_mul_of_nonneg_left (z le) (by linarith))

theorem support (t a b h : ℕ) (yes : reject t a b h = true ∨ win t a b h = true) :
    h ≤ a+b := by
  simp only [reject,win,decide_eq_true_eq] at yes
  omega

theorem onlyFirst (a h : ℕ) : (reject 0 a 0 h = true ↔ h ≤ a) ∧
    (win 0 a 0 h = true ↔ h ≤ a) := by
  simp only [reject,win,decide_eq_true_eq]
  omega

variable {X : Type} [Fintype X]

lemma smaller {p f g : X → ℝ} (law : Law p) (le : ∀ x, f x ≤ g x) :
    expect p f ≤ expect p g := sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (le x) (law.pos x)

lemma fixed {p : X → ℝ} (law : Law p) (c : ℝ) : expect p (fun _ => c) = c := by
  rw [expect,← sum_mul,law.mass,one_mul]

lemma binaryMean (p : X → ℝ) (law : Law p) (bad : X → Bool) (s t : ℝ) :
    expect p (fun x => if bad x then s else t) =
    expect p (fun x => if bad x then 1 else 0) * s +
      (1 - expect p (fun x => if bad x then 1 else 0)) * t := by
  rw [show (1 - expect p (fun x => if bad x then 1 else 0)) =
    (∑ x, (p x - p x * (if bad x then 1 else 0))) by
      rw [sum_sub_distrib,law.mass];rfl]
  simp only [expect,sum_mul,← sum_add_distrib]
  exact sum_congr rfl fun x _ => by split <;> ring

lemma stepMean (p : X → ℝ) (law : Law p) (bad : X → Bool)
    (past : List X) (h : ℕ) (f : ℕ → ℝ) :
    expect p (fun x => nextValue f h (hits bad (x::past))) =
      expect p (fun x => if bad x then 1 else 0) * nextValue f h (hits bad past+1) +
      (1-expect p (fun x => if bad x then 1 else 0)) * nextValue f h (hits bad past) := by
  rw [← binaryMean p law bad]
  apply congrArg (expect p)
  funext x
  by_cases e : bad x = true <;> simp [hits,e]

end SiteFilter
