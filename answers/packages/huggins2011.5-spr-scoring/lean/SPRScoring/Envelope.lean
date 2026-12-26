module
public import SPRScoring.Move
@[expose] public noncomputable section
namespace SPRScoring
open scoped Classical
open Finset SimpleGraph

theorem pivot (a b c : Line) (x : ℝ) :
    (atPoint b x - atPoint a x)*(b.1-c.1) - (atPoint c x - atPoint b x)*(a.1-b.1) =
    (b.2-a.2)*(b.1-c.1) - (c.2-b.2)*(a.1-b.1) := by
  unfold atPoint
  ring

theorem discard (a b c : Line) (x : ℝ) (h : b.1 < a.1) (k : c.1 < b.1)
    (bad : ¬ turn a b c) : atPoint a x < atPoint b x ∨ atPoint c x ≤ atPoint b x := by
  by_cases f : atPoint a x < atPoint b x
  · exact Or.inl f
  right
  by_contra! bc
  have left := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (le_of_not_gt f))
    (sub_nonneg.mpr k.le)
  have right := mul_pos (sub_pos.mpr bc) (sub_pos.mpr h)
  unfold turn at bad
  linarith only [pivot a b c x,bad,left,right]

theorem advance (a b : Line) (x y : ℝ) (h : b.1 < a.1) (xy : x ≤ y)
    (p : atPoint b x ≤ atPoint a x) : atPoint b y ≤ atPoint a y := by
  unfold atPoint at *
  linarith [mul_nonneg (sub_nonneg.mpr h.le) (sub_nonneg.mpr xy)]

theorem steep (a b : Line) (l : List Line) (e : envelope (a :: b :: l)) : b.1 < a.1 := by
  cases l with
  | nil => exact e
  | cons => exact e.1

theorem front (a b : Line) (l : List Line) (x : ℝ) (e : envelope (a :: b :: l))
    (p : atPoint a x < atPoint b x) : ∀ c ∈ b :: l, atPoint a x < atPoint c x := by
  induction l generalizing a b with
  | nil => simpa using p
  | cons c t ih =>
    obtain ⟨h,g,k⟩ := e
    have f : atPoint b x < atPoint c x := by
      by_contra! no
      have left := mul_pos (sub_pos.mpr p) (sub_pos.mpr (steep b c t k))
      have right := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr no) (sub_nonneg.mpr h.le)
      unfold turn at g
      linarith only [pivot a b c x,g,left,right]
    intro d m
    rcases List.mem_cons.mp m with rfl|r
    · exact p
    exact p.trans (ih b c k f d r)

theorem combine (W x u base p q : ℝ) :
    atPoint (2*W*u,p) x + q - base = p+q-base+2*W*x*u := by
  unfold atPoint
  dsimp
  ring

end SPRScoring
