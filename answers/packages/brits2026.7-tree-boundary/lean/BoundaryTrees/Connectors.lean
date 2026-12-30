module

public import BoundaryTrees.Klein

set_option autoImplicit false

@[expose] public section

namespace BoundaryTrees
noncomputable section
open Finset

variable {f A B L R Z : Spectrum} {s j k t : Character}

lemma Base.recover (b : Base f A B) :
    Pairs f A B (leftConnector f A B) (rightConnector f A B) (hybridConnector f A B) := by
  have u : leftPair f A B 0 = 1 := by simp [leftPair,b.ref.1,b.share]
  have v : rightPair f A B 0 = 1 := by simp [rightPair,b.ref.1,b.share]
  have l (h) := b.lp h
  have r (h) := b.rp h
  have w (h) := b.ref.2 h
  refine ⟨⟨?_,fun h => Real.sqrt_pos_of_pos (div_pos (mul_pos (w h) (l h)) (r h))⟩,
    ⟨?_,fun h => Real.sqrt_pos_of_pos (div_pos (mul_pos (w h) (r h)) (l h))⟩,
    ⟨?_,fun h => Real.sqrt_pos_of_pos (div_pos (mul_pos (l h) (r h)) (w h))⟩,
    fun h => ?_,fun h => ?_,fun h => ?_⟩
  · simp [leftConnector,u,v,b.ref.1]
  · simp [rightConnector,u,v,b.ref.1]
  · simp [hybridConnector,u,v,b.ref.1]
  all_goals
    have a := l h
    have c := r h
    have d := w h
    simp only [leftConnector,rightConnector,hybridConnector]
    rw [← Real.sqrt_mul (by positivity)]
  · convert Real.sqrt_sq d.le using 2
    field_simp
  · convert Real.sqrt_sq a.le using 2
    field_simp
  convert Real.sqrt_sq c.le using 2
  field_simp

lemma Pairs.at_one (a : Pairs f A B L R Z) (e : f s = 1) :
    L s = 1 ∧ R s = 1 ∧ Z s = A s + B s := by
  have Eq : leftPair f A B s = rightPair f A B s := by simp [leftPair,rightPair,e]
  have lr := mul_right_cancel₀ (a.tip.2 s).ne' ((a.lz s).trans (Eq.trans (a.rz s).symm))
  have l := a.lr s
  rw [← lr,e] at l
  have eq : L s = 1 := (sq_eq_sq₀ (a.left.2 s).le zero_le_one).mp (by simpa [sq] using l)
  refine ⟨eq,lr.symm.trans eq,?_⟩
  simpa only [eq,one_mul,leftPair,e,mul_one] using a.lz s

lemma Pairs.ratio (a : Pairs f A B L R Z) (b : Base f A B)
    (e : f j = f k) (lt : f j < 1) :
    L j = L k ↔ A j * B k = A k * B j := by
  have eq (h) : L h ^ 2 * rightPair f A B h = f h * leftPair f A B h := by
    rw [← a.rz,← a.lr,← a.lz]
    ring
  have e₁ := eq j
  have e₂ := eq k
  rw [← e] at e₂
  have expr : (L j ^ 2 - L k ^ 2) * (rightPair f A B j * rightPair f A B k) =
      (f j * (1 - f j ^ 2)) * (A j * B k - A k * B j) := by
    rw [show (L j ^ 2 - L k ^ 2) * (rightPair f A B j * rightPair f A B k) =
      (L j ^ 2 * rightPair f A B j) * rightPair f A B k -
      (L k ^ 2 * rightPair f A B k) * rightPair f A B j by ring, e₁, e₂]
    simp only [leftPair,rightPair,← e];ring
  have p := mul_pos (b.rp j) (b.rp k)
  have q := mul_pos (b.ref.2 j) (show 0 < 1 - f j ^ 2 by nlinarith [b.ref.2 j])
  rw [← sq_eq_sq₀ (a.left.2 j).le (a.left.2 k).le,← sub_eq_zero,← sub_eq_zero (a := A j * B k)]
  exact ⟨fun h => (mul_eq_zero.mp (expr.symm.trans (by rw [h,zero_mul]))).resolve_left q.ne',
    fun h => (mul_eq_zero.mp (expr.trans (by rw [h,mul_zero]))).resolve_right p.ne'⟩

end
end BoundaryTrees
