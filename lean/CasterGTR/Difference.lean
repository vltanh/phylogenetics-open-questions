module

public import CasterGTR.Internal
public import CasterGTR.RepeatedScore

/-! # The single-column contrast from independent modes of equal rate -/

@[expose] public noncomputable section

open Finset Phylogenetics Caster

namespace CasterGTR

variable {α : Type*} [Fintype α] [DecidableEq α] {π : α → ℝ} {Q : Matrix α α ℝ}

open Repeated

def difference (f g : α → ℝ) (z : Pattern α) : ℝ :=
  weight f g (z 0) (z 1) (z 2) (z 3) - weight f g (z 0) (z 2) (z 1) (z 3)

theorem difference_mean {r : ℝ} {f g : α → ℝ} (π : α → ℝ)
    (hf : Mode Q r f) (hg : Mode Q r g) (q : Fin 3) (s : Leaves → ℝ) (x : ℝ) :
    patternMean π Q (difference f g) q s x =
      ![1, -1, 0] q * gap π Q r f g (∑ i, s i) x := by
  let w := weight f g
  have hsub (a b c d : ℝ) (u v : α → α → α → α → ℝ) :
      cons_quartetMean (quartetPatternProb π Q) a b c d x (fun i j k l => u i j k l - v i j k l) =
        cons_quartetMean (quartetPatternProb π Q) a b c d x u -
        cons_quartetMean (quartetPatternProb π Q) a b c d x v := by
    simp only [cons_quartetMean, mul_sub, sum_sub_distrib]
  have h := hasGap π hf hg
  unfold patternMean
  rw [Fin.sum_univ_four]
  fin_cases q
  · have eq : inOrder (difference f g) 0 = fun a b c d => w a b c d - toACBD w a b c d := rfl
    simp only [Fin.zero_eta, eq, hsub]
    have ha := (h (s 0) (s 1) (s 2) (s 3) x).1
    change _ - _ = 1 * _
    erw [one_mul, ← ha]
    exact sub_sub_cancel _ _
  · have eq : inOrder (difference f g) 1 = fun a b c d => toADBC w a b c d - w a b c d := by
      funext i j k l
      change weight f g i l j k - weight f g i j l k = _ - weight f g i j k l
      simp [w, toADBC, weight]; ring
    have ha := h (s 0) (s 2) (s 3) (s 1) x
    simp only [Fin.reduceFinMk, eq, hsub]
    rw [show s 0 + s 1 + s 2 + s 3 = s 0 + s 2 + s 3 + s 1 by ring]
    change _ - _ = (-1) * _
    erw [← ha.2, ← ha.1, neg_one_mul, sub_right_comm, sub_self, zero_sub]
  · have eq : inOrder (difference f g) 2 = fun a b c d => toACBD w a b c d - toADBC w a b c d := by
      funext i j k l
      change weight f g i k l j - weight f g i l k j = _
      simp [w, toACBD, toADBC, weight]; ring
    simp only [Fin.reduceFinMk, eq, hsub]
    change _ - _ = 0 * _
    erw [(h (s 0) (s 3) (s 1) (s 2) x).2, sub_self, zero_mul]

end CasterGTR
