module

public import QuartetNNI.Model

public section

set_option warningAsError false

open scoped BigOperators Matrix
open Matrix QuartetNNI

namespace QuartetNNIDraft

variable {X : Type*} [DecidableEq X]

theorem unchanged_outside_four_components (f : Frame X) (q : Finset X)
    (hq : q.card = 4) (hsub : q ⊆ tips (current f))
    (hd : distinctTips (current f)) (hmiss : ¬ rainbow f q)
    (j : Bool) :
    resolution q (current f) = resolution q (alternate f j) := by
  sorry

theorem exact_nni_gain (f : Frame X) (g : List (Rooted X))
    (qs : Finset (Finset X)) (hsub : ∀ q ∈ qs, q ⊆ tips (current f))
    (hd : distinctTips (current f)) (j : Bool) :
    support g qs (alternate f j) - support g qs (current f) =
      localSupport g qs f (alternate f j) - localSupport g qs f (current f) := by
  sorry

theorem same_components_preserve_tallies (f h : Frame X) (g : List (Rooted X))
    (qs : Finset (Finset X))
    (ha : tips f.a = tips h.a) (hb : tips f.b = tips h.b)
    (hc : tips f.c = tips h.c) (hd : tips f.d = tips h.d)
    (hf : distinctTips (current f)) (hh : distinctTips (current h)) (j : Bool) :
    localSupport g qs f (alternate f j) = localSupport g qs h (alternate h j) := by
  sorry

theorem small_side_doubling (sizes : ℕ → ℕ) (k : ℕ)
    (h : heightVertex sizes k) (hpos : 0 < sizes 0) :
    2^k ≤ sizes k := by
  sorry

theorem child_attachment_is_linear {A : Type*} [Fintype A] [DecidableEq A]
    (join : A → A → Option A) (l r : A → ℕ) :
    combine join l r = mateMatrix join r *ᵥ l := by
  sorry

theorem heavy_path_composition {A : Type*} [Fintype A] [DecidableEq A]
    (join : A → A → Option A) (l s t : A → ℕ) :
    combine join (combine join l s) t =
      (mateMatrix join t * mateMatrix join s) *ᵥ l := by
  sorry

theorem termination_by_integral_gain (scoreSeq : ℕ → ℕ) (bound : ℕ)
    (hbound : ∀ i, scoreSeq i ≤ bound) (hinc : ∀ i, scoreSeq i < scoreSeq (i+1)) :
    False := by
  sorry

end QuartetNNIDraft
