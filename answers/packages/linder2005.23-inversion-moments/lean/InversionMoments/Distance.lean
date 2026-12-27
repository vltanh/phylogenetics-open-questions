module

public import InversionMoments.Weights

open scoped Classical

@[expose] public section

namespace InversionMoments

open Finset


variable {n L : ℕ} {eta : Fin L → ℝ} {X Y Z : Order n}

theorem undo (hl : L ≤ n) (X : Order n) (h : History n L) :
    applyHistory (applyHistory X h) h.reverse = X := by
  induction h generalizing X with
  | nil => rfl
  | cons e h ih =>
    rw [List.reverse_cons]
    unfold applyHistory
    rw [List.foldl_append,List.foldl_cons]
    change invert e.1 (e.2.val+1) (applyHistory (applyHistory _ h) h.reverse) = _
    rw [ih,inversion_involutive n _ _ e.1.isLt (by omega)]

theorem best_symmetric (n L : ℕ) (hl : L ≤ n) (eta : Fin L → ℝ)
    (X Y : Order n) (d : ℝ) (b : bestCost eta X Y d) :
    bestCost eta Y X d := by
  have rev {g : History n L} (p : permitted eta g) : permitted eta g.reverse :=
    fun e he => p _ (List.mem_reverse.mp he)
  have c (g : History n L) : editCost eta g.reverse = editCost eta g := by
    simp [editCost,List.map_reverse]
  obtain ⟨⟨h,p,rfl,rfl⟩,m⟩ := b
  refine ⟨⟨_,rev p,undo hl _ h,c h⟩,?_⟩
  intro g q a
  rw [← c g]
  exact m _ (rev q) (by have t := undo hl (applyHistory X h) g; rwa [a] at t)

theorem best_triangle (n L : ℕ) (eta : Fin L → ℝ) (X Y Z : Order n) (a b c : ℝ)
    (p : bestCost eta X Y a) (q : bestCost eta Y Z b) (w : bestCost eta X Z c) :
    c ≤ a+b := by
  obtain ⟨h,u,e,rfl⟩ := p.1
  obtain ⟨g,v,f,rfl⟩ := q.1
  have perm : permitted eta (h++g) :=
    fun i hi => (List.mem_append.mp hi).elim (u i) (v i)
  have k : applyHistory X (h++g) = Z := by
    rw [applyHistory,List.foldl_append]
    change applyHistory (applyHistory X h) g = Z
    rwa [e]
  simpa [editCost] using w.2 _ perm k

theorem best_positive (n L : ℕ) (hn : 2 ≤ n) (eta : Fin L → ℝ)
    (h : ∀ j, 0 ≤ eta j) (X Y : Order n) (d : ℝ)
    (b : bestCost eta X Y d) :
    0 ≤ d ∧ (d = 0 ↔ X = Y) := by
  obtain ⟨⟨g,p,e,rfl⟩,m⟩ := b
  have c := cost_floor n L hn eta h g p
  have a : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have k : 0 ≤ editCost eta g := (by positivity : 0 ≤ (g.length : ℝ) * Real.log n).trans c
  refine ⟨k,?_,?_⟩
  · intro z
    have l : (g.length : ℝ) ≤ 0 :=
      le_of_mul_le_mul_right (by rw [zero_mul]; exact c.trans_eq z) a
    have u : g.length = 0 := by exact_mod_cast (le_antisymm l (Nat.cast_nonneg _))
    rw [List.length_eq_zero_iff.mp u] at e
    exact e
  rintro rfl
  exact le_antisymm (m [] (by simp [permitted]) rfl) k

end InversionMoments
