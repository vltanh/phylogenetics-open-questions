module
public import StarGraphs.Blocks
public section
namespace StarGraphs

private theorem block_rank {Q A} [DecidableEq A] {e : Q → A → Q → Prop} {h : Q → ℕ}
    (topo : ∀ u a v, e u a v → h u < h v) {u v c d}
    (b : Block e u c v d) : u=v ∧ d=1 ∨ h u<h v := by
  induction b with
  | insert => exact Or.inl ⟨rfl,rfl⟩
  | pair _ he => exact Or.inr (topo _ _ _ he)
  | skip he _ ih =>
    rcases ih with ⟨rfl,_⟩ | lt
    · exact Or.inr (topo _ _ _ he)
    · exact Or.inr ((topo _ _ _ he).trans lt)

theorem progress_rank {k : ℕ} {Q : Fin k → Type*} {A} [DecidableEq A]
    (e : (i : Fin k) → Q i → A → Q i → Prop) (h : (i : Fin k) → Q i → ℕ)
    (topo : ∀ i u a v, e i u a v → h i u < h i v)
    (u v : (i : Fin k) → Q i) (c : A) (d : Fin k → ℕ)
    (b : ∀ i, Block (e i) (u i) c (v i) (d i)) (moves : u≠v) :
    (∑ i,h i (u i)) < ∑ i,h i (v i) := by
  classical
  obtain ⟨j,hj⟩ : ∃ i, u i ≠ v i := by simpa only [not_forall] using mt funext moves
  have each i := block_rank (topo i) (b i)
  apply Finset.sum_lt_sum
  · intro i _
    rcases each i with ⟨eq,_⟩ | lt
    · exact (congrArg (h i) eq).le
    · exact lt.le
  · exact ⟨j,Finset.mem_univ _,(each j).resolve_left (fun hh => hj hh.1)⟩

private theorem reduced_joint {k : ℕ} {Q : Fin k → Type*} {A} [DecidableEq A]
    {e : (i : Fin k) → Q i → A → Q i → Prop} {f : (i : Fin k) → Q i → Prop}
    {u z n} (h : Reduced e f u z n) : Joint e f u z n := by
  induction h with
  | stop a => exact .stop a
  | advance _ b _ ih => exact .advance b ih

/-- Erasing all-stay emissions preserves all globally optimal centers. -/
theorem optimal_reduced {k : ℕ} (positive : 0<k) {Q : Fin k → Type*} {A} [DecidableEq A]
    (e : (i : Fin k) → Q i → A → Q i → Prop) (f : (i : Fin k) → Q i → Prop)
    (h : (i : Fin k) → Q i → ℕ) (topo : ∀ i u a v, e i u a v → h i u < h i v)
    (u : (i : Fin k) → Q i) (z : List A) (n : ℕ) (j : Joint e f u z n)
    (least : ∀ w t, Joint e f u w t → n ≤ t) : Reduced e f u z n := by
  classical
  induction j with
  | stop t => exact .stop t
  | @advance u v c z d m b rest ih =>
    by_cases stay : u=v
    · subst v
      have cost (i : Fin k) : d i=1 := ((block_rank (topo i) (b i)).resolve_right (lt_irrefl _)).2
      have r := least _ _ rest
      simp [cost] at r
      omega
    · apply Reduced.advance stay b
      apply ih
      intro w t alt
      have r := least (c::w) _ (Joint.advance b alt)
      omega

end StarGraphs
