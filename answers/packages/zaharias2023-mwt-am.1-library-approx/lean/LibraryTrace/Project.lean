module
public import LibraryTrace.Marked
public import LibraryTrace.Extend
public import LibraryTrace.Weighted
import Mathlib.Tactic
@[expose] public noncomputable section
namespace LibraryTrace
open Finset Filter
open scoped Classical

theorem marked_extension {k : ℕ} {width : Layout k} (b : Backbone width) (p : Projection b) :
    ∃ t : Trace width, score (contribution b) t = markedScore b p := by
  let f (i : Fin k) (x : Fin (width i)) :=
    if x ∈ projectColumns b i then some (p.col i x) else none
  have inc : ∀ i x y u v, x < y → f i x = some u → f i y = some v → u < v := by
    intro i x y u v h hx hy
    simp [f] at hx hy
    rw [← hx.2, ← hy.2]
    exact p.inc i hx.1 hy.1 h
  obtain ⟨t,s,hs,ht⟩ := spaced_extension f inc
  refine ⟨t,?_⟩
  unfold score markedScore
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  by_cases h : i < j
  · simp only [ite_eq_left h]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    by_cases hp : 0 < contribution b i j x y
    · have hx : x ∈ projectColumns b i := mem_filter.mpr ⟨mem_univ _,Or.inl ⟨j,y,h,hp⟩⟩
      have hy : y ∈ projectColumns b j := mem_filter.mpr ⟨mem_univ _,Or.inr ⟨i,x,h,hp⟩⟩
      rw [ht i x (p.col i x) (by simp [f,hx]), ht j y (p.col j y) (by simp [f,hy])]
      simp [mul_right_inj' hs.ne']
    · simp [Nat.eq_zero_of_le_zero (not_lt.mp hp)]
  · simp [h]

theorem marked_approximation {k B : ℕ} {width : Layout k}
    (lib : Fin B → Backbone width) (hB : 0 < B) (p : ∀ b, Projection (lib b))
    (hp : ∀ b q, markedScore (lib b) q ≤ markedScore (lib b) (p b)) :
    ∃ b : Fin B, ∃ t : Trace width, score (contribution (lib b)) t = markedScore (lib b) (p b) ∧
      ∀ other : Trace width, (score (libraryWeights lib) other : ℚ) / (B : ℚ) ≤
        (score (libraryWeights lib) t : ℚ) := by
  choose t ht using fun b => marked_extension (lib b) (p b)
  have opt b (u : Trace width) : score (contribution (lib b)) u ≤
      score (contribution (lib b)) (t b) := by
    rw [ht]
    exact hp b ⟨u.column,fun i => (u.increasing i).strictMonoOn _⟩
  obtain ⟨b,hb⟩ := projected_optima lib hB t opt
  exact ⟨b,t b,ht b,hb⟩

end LibraryTrace
