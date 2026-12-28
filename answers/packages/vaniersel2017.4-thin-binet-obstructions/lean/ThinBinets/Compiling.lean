module

public import ThinBinets.LiftData
public import ThinBinets.Cousins

set_option autoImplicit false

@[expose] public section

namespace ThinBinets
noncomputable section
open scoped Classical
open Finset Function

variable {X I : Type} [Fintype I]

theorem swap_query (t : Plan X) (x y : X) :
    t.call y x = reverseLabel (t.call x y) := by
  induction t with
  | tips => rfl
  | split s l a b ha hb =>
    cases hx : l x <;> cases hy : l y <;> cases s <;>
      first | simpa [Plan.call,hx,hy] using ha | simpa [Plan.call,hx,hy] using hb
            | simp [Plan.call,hx,hy,reverseLabel]

theorem mean_reduce (p : Law I) {f : I → ℝ} (h : ∀ i, 0 < p.wt i → f i = 0) : p.mean f = 0 := by
  apply sum_eq_zero
  intro i _
  rcases (p.pos i).eq_or_lt with e|e
  · rw [← e,zero_mul]
  rw [h i e,mul_zero]

theorem mean_pull_sum {J : Type} [Fintype J] (p : Law I) (f : I → J → ℝ) :
    p.mean (fun i => ∑ j, f i j) = ∑ j, p.mean (fun i => f i j) := by
  simp only [Law.mean,mul_sum]
  exact sum_comm

theorem triangle_mix {r : X → ℕ} {p : Law I} {f : I → Reward X}
    (h : ∀ i, 0 < p.wt i → Triangular r (f i)) :
    Triangular r (mix p f) := by
  intro x y
  refine ⟨?_,?_,?_⟩
  · intro c
    rw [← mean_const p 0]
    exact mean_mono p (fun i hi => (h i hi x y).1 c)
  · unfold mix
    rw [← mean_pull_sum,← mean_const p 1]
    exact mean_mono p fun i hi => (h i hi x y).2.1
  · by_cases e : r x < r y
    · exact .inl e
    exact .inr fun c => mean_reduce p fun i hi => ((h i hi x y).2.2.resolve_left e) c

theorem score_mix [Fintype X] (p : Law I) (f : I → Reward X) (t : Plan X) :
    score (mix p f) t = p.mean (fun i => score (f i) t) := by
  unfold score mix
  rw [mean_pull_sum]
  exact sum_congr rfl fun _ _ => (mean_pull_sum _ _).symm

theorem triangle_atom {r : X → ℕ} (h : Injective r) {x y} (ne : x ≠ y) (c : Fin 3) :
    Triangular r (atom r x y c) := by
  have aux (a b : X) (k : Fin 3) (lt : r a < r b) :
      Triangular r (fun x y c => if (x,y,c) = (a,b,k) then 1 else 0) := by
    intro i j
    have eq (d : Fin 3) : ((i,j,d) = (a,b,k)) ↔ i = a ∧ j = b ∧ d = k := by simp
    by_cases u : i = a
    · subst i
      by_cases v : j = b
      · subst j
        simp [lt]
        intro c
        split <;> norm_num
      simp [v]
    simp [u]
  unfold atom
  split
  · exact aux _ _ _ (by assumption)
  exact aux _ _ _ (lt_of_le_of_ne (le_of_not_gt (by assumption)) (Ne.symm (h.ne ne)))

theorem score_atom [Fintype X] (r : X → ℕ) (x y : X) (c : Fin 3) (t : Plan X) :
    score (atom r x y c) t = hit (t.call x y) c := by
  have point (a b : X) (k : Fin 3) :
      score (fun i j c => if (i,j,c) = (a,b,k) then 1 else 0) t = hit (t.call a b) k := by
    unfold score
    rw [Fintype.sum_eq_single a]
    · rw [Fintype.sum_eq_single b]
      · simp [hit]
      intro j ne
      simp [ne]
    intro i ne
    simp [ne]
  unfold atom
  split
  · exact point _ _ _
  rw [point,swap_query]
  generalize t.call x y = w
  fin_cases c <;> fin_cases w <;> norm_num [reverseLabel,hit]

theorem triple_score [Fintype X] (r : X → ℕ) (x y z : X) (t : Plan X) :
    score (tripleWeight r x y z) t = query t.call x y z := by
  rw [tripleWeight,score_mix]
  norm_num [Law.mean,thirds,Fin.sum_univ_succ,score_atom,query]
  ring

theorem triple_shape {r : X → ℕ} (h : Injective r) {x y z : X}
    (a : x ≠ y) (b : x ≠ z) (c : y ≠ z) : Triangular r (tripleWeight r x y z) := by
  apply triangle_mix
  intro i _
  split_ifs
  · exact triangle_atom h a _
  · exact triangle_atom h b _
  · exact triangle_atom h c _

/-- `lem:compile` Aggregating the weighted probes gives one triangular reward table with the same value on every split plan. -/
theorem compile_tests {M : Type} [Fintype M] [Fintype X]
    {r : X → ℕ} (h : Injective r) (B : Batch M X I) (p : Probe M) :
    Triangular r (compiled r B p) ∧ ∀ t : Plan X, score (compiled r B p) t = B.value p t := by
  constructor
  · apply triangle_mix
    intro j _
    apply triangle_mix
    rintro ⟨x,y,z⟩ e
    obtain ⟨a,b,c⟩ := p.distinct x y z e
    exact triple_shape h ((B.inj j).ne a) ((B.inj j).ne b) ((B.inj j).ne c)
  intro t
  simp only [compiled,score_mix,triple_score,Batch.value,Probe.test,Probe.avg]

end
end ThinBinets
