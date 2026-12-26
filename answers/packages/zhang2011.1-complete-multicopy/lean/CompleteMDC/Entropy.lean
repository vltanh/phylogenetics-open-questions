module
public import CompleteMDC.Defs
@[expose] public noncomputable section
namespace CompleteMDC
open Finset Real Filter Topology
open scoped Classical

theorem positive (f g : ℝ → ℝ) (zero : f 0 = 0)
    (der : ∀ x, 0 ≤ x → x < 1 → HasDerivAt f (g x) x)
    (slope : ∀ x, 0 ≤ x → x < 1 → 0 ≤ g x)
    (t : ℝ) (ht : 0 ≤ t) (hi : t < 1) : 0 ≤ f t := by
  have h : MonotoneOn f (Set.Ico 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ico _ _)
    · exact fun x hx => (der x hx.1 hx.2).continuousAt.continuousWithinAt
    · intro x hx
      have a := interior_subset hx
      exact (der x a.1 a.2).differentiableAt.differentiableWithinAt
    intro x hx
    have a := interior_subset hx
    rw [(der x a.1 a.2).deriv]
    exact slope x a.1 a.2
  exact zero.ge.trans (h ⟨le_rfl,zero_lt_one⟩ ⟨ht,hi⟩ ht)

theorem slopeBound (t : ℝ) (ht : 0 ≤ t) (hi : t < 1) :
    0 ≤ (log (1+t)-log (1-t))/2 - (t+t^3/3+t^5/5) := by
  refine positive (fun x => (log (1+x)-log (1-x))/2 - (x+x^3/3+x^5/5))
    (fun x => x^6/((1+x)*(1-x))) (by norm_num) ?_ ?_ t ht hi
  · intro x hx h
    have a : 0 < 1+x := by positivity
    have b := sub_pos.mpr h
    have d := hasDerivAt_id' x
    have l := (((d.const_add 1).log a.ne').sub ((d.const_sub 1).log b.ne')).div_const 2
    convert l.sub ((d.add ((d.pow 3).div_const 3)).add ((d.pow 5).div_const 5)) using 1
    field_simp
    ring
  intro x hx h
  have := sub_pos.mpr h
  positivity

theorem entropyBound (t : ℝ) (ht : 0 ≤ t) (hi : t < 1) :
    series t / 2 ≤ entropy t := by
  apply sub_nonneg.mp
  refine positive (fun x => entropy x - series x/2)
    (fun x => (log (1+x)-log (1-x))/2 - (x+x^3/3+x^5/5))
    (by norm_num [series,entropy]) ?_ slopeBound t ht hi
  intro x hx h
  have a : 0 < 1+x := by positivity
  have b := sub_pos.mpr h
  have d := hasDerivAt_id' x
  have l := (d.const_add 1).mul ((d.const_add 1).log a.ne')
  have r := (d.const_sub 1).mul ((d.const_sub 1).log b.ne')
  convert ((l.add r).div_const 2).sub ((((d.pow 2).add ((d.pow 4).div_const 6)).add
    ((d.pow 6).div_const 15)).div_const 2) using 1
  · rfl
  field_simp
  ring

end CompleteMDC
