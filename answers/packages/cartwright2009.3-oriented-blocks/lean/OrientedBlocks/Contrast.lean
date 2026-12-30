module

public import OrientedBlocks.Letters

set_option autoImplicit false

@[expose] public section

noncomputable section
namespace OrientedBlocks
open Finset
open scoped Classical
open Filter Topology

variable {σ : Type} {e f : Emissions σ} {b c : Parameters} {m : ℕ}

theorem contrast_exists [Fintype σ] (he : validEmissions e) (hi : informative e) :
    ∃ x x' y, contrast e x x' y ≠ 0 := by
  obtain ⟨x,y,h⟩ := hi
  by_contra! hn
  have hs : (∑ t, contrast e x t y) = 0 := sum_eq_zero (fun t _ => hn x t y)
  simp only [contrast,sum_sub_distrib,←mul_sum,←sum_mul,he.2.1,he.2.2.2.2,mul_one] at hs
  apply h
  rw [mul_comm,sub_eq_zero.mp hs]

theorem shared_tail [Fintype σ] (he : validEmissions e) (n : ℕ) :
    ∃ u v : List σ, u.length = n ∧ v.length = n ∧ sharedWord e (u,v) ≠ 0 := by
  by_contra hn
  have hz (p : WordPair σ) :
      (if p.1.length = n ∧ p.2.length = n then sharedWord e p else 0) = 0 := by
    split
    · next h =>
      by_contra hx
      exact hn ⟨p.1,p.2,h.1,h.2,hx⟩
    · rfl
  have h := (shared_sum he n).tsum_eq
  simp [hz] at h

/-- `lem:slice` A first-letter contrast isolates a single shared prefix and its private tails. -/
theorem deviation_slice (b : Parameters) (e : Emissions σ) (hd : b.deletion 0 = 0)
    (hm : ∀ k < m, b.deletion k = 0) (x x' y : σ) (u v : List σ)
    (hu : u.length+1 = m) (hv : v.length+1 = m) (xs ys : List σ) (hs : xs = [] ∨ ys = []) :
    deviation e (cycleWeight b e) x x' y (u++xs) (v++ys) =
      (b.p 0*b.p 1*b.deletion m*contrast e x x' y*sharedWord e (u,v))*privatePair b e (xs,ys) := by
  have calcx (t : σ) := joint_slice b e hm (t::u) (y::v) xs ys hu hv hs
  rw [deviation,cycle_split b e hd,cycle_split b e hd]
  simp only [List.cons_append] at calcx
  rw [calcx x,calcx x']
  simp only [residual,independentWord,wordWeight,List.length_cons,List.map_cons,List.prod_cons,
    contrast,sharedWord,List.zipWith_cons_cons]
  ring

/-- `lem:private` The contrast fixes private emissions along each axis up to a common factor. -/
theorem private_proportion [Fintype σ] (hb : valid b) (hc : valid c)
    (he : validEmissions e) (hi : informative e) (hπ : e.letter = f.letter)
    (h : cycleWeight b e = cycleWeight c f) (hm : minSupport b.deletion m)
    (hm' : ∀ k < m, c.deletion k = 0) :
    ∃ a d : ℝ, a ≠ 0 ∧ ∀ xs ys, xs = [] ∨ ys = [] →
      a * privatePair b e (xs,ys) = d * privatePair c f (xs,ys) := by
  obtain ⟨x,x',y,hh⟩ := contrast_exists he hi
  obtain ⟨u,v,hu,hv,hv'⟩ := shared_tail he (m-1)
  have hu' : u.length+1 = m := by rw [hu,Nat.sub_add_cancel hm.1]
  have hv'' : v.length+1 = m := by rw [hv,Nat.sub_add_cancel hm.1]
  refine ⟨b.p 0*b.p 1*b.deletion m*contrast e x x' y*sharedWord e (u,v),
    c.p 0*c.p 1*c.deletion m*contrast f x x' y*sharedWord f (u,v),?_,fun xs ys hs => ?_⟩
  · exact mul_ne_zero (mul_ne_zero (mul_pos
      (mul_pos (hb.1 0).1 (hb.1 1).1) hm.2.1).ne' hh) hv'
  · exact (deviation_slice b e hb.2.1.2 hm.2.2 x x' y u v hu' hv'' xs ys hs).symm.trans
      (Eq.trans (by unfold deviation;rw [h,hπ])
        (deviation_slice c f hc.2.1.2 hm' x x' y u v hu' hv'' xs ys hs))
end OrientedBlocks
