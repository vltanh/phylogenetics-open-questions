module

public import OrientedBlocks.Private

set_option autoImplicit false

@[expose] public section

noncomputable section
namespace OrientedBlocks
open Finset
open scoped Classical
open Filter Topology

variable {σ : Type} {e f : Emissions σ} {b c : Parameters}

theorem shared_independent (he : ¬ informative e) (u v : List σ)
    (h : u.length = v.length) : sharedWord e (u,v) = independentWord e (u,v) := by
  have hi (x y) : e.shared x y = e.letter x * e.letter y := by
    by_contra hn
    exact he ⟨x,y,hn⟩
  induction u generalizing v with
  | nil =>
    have : v = [] := List.length_eq_zero_iff.mp h.symm
    simp [this,sharedWord,independentWord,wordWeight]
  | cons x us ih =>
    cases v with
    | nil => simp at h
    | cons y vs =>
      change e.shared x y * sharedWord e (us,vs) =
        (e.letter x * wordWeight e us) * (e.letter y * wordWeight e vs)
      rw [hi,ih vs (Nat.succ.inj h),independentWord]
      ring

theorem independent_deviation (hb : valid b) (he : ¬ informative e)
    (x x' y : σ) (u v : List σ) : deviation e (cycleWeight b e) x x' y u v = 0 := by
  let a := fun i j : ℕ => if i = j then b.p 0*b.p 1*b.deletion i else 0
  have h : jointBlock b e = residual e a := by
    funext p
    rw [jointBlock,residual]
    by_cases hx : p.1.length = p.2.length
    · simp [hx,a,shared_independent he _ _ hx]
    · simp [hx,a]
  simp only [deviation,cycle_split b e hb.2.1.2,h,private_residual,convolve_residual,
    residual,independentWord,List.length_cons,wordWeight,List.map_cons,List.prod_cons]
  ring

/-- `lem:slice` A competing noninformative emission cannot produce a nonzero contrast. -/
theorem informative_transfer [Fintype σ] (hb : valid b) (hc : valid c)
    (he : validEmissions e) (hi : informative e) (hπ : e.letter = f.letter)
    (h : cycleWeight b e = cycleWeight c f) : informative f := by
  by_contra hn
  obtain ⟨m,hm⟩ := minimum_exists hb.2.1
  obtain ⟨x,x',y,hh⟩ := contrast_exists he hi
  obtain ⟨u,v,hu,hv,hv'⟩ := shared_tail he (m-1)
  have hu' : u.length+1 = m := by rw [hu,Nat.sub_add_cancel hm.1]
  have hv'' : v.length+1 = m := by rw [hv,Nat.sub_add_cancel hm.1]
  have eq := deviation_slice b e hb.2.1.2 hm.2.2 x x' y u v hu' hv'' [] [] (.inl rfl)
  have hz : deviation e (cycleWeight b e) x x' y (u++[]) (v++[]) = 0 := by
    rw [←independent_deviation hc hn x x' y (u++[]) (v++[])]
    unfold deviation
    rw [h,hπ]
  have hs : 0 < privatePair b e ([],[]) :=
    mul_pos (sub_pos.mpr (hb.1 0).2.2.2) (sub_pos.mpr (hb.1 1).2.2.2)
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero
    (mul_pos (mul_pos (hb.1 0).1 (hb.1 1).1) hm.2.1).ne' hh) hv') hs.ne' (eq.symm.trans hz)
end OrientedBlocks
