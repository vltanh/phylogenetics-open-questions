module

public import OrientedBlocks.Slice

set_option autoImplicit false

@[expose] public section

noncomputable section
namespace OrientedBlocks
open Finset
open scoped Classical
open Filter Topology

variable {σ : Type} {e f : Emissions σ} {b c : Parameters} {m : ℕ}

theorem minimum_exists {d : Mass} (hd : positiveLength d) : ∃ m, minSupport d m := by
  have hex : ∃ i, 0 < d i := by
    by_contra! hh
    have h : d = fun _ => 0 := funext fun i => le_antisymm (hh i) (hd.1.1 i)
    have hs := hd.1.2.2
    simp [h] at hs
  have hp := Nat.find_spec hex
  refine ⟨Nat.find hex,Nat.pos_of_ne_zero ?_,hp,fun j hj =>
    le_antisymm (not_lt.mp (Nat.find_min hex hj)) (hd.1.1 j)⟩
  intro h
  rw [h,hd.2] at hp
  exact lt_irrefl 0 hp

theorem axis_positive (hb : valid b) (hm : minSupport b.deletion m) :
    0 < cycleLaw b m 0 := by
  have hu (n : ℕ) : 0 ≤ unilateralLaw b n 0 := by
    simp only [unilateralLaw,ite_true]
    exact ite_nonneg (mul_nonneg (sub_pos.mpr (hb.1 0).2.1).le (sub_pos.mpr (hb.1 1).2.1).le)
      (mul_nonneg (mul_nonneg (hb.1 0).1.le (sub_pos.mpr (hb.1 1).2.1).le) (hb.2.1.1.1 _))
  have hi (i : Fin 2) (n : ℕ) : 0 ≤ privateLaw b i n :=
    ite_nonneg (sub_pos.mpr (hb.1 i).2.2.2).le (mul_nonneg (hb.1 i).2.2.1.le (hb.2.2.1.1 _))
  simp only [cycleLaw,lengthProduct,zero_add,Finset.range_one,Finset.sum_singleton]
  refine sum_pos' (fun i _ => mul_nonneg (hu i) (mul_nonneg (hi _ _) (hi _ _)))
    ⟨m,by simp,?_⟩
  simp [unilateralLaw,hm.1.ne',privateLaw]
  exact mul_pos (mul_pos (mul_pos (hb.1 0).1 (sub_pos.mpr (hb.1 1).2.1)) hm.2.1)
    (mul_pos (sub_pos.mpr (hb.1 0).2.2.2) (sub_pos.mpr (hb.1 1).2.2.2))

/-- `lem:slice` Unilateral words determine the stationary letter frequencies. -/
theorem identify_letters [Fintype σ] (hb : valid b) (hc : valid c)
    (he : validEmissions e) (hf : validEmissions f)
    (hk : cycleWeight b e = cycleWeight c f) : e.letter = f.letter := by
  obtain ⟨m,hm⟩ := minimum_exists hb.2.1
  funext x
  let t := List.replicate (m-1) x
  have eq (y : σ) : (cycleLaw b m 0 * wordWeight e t)*e.letter y =
      (cycleLaw c m 0 * wordWeight f t)*f.letter y := by
    have h := congrFun hk (y::t,[])
    have ht : (y::t).length = m := by simp [t,Nat.sub_add_cancel hm.1]
    rw [cycle_axis b e hb.2.1.2,cycle_axis c f hc.2.1.2,ht] at h
    simp only [wordWeight,List.map_cons,List.prod_cons] at h ⊢
    linarith
  have hs := Finset.sum_congr (s₁ := univ) rfl (fun i _ => eq i)
  rw [←Finset.mul_sum,←Finset.mul_sum,he.2.1,hf.2.1,mul_one,mul_one] at hs
  have hx := eq x
  rw [←hs] at hx
  exact mul_left_cancel₀ (mul_pos (axis_positive hb hm) (word_positive he t)).ne' hx
end OrientedBlocks
